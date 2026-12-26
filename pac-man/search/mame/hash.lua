-- plays NAME (2 bytes per frame) into MAME and writes three 8-byte hashes per frame: game variables 4D00-4E8F, screen 4000-47FF, rest 4C00-4CFF and 4E90-4FAF (stack not compared). Memory is never written.
-- env: MOV movie, OUT folder, OFF frame offset, TAP=1: inputs through read taps (only for set-up starts that need the rack test), else through the ports
local W=os.getenv("OUT"); local f=io.open(os.getenv("MOV"),"rb"); local b=f:read("a"); f:close(); local n=#b//2; local OFF=tonumber(os.getenv("OFF") or "1")
local out=io.open(W.."/hash.bin","wb"); local ev=io.open(W.."/ev.txt","w"); local function P(...) ev:write(string.format(...),"\n") ev:flush() end
local mac=manager.machine; local mem=mac.devices[":maincpu"].spaces["program"]; local function r(a) return mem:read_u8(a) end
local tap=os.getenv("TAP")=="1"; local a0,a1=0xff,0xff; local F={}
if tap then T0=mem:install_read_tap(0x5000,0x5000,"a",function(o,d,m) return a0 end); T1=mem:install_read_tap(0x5040,0x5040,"b",function(o,d,m) return a1 end)
else local I0,I1=mac.ioport.ports[":IN0"],mac.ioport.ports[":IN1"]; for m=0,7 do if m~=4 then F[#F+1]={I0:field(1<<m),1<<m,1} end end; F[#F+1]={I1:field(0x20),0x20,2} end
local DF={}; for x in (os.getenv('DUMPF') or ''):gmatch('%d+') do DF[tonumber(x)]=true end
local fr,last=0,""; local unpack=string.unpack
P("MAME %s set %s tap %s",emu.app_version(),emu.romname(),tostring(tap))
S=emu.add_machine_frame_notifier(function() fr=fr+1
 local function H(x,y) local h=0; local s=mem:read_range(x,y,8); for i=1,#s,8 do h=(h*1000003+unpack("<I8",s,i))&0x7fffffffffffffff end return h end
 out:write(string.pack("<I8I8I8",H(0x4d00,0x4e8f),H(0x4000,0x47ff),H(0x4e90,0x4faf)~H(0x4c00,0x4cff))); if fr==200 then P("DIP %02X",r(0x5080)) end
 if DF[fr] then local q=io.open(W..'/ram_'..fr..'.bin','wb'); q:write(mem:read_range(0x4000,0x4fff,8)); q:close() end
 local L=string.format("lives %d level %d mode %d",r(0x4e14),r(0x4e13)+1,r(0x4e00)); if L~=last then P("%d score %02X%02X%02X %s",fr,r(0x4e82),r(0x4e81),r(0x4e80),L) last=L end
 if os.getenv("NOINPUT")~="1" then local i=fr+OFF; local v0,v1=0,0; if i>=0 and i<n then v0,v1=b:byte(2*i+1),b:byte(2*i+2) end
 if tap then a0=0xff-v0; a1=0xff-v1 else local v={v0,v1}; for _,x in ipairs(F) do x[1]:set_value((v[x[3]]&x[2])~=0 and 1 or 0) end end end
 if fr>n then P("end %d score %02X%02X%02X lives %d level %d",fr,r(0x4e82),r(0x4e81),r(0x4e80),r(0x4e14),r(0x4e13)+1); out:close(); ev:close(); mac:exit() end
end)
