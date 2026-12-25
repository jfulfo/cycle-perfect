-- Records every start of level 22, screen 6 (rivets) while MAME plays NAME.in (and NAME.poke) through the input ports.
-- A start is the last time the main loop is at its top (02BD) in play mode before the movement code (1AC3) runs for the first time on the screen.
-- This script itself writes nothing into the machine; pokes only from the .poke file of the movie (set-up runs).
-- environment: DKI input, DKP poke file (optional), DKW output folder, DKN extra frames without input after the movie
-- one record: RAM 6000-6BFF, video RAM 7400-77FF, NMI mask, a f b c d e h l ixh ixl iyh iyl sph spl pch pcl  (4113 bytes)
local W=os.getenv("DKW"); local f=io.open(os.getenv("DKI"),"rb"); local inp=f:read("a"); f:close()
local NF=#inp//2+tonumber(os.getenv("DKN") or "0")
local out=io.open(W.."/starts.bin","wb"); local log=io.open(W.."/starts.txt","w")
local mac=manager.machine; local cpu=mac.devices[":maincpu"]; local mem=cpu.spaces["program"]
local function r(a) return mem:read_u8(a) end
local PK={}; if os.getenv("DKP") then for l in io.lines(os.getenv("DKP")) do local a,b,c=l:match("(%d+) (%d+) (%d+)"); PK[#PK+1]={tonumber(a),tonumber(b),tonumber(c)} end end
local fr,mask,on,pend,snap,n=0,0,false,false,nil,0
T1=mem:install_write_tap(0x7d84,0x7d84,"mask",function(o,d,m) mask=d&1 end)
local function reg(x) return string.pack(">I2",cpu.state[x].value) end
T2=mem:install_read_tap(0x02bd,0x02bd,"top",function(o,d,m)
  local now=r(0x600a)==0x0c and r(0x6227)==4 and r(0x6229)==22
  if now and not on then pend=true end
  if not now then pend=false end
  if now and pend then snap=mem:read_range(0x6000,0x6bff,8)..mem:read_range(0x7400,0x77ff,8)..string.char(mask)..reg("AF")..reg("BC")..reg("DE")..reg("HL")..reg("IX")..reg("IY")..reg("SP").."\x02\xbd" end
  on=now end)
T3=mem:install_read_tap(0x1ac3,0x1ac3,"move",function(o,d,m) if pend and snap then pend=false; n=n+1; out:write(snap); log:write(string.format("start %d at frame %d of %d (movie %d frames): lives %d, bonus life %d, record %d bytes\n",n,fr,NF,#inp//2,r(0x6228),r(0x622d),#snap)); log:flush() end end)
local I0,I2=mac.ioport.ports[":IN0"].fields,mac.ioport.ports[":IN2"].fields
local A={{I0["P1 Right"],1,1},{I0["P1 Left"],1,2},{I0["P1 Up"],1,4},{I0["P1 Down"],1,8},{I0["P1 Button 1"],1,16},{I2["Coin 1"],2,0x80},{I2["1 Player Start"],2,4}}
S=emu.add_machine_frame_notifier(function()
  fr=fr+1
  for _,p in ipairs(PK) do if p[1]==fr then mem:write_u8(p[2],p[3]) end end
  local b={inp:byte(2*fr+3) or 0,inp:byte(2*fr+4) or 0}
  for i=1,7 do local a=A[i]; a[1]:set_value((b[a[2]]&a[3])~=0 and 1 or 0) end
  if fr>=NF then log:write(string.format("MAME %s, set %s, %d starts\n",emu.app_version(),emu.romname(),n)); out:close(); log:close(); mac:exit() end
end)
