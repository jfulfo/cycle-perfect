-- Dragster in MAME: a fixed list of inputs from power-on through MAME's own ports: nothing for WAIT video frames, Reset for one, PH empty frames,
-- then each step of the replay for two video frames. Nothing in memory is written or used to steer. Taps only watch.
local W=os.getenv("XD"); local wait=tonumber(os.getenv("WAIT")); local ph=tonumber(os.getenv("PH")); local tag=os.getenv("OUT"); local flip=tonumber(os.getenv("FLIP") or "-1")
local out=io.open(W.."/"..tag..".txt","w"); local function P(...) out:write(string.format(...).."\n"); out:flush() end
local f=io.open(W.."/best0.rle"); local st={} for a,b in f:read("a"):gmatch("(%d+) (%d+)") do for i=1,tonumber(a) do st[#st+1]=tonumber(b) end end f:close()
if flip>=0 then st[flip+1]=st[flip+1]~1; P("CONTROL: gas button changed in step %d",flip) end
local mac=manager.machine; local mem=mac.devices[":maincpu"].spaces["program"]; local J=mac.ioport.ports[":joyport1:joy:JOY"].fields; local S=mac.ioport.ports[":SWB"].fields
local cpu=mac.devices[":maincpu"].state["CURPC"]; local dump=io.open(W.."/"..tag..".ram","wb"); local seq=io.open(W.."/"..tag..".seq","wb")
local quiet=false; local function r(a) return mem:read_u8(a) end
T1=mem:install_read_tap(0,0xFFF,"io",function(o,d,m) if quiet then return end local kd=o&0x80==0 and ((o&15==12 and 1) or (o&15==13 and 4)) or (o&0x280==0x280 and o&4==0) and (o&3==0 and 2 or o&3==2 and 3); if kd then seq:write(string.pack("<BBI2",kd,d&0xFF,cpu.value)) end end)
T2=mem:install_read_tap(0x1016,0x1016,"loop",function() quiet=true; local t={} for a=0x80,0xFF do t[#t+1]=string.char(r(a)) end dump:write(table.concat(t)); seq:write(string.pack("<BBI2",0,0,0)); quiet=false end)
P("MAME %s, wait %d, phase %d, %d steps",emu.app_version(),wait,ph,#st)
local vf,fin=0,nil
X=emu.add_machine_frame_notifier(function() vf=vf+1; quiet=true; local k=vf-wait; local x=0
  if vf==wait then P("before Reset: frame counter 81=%02X",r(0x81)) end
  S["Reset Game"]:set_value(k==0 and 1 or 0)
  if k>ph then x=st[(k-ph-1)//2+1] or 0 end
  J["P1 Button 1"]:set_value(x&1); J["P1 Left"]:set_value(x>>1&1)
  if k>10 and not fin and r(0xD2)~=0 and r(0xD2)~=0x1E then fin=vf; P("FINISHED %d video frames after Reset: clock %02X.%02X (then %02X), early-start mark D4=%02X, blown CE=%02X",k,r(0xB3),r(0xB5),r(0xB7),r(0xD4),r(0xCE)) end
  if k==700 and not fin then P("NO FINISH: position %02X, clock %02X.%02X, blown CE=%02X early D4=%02X",r(0xBA),r(0xB3),r(0xB5),r(0xCE),r(0xD4)) end
  if fin and vf==fin+60 and os.getenv("SNAP") then P("60 frames later: clock %02X.%02X",r(0xB3),r(0xB5)); mac.screens[":screen"]:snapshot(tag..".png") end
  if k>=702 or fin and vf>fin+62 then dump:close(); seq:close(); mac:exit() end; quiet=false end)
