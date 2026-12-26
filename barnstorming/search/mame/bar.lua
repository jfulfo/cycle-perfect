-- Barnstorming in MAME: the movie drives MAME's own joystick port and console switches, one line per MAME video frame.
-- Nothing is written to memory. The taps only watch: a RAM dump each time the game loop passes F5EA, and what the game read from the ports.
-- env: MV movie, OFF idle frames first, OUT output prefix, FLIP "frame:char" (control: joystick up/down/button toggled), SNAP=1
local W=os.getenv("XD"); local mv=os.getenv("MV"); local off=tonumber(os.getenv("OFF")); local tag=os.getenv("OUT"); local flip=os.getenv("FLIP") or ""
local out=io.open(W.."/"..tag..".txt","w"); local dump=io.open(W.."/"..tag..".ram","wb")
local function P(...) out:write(string.format(...).."\n"); out:flush() end
local mac=manager.machine; local mem=mac.devices[":maincpu"].spaces["program"]; local port=mac.ioport.ports
local J=port[":joyport1:joy:JOY"].fields; local S=port[":SWB"].fields
local inp={} for l in io.lines(W.."/"..mv) do if l:sub(1,1)=="|" then inp[#inp+1]=l end end
local ff,fc=flip:match("(%d+):(%a)"); ff=tonumber(ff)
local la,ra,hl,hr=false,false,false,false
local function b(l,i) return l:sub(i,i)~="." end
local pl,pr=false,false
local function apply(k) local l=inp[k+1]
  local u,d,lf,rt,bt,rs,sl=false,false,false,false,false,false,false
  if l then rs=b(l,2); sl=b(l,3); local x,y=b(l,5),b(l,6); if x and not hl then la=not la end; if y and not hr then ra=not ra end; hl=x; hr=y
    u=b(l,8); d=b(l,9); lf=b(l,10); rt=b(l,11); bt=b(l,12) end
  if ff==k then if fc=="U" then u=not u elseif fc=="D" then d=not d elseif fc=="B" then bt=not bt end; P("CONTROL: movie frame %d input %s changed",k,fc) end
  J["P1 Up"]:set_value(u and 1 or 0); J["P1 Down"]:set_value(d and 1 or 0); J["P1 Left"]:set_value(lf and 1 or 0); J["P1 Right"]:set_value(rt and 1 or 0); J["P1 Button 1"]:set_value(bt and 1 or 0)
  S["Reset Game"]:set_value(rs and 1 or 0); S["Select Game"]:set_value(sl and 1 or 0)
  if la~=pl then S["Left Diff. Switch"].user_value=la and 0x40 or 0; pl=la end; if ra~=pr then S["Right Diff. Switch"].user_value=ra and 0x80 or 0; pr=ra end end
local function r(a) return mem:read_u8(a) end
local loops,swa,swb,fire=0,255,63,128; local quiet=false; local rsloop,fin,bars=nil,nil,nil
local seq=io.open(W.."/"..tag..".seq","wb"); local cpu=mac.devices[":maincpu"].state["CURPC"]; local seen={}
T1=mem:install_read_tap(0x0000,0x0FFF,"io",function(o,data,m) if quiet or o&0x80==0 and o&0x0F~=0x0C then return end
  local kd=o&0x80==0 and 1 or (o&0x200~=0 and o&4==0) and (o&3==0 and 2 or o&3==2 and 3); if kd then seq:write(string.pack("<BBI2",kd,data&0xFF,cpu.value)) end
  if o&0x80==0 then fire=data elseif o&0x200~=0 and o&4==0 then if o&3==0 then swa=data elseif o&3==2 then swb=data end end end)
local vf=0
T2=mem:install_read_tap(0x15EA,0x15EA,"loop",function(o,data,m) quiet=true
  local t={} for a=0x80,0xFF do t[#t+1]=string.char(r(a)) end; dump:write(string.char(swa,swb&0xFF,fire&0x80),table.concat(t))
  seq:write(string.pack("<BBI2",0,0,vf)); loops=loops+1; if not rsloop and loops>1 and swb&1==0 then rsloop=loops; P("Reset first seen in game loop %d, video frame %d (movie frame %d)",loops,vf,vf-off) end
  if rsloop and not fin then local d3=r(0xD3); if d3~=bars then bars=d3; P("game loop %d after Reset, movie frame %d: barns left %02X clock %X:%02X.%02X",loops-rsloop,vf-1-off,d3,r(0xB5)&15,r(0xB6),r(0xB7)) end
    if loops-rsloop>5 and r(0xB0)&0x80~=0 then fin=vf; P("FINISHED: %d game loops after Reset => movie frame %d; clock %X:%02X.%02X",loops-rsloop,loops-rsloop+1,r(0xB5)&15,r(0xB6),r(0xB7)) end end
  quiet=false end)
P("MAME %s, movie %s (%d frames), %d idle frames first",emu.app_version(),mv,#inp,off)
X=emu.add_machine_frame_notifier(function() vf=vf+1; quiet=true
  if vf>=off then apply(vf-off) end
  if fin and vf==fin+30 then P("30 frames later: clock %X:%02X.%02X, barns %02X",r(0xB5)&15,r(0xB6),r(0xB7),r(0xD3)); if os.getenv("SNAP") then mac.screens[":screen"]:snapshot(tag..".png") end end
  if fin and vf>fin+32 or vf>off+1500 then if not fin then P("DID NOT FINISH; barns left %02X clock %X:%02X.%02X",r(0xD3),r(0xB5)&15,r(0xB6),r(0xB7)) end; dump:close(); seq:close(); mac:exit() end; quiet=false end)
