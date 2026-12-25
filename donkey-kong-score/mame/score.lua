-- Plays a movie (2 bytes per frame: IN0, IN2) through MAME's own input ports and reports what happens. It writes nothing into the machine.
-- environment: DKI input file, DKW output folder, DKN frames to run (0 = whole movie), DKE="frame value" changes one IN0 byte (control),
--   DKP=1: touches no input at all, for checking a run.inp under -playback (mame/playback.sh)
--   DKX=frame: from that frame on the stick and the button are left alone (control)
local W=os.getenv("DKW"); local f=io.open(os.getenv("DKI"),"rb"); local inp=f:read("a"); f:close()
local NF=tonumber(os.getenv("DKN") or "0"); if NF==0 then NF=#inp//2 end
local out=io.open(W.."/result.txt","w"); local function P(...) out:write(string.format(...),"\n"); out:flush() end
local mac=manager.machine; local mem=mac.devices[":maincpu"].spaces["program"]
local function r(a) return mem:read_u8(a) end
local ef,ev=(os.getenv("DKE") or ""):match("(%d+) (%d+)"); ef=tonumber(ef); ev=tonumber(ev); local ex=tonumber(os.getenv("DKX") or "")
local I0,I2=mac.ioport.ports[":IN0"].fields,mac.ioport.ports[":IN2"].fields
local A={{I0["P1 Right"],1,1},{I0["P1 Left"],1,2},{I0["P1 Up"],1,4},{I0["P1 Down"],1,8},{I0["P1 Button 1"],1,16},{I2["Coin 1"],2,0x80},{I2["1 Player Start"],2,4}}
P("MAME %s, set %s, DIP switches %02X",emu.app_version(),emu.romname(),r(0x7d80))
local fr,h,n,asked,ones=0,0,0,0,0
T1=mem:install_read_tap(0x0066,0x0066,"nmi",function(o,d,m) n=n+1
  local s=mem:read_range(0x6000,0x6bff,8)..mem:read_range(0x7400,0x77ff,8)
  for i=1,#s,64 do local a,b,c,e,g,j,k,l=string.unpack("<I8I8I8I8I8I8I8I8",s,i); h=((((((((h*1000003+a)*1000003+b)*1000003+c)*1000003+e)*1000003+g)*1000003+j)*1000003+k)*1000003+l) end
  if n%20000==0 then P("  RAM hash after %d interrupts: %016x",n,h) end end)
T2=mem:install_read_tap(0x2c3f,0x2c3f,"ask",function(o,d,m) asked=asked+1; if r(0x6019)&1==1 then ones=ones+1 end end)
-- every award: the game's score task (051C) is entered with the award in hundreds in A; logged with the score memory just before it
local aw=io.open(W.."/awards.txt","w")
T3=mem:install_read_tap(0x051c,0x051c,"award",function(o,d,m) if r(0x6005)==3 and r(0x600a)==0x0c then aw:write(string.format("%d %d %02x%02x%02x\n",fr,mac.devices[":maincpu"].state["AF"].value>>8,r(0x60b4),r(0x60b3),r(0x60b2))) end end)
local mode,tm,lv,pts,sc,on,lastrel,dif=-1,-1,-1,0,0,false,0,-1
local function score() return tonumber(string.format("%02x%02x%02x",r(0x60b4),r(0x60b3),r(0x60b2))) end
S=emu.add_machine_frame_notifier(function()
  fr=fr+1; local g=r(0x600a); local play=r(0x6005)==3
  if play and g==0x0c and not on then on=true; sc=score(); P("frame %d: play starts, level %d screen type %d, timer %d, lives %d, score %06d",fr,r(0x6229),r(0x6227),r(0x62b1),r(0x6228),sc) end
  if on then local s=score(); if s~=sc then local d=(s-sc)%1000000; if s<sc then P("frame %d: the six digits roll over, %06d -> %06d",fr,sc,s) end; pts=pts+d; sc=s end
    local t=r(0x62b1); if t~=tm then if tm>=0 then P("frame %d: barrel released, bonus timer %d -> %d, %d frames after the last one; bit asked %d times, 1 in %d; points %d",fr,tm,t,fr-lastrel,asked,ones,pts) end; tm=t; lastrel=fr; asked=0; ones=0 end
    local v=r(0x6228); if v~=lv then P("frame %d: lives %d",fr,v); lv=v end
    local q=r(0x6380); if q~=dif then P("frame %d: difficulty %d",fr,q); dif=q end
    if g~=mode then P("frame %d: game mode %02X",fr,g); mode=g end end
  if fr%10000==0 then P("frame %d: points %d, shown %06d, timer %d, frames since the last release %d",fr,pts,sc,tm,fr-lastrel) end
  local b={inp:byte(2*fr+3) or 0,inp:byte(2*fr+4) or 0}; if ef and fr+2==ef then P("input of frame %d changed from %02X to %02X",ef,b[1],ev); b[1]=ev end
  if ex and fr+2>=ex then b[1]=0 end
  if not os.getenv("DKP") then for i=1,7 do local a=A[i]; a[1]:set_value((b[a[2]]&a[3])~=0 and 1 or 0) end end
  if fr>=NF then P("end at frame %d: points %d, shown %06d, high score shown %02x%02x%02x, lives %d, mode %02X, timer %d, frames since the last release %d, bit asked %d times, 1 in %d",fr,pts,sc,r(0x60ba),r(0x60b9),r(0x60b8),r(0x6228),g,r(0x62b1),fr-lastrel,asked,ones); P("RAM hash after %d interrupts: %016x",n,h); aw:write(string.format("end %d %02x%02x%02x\n",fr,r(0x60b4),r(0x60b3),r(0x60b2))); aw:close(); out:close(); mac:exit() end
end)
