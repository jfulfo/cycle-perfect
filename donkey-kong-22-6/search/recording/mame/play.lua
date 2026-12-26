-- Plays NAME.in through MAME's own input ports and reports what happens. The only memory writes are the lines of NAME.poke, if there is one.
-- environment: DKI input file, DKP poke file (optional), DKW output folder, DKN frames to run, DKS=1 screenshots, DKE="frame value" change one IN0 byte
local W=os.getenv("DKW"); local f=io.open(os.getenv("DKI"),"rb"); local inp=f:read("a"); f:close()
local NF=tonumber(os.getenv("DKN") or "0"); if NF==0 then NF=#inp//2 end
local out=io.open(W.."/result.txt","w"); local function P(...) out:write(string.format(...),"\n"); out:flush() end
local mac=manager.machine; local mem=mac.devices[":maincpu"].spaces["program"]
local function r(a) return mem:read_u8(a) end
local PK={}; if os.getenv("DKP") then for l in io.lines(os.getenv("DKP")) do local a,b,c=l:match("(%d+) (%d+) (%d+)"); PK[#PK+1]={tonumber(a),tonumber(b),tonumber(c)} end end
local ef,ev=(os.getenv("DKE") or ""):match("(%d+) (%d+)"); ef=tonumber(ef); ev=tonumber(ev)
local I0,I2=mac.ioport.ports[":IN0"].fields,mac.ioport.ports[":IN2"].fields
local A={{I0["P1 Right"],1,1},{I0["P1 Left"],1,2},{I0["P1 Up"],1,4},{I0["P1 Down"],1,8},{I0["P1 Button 1"],1,16},{I2["Coin 1"],2,0x80},{I2["1 Player Start"],2,4}}
P("MAME %s, set %s, DIP switches %02X, %d pokes",emu.app_version(),emu.romname(),r(0x7d80),#PK)
local fr,last,riv,st,h,shot,shots,pf=0,-1,8,0,0,-1,os.getenv("DKS"),0
S=emu.add_machine_frame_notifier(function()
  fr=fr+1
  local s=mem:read_range(0x6000,0x6aff,8); for i=1,#s,8 do h=(h*1000003+string.unpack("<I8",s,i))&0x7fffffffffffffff end
  local g=r(0x600a)
  if g~=last then
    if g==0x0c then st=fr; riv=8; P("frame %d: play starts, level %d screen type %d, bonus %d, lives %d, random bytes %02X %02X %02X, difficulty %d",fr,r(0x6229),r(0x6227),r(0x62b1),r(0x6228),r(0x6018),r(0x6019),r(0x601a),r(0x6380)) end
    if g==0x16 then P("frame %d: SCREEN COMPLETED, level %d screen type %d",fr,r(0x6229),r(0x6227)) end
    if g==0x0d then P("frame %d (frame %d of the screen): JUMPMAN DIES, level %d screen type %d, rivets left %d",fr,fr-st,r(0x6229),r(0x6227),r(0x6290)); shot=fr+2 end
    if last==0x0d or g==0x10 then P("frame %d: mode %02X after the death, lives %d",fr,g,r(0x6228)) end
    last=g end
  if g==0x0c and r(0x6227)==4 and r(0x6290)~=riv then riv=r(0x6290); if riv<8 then P("frame %d (frame %d of the screen): rivet removed, %d of 8 gone, bonus timer state %d",fr,fr-st,8-riv,r(0x6386)); if r(0x6229)>=22 then shot=fr+1 end end end
  if shots and fr==shot then mac.video:snapshot(); P("screenshot at frame %d",fr) end
  for _,p in ipairs(PK) do if p[1]==fr then mem:write_u8(p[2],p[3]); P("frame %d: POKE %04X = %02X",fr,p[2],p[3]) end end
  local b={inp:byte(2*fr+3) or 0,inp:byte(2*fr+4) or 0}; if ef and fr+2==ef then P("input of frame %d changed from %02X to %02X",ef,b[1],ev); b[1]=ev end -- a value set here is seen by the frame after next
  for i=1,7 do local a=A[i]; a[1]:set_value((b[a[2]]&a[3])~=0 and 1 or 0) end
  if fr>=NF then if shots then mac.video:snapshot() end P("end at frame %d, hash of work RAM over all frames %016x",fr,h); out:close(); mac:exit() end
end)
