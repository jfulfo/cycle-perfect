-- Plays NAME.in (two bytes per frame) in BizHawk's arcade core and reports what happens. No memory writes.
-- environment: DKI input file, DKO output file, DKF frame shift, DKN frames, DKP picture of the seventh rivet
local f=io.open(os.getenv("DKI"),"rb"); local inp=f:read("*a"); f:close(); local N=tonumber(os.getenv("DKN") or "0"); if N==0 then N=math.floor(#inp/2) end
local sh=tonumber(os.getenv("DKF") or "0"); local out=io.open(os.getenv("DKO"),"w"); local function P(...) out:write(string.format(...).."\n"); out:flush() end
memory.usememorydomain("z80 : ram : 0x6000-0x6BFF"); local function r(a) return memory.read_u8(a-0x6000) end
P("BizHawk %s, system %s, input shift %d",client.getversion(),emu.getsystemid(),sh); pcall(client.speedmode,6400); pcall(client.unpause)
local last,st,riv=-1,0,8
for fr=1,N do local i=2*(fr-1+sh)+1; local a,b=inp:byte(i) or 0,inp:byte(i+1) or 0; if i<1 then a,b=0,0 end
  joypad.set({["P1 Right"]=(a%2)==1,["P1 Left"]=math.floor(a/2)%2==1,["P1 Up"]=math.floor(a/4)%2==1,["P1 Down"]=math.floor(a/8)%2==1,["P1 Button 1"]=math.floor(a/16)%2==1,["Coin 1"]=b>=128,["1 Player Start"]=math.floor(b/4)%2==1})
  emu.frameadvance(); local g=r(0x600a)
  if g~=last then
    if g==0x0c then st=fr; riv=8; P("frame %d: play starts, level %d screen type %d, lives %d, random bytes %02X %02X %02X",fr,r(0x6229),r(0x6227),r(0x6228),r(0x6018),r(0x6019),r(0x601a)) end
    if g==0x16 then P("frame %d: SCREEN COMPLETED, level %d screen type %d",fr,r(0x6229),r(0x6227)) end
    if g==0x0d then P("frame %d (frame %d of the screen): JUMPMAN DIES, level %d screen type %d, rivets left %d",fr,fr-st,r(0x6229),r(0x6227),r(0x6290)) end last=g end
  if g==0x0c and r(0x6227)==4 and r(0x6290)~=riv then riv=r(0x6290); if riv<8 then P("frame %d (frame %d of the screen): rivet removed, %d of 8 gone",fr,fr-st,8-riv); if riv==1 and os.getenv("DKP") then client.screenshot(os.getenv("DKP")) end end end
end
P("end at frame %d",N); out:close(); client.exit()
