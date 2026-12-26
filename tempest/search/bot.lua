-- closed-loop player with rewind; writes the inputs of the kept run to a movie file. Reads memory, writes none.
local m=manager.machine
local E=function(n,d) return tonumber(os.getenv(n) or d) end
local cpu=m.devices[":maincpu"]; local mem=cpu.spaces["program"]; local P=m.ioport.ports; local function r(a) return mem:read_u8(a) end
if os.getenv("TTGUARD") then end
local coin,S1,F,Z,K=P[":IN0"]:field(4),P[":IN2"]:field(0x20),P[":BUTTONSP1"]:field(2),P[":BUTTONSP1"]:field(1),P[":KNOBP1"]:field(15)
TRACE=os.getenv("TRACE")
local START,SEED,LIM,TARGET=E("START",2664),E("SEED",1),E("LIM",60000),E("TARGET",180000)
local OUT=os.getenv("OUT") or "movie.txt"; local STN=os.getenv("STN") or "bot"
math.randomseed(SEED)
local holdn=0; local f=0; local log={}; local kn=0; local fire,zap=0,0
local function out(c,s,fi,z,k) coin:set_value(c); S1:set_value(s); F:set_value(fi); Z:set_value(z); K:set_value(k); log[f]=string.char(48+c+2*s+4*fi+8*z)..string.format("%X",k) end
local mode={}; local function newmode() mode={avoid=0x28+math.random(0,0x20),near=math.random()*6,zapn=math.random(2,4),jit=math.random()*0.08,rim=math.random(0,2),lead=math.random(0,1)} end; newmode()
local ck={}; local lastck=0; local pend=nil; local lastlives,lastscore=0,0; local tries=0; local t0=os.clock(); local wait=0; local lastw=-1; local best=0
local function score() return (tonumber(string.format("%02X%02X%02X",r(0x42),r(0x41),r(0x40))) or 0) end
local function dist(a,b,open) local d=b-a; if open then return d end; d=d%16; if d>=8 then d=d-16 end; return d end
local LAZY,LZT,NEAR=E("LAZY",0),E("LZT",900),E("NEAR",2)
local function decide()
 local q=r(0); local open=r(0x111)~=0; local nl=open and 15 or 16; local me=r(0x200); local y=r(0x202)
 local tgt=me; local fi,z=1,0
 if q==0x20 or q==0x0a then -- drop or pause: lane with the shortest spike
  local bs=-1e9; for l=0,nl-1 do local h=r(0x3ac+l); if h==0 then h=300 end; local s=h-math.abs(dist(me,l,open))*(y>0x18 and 40 or 6); if s>bs then bs=s; tgt=l end end
 else
  local dang={}; for l=0,15 do dang[l]=0 end
  for i=8,11 do local c=r(0x2d3+i); if c~=0 then local l=r(0x2ad+i)&15; if c<mode.avoid then dang[l]=dang[l]+100+(0x40-c) end end end
  local rim=0; local bs=-1e9; local puls=r(0x148)<0x80
  for i=0,6 do local h=r(0x2df+i); if h~=0 then local l=r(0x2b9+i)&15; local ty=r(0x283+i)&7; local mv=r(0x283+i)&0x80~=0
    local d=math.abs(dist(me,l,open)); local s=(0x100-h)-d*(6+mode.near)
    if ty==3 then s=s-60 end; if ty==4 then s=s-E("FUSEP",90); if h<0x30 then dang[l]=dang[l]+150; dang[(l+1)&15]=dang[(l+1)&15]+80 end end
    if ty==1 and h<r(0x157) then dang[l]=dang[l]+60; s=s-40 end
    if h<=0x12 then rim=rim+1; if ty~=4 then dang[l]=dang[l]+ (mv and 60 or 120); s=s-(d<=1 and 0 or 60)
        if d==0 then s=s+0 end; if d==1 then l=me; s=s+200 elseif d==0 then l=(me+((r(0x283+i)&0x40~=0) and -1 or 1))&15; s=s+200 end end end
    if s>bs then bs=s; tgt=l end end end
  if bs==-1e9 then tgt=me end
  if dang[tgt]>=100 or dang[me]>=100 then local b2=1e9; for l=0,nl-1 do local d=math.abs(dist(me,l,open)); local c=dang[l]*3+d*30+math.abs(dist(tgt,l,open))*5; if c<b2 then b2=c; tgt=l end end end
  if rim>=mode.zapn and r(0x3aa)==0 then z=1 end
 end
 if r(0x3ab)>=LAZY then lz=f end
 if LAZY>0 and q==4 and r(0x3ab)<=LAZY-1 and f-(lz or f)<LZT then local near=false
  for i=0,6 do local h=r(0x2df+i); if h~=0 and h<0x24 and math.abs(dist(me,r(0x2b9+i)&15,open))<=NEAR then near=true end end
  if not near then fi=0; z=0 end end
 if open and tgt>14 then tgt=14 end
 local want=tgt*16+8; local pos=(r(0x51)-r(0x50))&255; local d=want-pos; if not open then d=((d+128)&255)-128 end
 local stp=0; if math.abs(d)>5 then stp=d>0 and math.min(7,d) or math.max(-7,d) end
 if math.random()<mode.jit then stp=math.random(-3,3) end
 return fi,z,-stp
end
local function finish(why) local o=io.open(OUT,"w"); for i=1,f do o:write(log[i] or "00","\n") end; o:close(); print(string.format("END %s f=%d score %d lives %d wave %d tries %d cpu %.0fs",why,f,score(),r(0x48),r(0x46)+1,tries,os.clock()-t0)); m:exit() end
SUB=emu.add_machine_frame_notifier(function()
 if pend then -- hold the inputs of the saved frame, then load; the first call after the load is frame c.f+1
   pend.n=pend.n-1; if pend.n>0 then return end
   if pend.n==0 then m:load(STN..pend.id) return end
   f=pend.f; kn=pend.kn; pend=nil; lastlives=r(0x48); newmode() end
 f=f+1
 if f<START+20 then
   local fi=(f>=START+(E("FOFF",2)) and f<START+E("FOFF",2)+2) and 1 or 0; local kk=0; if f>=START then kn=(kn-7)&15; kk=kn end
   out((f>START-60 and f<START-50) and 1 or 0,(f>=START and f<START+4) and 1 or 0,fi,0,kk)
   if f==START+19 then print(string.format("start: flag %02X wave %d state %02X",r(0x455),r(0x46)+1,r(0))) if r(0x455)==0 or r(0x46)==255 then finish("not armed") end end
   return end
 local q=r(0); local lv=r(0x48)
 local fi,z,d=decide(); if holdn>0 then holdn=holdn-1; d=0; fi=1; z=0 elseif f-lastck>=177 and q==4 then holdn=3; d=0;fi=1;z=0 end; kn=(kn+d)&15; out(0,0,fi,z,kn)
 if lastlives==0 then lastlives=lv end
 if r(0x46)~=lastw then lastw=r(0x46); if lastw>best then best=lastw; print(string.format("wave %d f %d score %d lives %d tries %d",lastw+1,f,score(),lv,tries)) end end
 if TRACE and f%600==0 then print(string.format("TR %d score %d lives %d w %d kn %X",f,score(),lv,r(0x46)+1,kn)) end
 local dead=(q==4 or q==0x20) and r(0x201)>=0x80
 if dead or q==6 then -- rewind
   tries=tries+1; local n=#ck; if n==0 then finish("dead") return end
   ck[n].fail=ck[n].fail+1; if ck[n].fail>(8+#ck%3) and n>1 then table.remove(ck); n=n-1; ck[n].fail=ck[n].fail+1 end
   local c=ck[n]; pend={n=4,f=c.f,kn=c.kn,id=c.id}; lastck=c.f; K:set_value(c.kn); F:set_value(1); Z:set_value(0); return end
 lastlives=lv
 if f-lastck>=177 and holdn==0 and (q==4) then local id=(#ck%60); lastck=f; ck[#ck+1]={f=f,kn=kn,id=id,fail=0}; if #ck>50 then for i=1,#ck-50 do end end; m:save(STN..id); saved=f end
 if score()>=TARGET or r(0x46)+1>=E("WAVE",99) then finish("target") return end
 if f>=LIM or tries>E("TRIES",400) then finish("limit") end
end)
