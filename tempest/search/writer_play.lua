-- writer_play: NO MEMORY WRITES. Starts right after the lost life with nine spikes made by play. Taken from writer.lua: from a saved real game (score >= 180000, flag armed) with the 16 spikes set by hand (SP), real shots and knob write the loader. Reads memory; the only write is the spikes at the start.
local m=manager.machine; if TT then print("RESET SEEN") m:exit() return end; TT=1
local function E(n,d) return tonumber(os.getenv(n) or d) end
local cpu=m.devices[":maincpu"]; local mem=cpu.spaces["program"]; local P=m.ioport.ports; local function r(a) return mem:read_u8(a) end
local coin,S1,F,Z,S2,K=P[":IN0"]:field(4),P[":IN2"]:field(0x20),P[":BUTTONSP1"]:field(2),P[":BUTTONSP1"]:field(1),P[":IN2"]:field(0x40),P[":KNOBP1"]:field(15)
local function say(...) print(string.format(...)) end
math.randomseed(E("SEED",1)); local DBG=E("DBG",0)
local L={}; for l in io.lines(os.getenv("MOVIE")) do L[#L+1]=l end; local N0=#L
local f=N0; local kn=tonumber(L[N0]:sub(2,2),16)
local function put(l) local b=l:byte(1)-48; coin:set_value(b&1); S1:set_value((b>>1)&1); F:set_value((b>>2)&1); Z:set_value((b>>3)&1); S2:set_value((b>>4)&1); K:set_value(tonumber(l:sub(2,2),16)) end
local function out(fi,o,k) local b=4*fi+((o&0x20~=0) and 2 or 0)+((o&0x40~=0) and 16 or 0); L[f]=string.char(48+b)..string.format("%X",k); put(L[f]) end
local mode={}; local function newmode() mode={avoid=0x28+math.random(0,0x20),near=math.random()*6,zapn=99,jit=math.random()*0.08} end; newmode()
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
    if ty==3 then s=s-60; if r(0x3ab)<=E("KEEP",2) then s=s-400 end end; if ty==4 then s=s-E("FUSEP",90); if h<0x30 then dang[l]=dang[l]+150; dang[(l+1)&15]=dang[(l+1)&15]+80 end end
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
 -- careful fire: only at something in front of the spike in this lane, never at the last spikers
 if q==4 then local lh=r(0x3ac+me); if lh==0 then lh=0xf0 end; local use,sp,only=false,false,true
  for i=0,6 do local h=r(0x2df+i); if h~=0 then local l=r(0x2b9+i)&15; local ty=r(0x283+i)&7; if ty~=3 then only=false end
    if l==me or (ty~=3 and ((l+1)&15==me or (l-1)&15==me) and h<0x60) then if ty==3 then sp=true elseif h<lh+14 then use=true end end end end
  if r(0x3ab)<=E("KEEP",2) and sp and not use then use=false elseif sp then use=true end
  for i=8,11 do if r(0x2d3+i)~=0 and (r(0x2ad+i)&15)==me then use=true end end
  if not use then fi=0 end end
 local want=tgt*16+8; local pos=(r(0x51)-r(0x50))&255; local d=want-pos; if not open then d=((d+128)&255)-128 end
 local stp=0; if math.abs(d)>5 then stp=d>0 and math.min(7,d) or math.max(-7,d) end
 if math.random()<mode.jit then stp=math.random(-3,3) end
 return fi,z,-stp
end
local BASE=0x6e; local LN=E("LN",7); local planend=0
local V={[0x14]=0x84,[0x15]=0x53,[0x16]=0xb0,[0x17]=0xc,[0x20]=0x50,[0x21]=0x2,[0x24]=0x6,[0x25]=0x4c,[0x26]=0x90,[0x27]=0xfc,[0x28]=0xb0,[0x29]=0x6,[0x30]=0xa5,[0x31]=0x50,[0x32]=0x95,[0x33]=0xb9,[0x34]=0xe8,[0x35]=0xb0,[0x36]=0xdd}
local function bcd(d,n) local v=(d>>4)*10+(d&15)+n; v=v%100; return (v//10)*16+v%10 end
local IT,FR=4.0634921,16.6666667
local now=function() return m.time:as_double()*1000 end
local TI,Ts,Td,G=0,0,0,0; local cons={}; local planned={}; local live=false; local fail=nil; local phase="play"; local GOAL=E("GOAL",179999); local shots={}; local dg=0; local lastfire=0; local fired={}
local S=function(g) return Ts+(g-G)*9*IT end; local dur=1

local function POS() local s=(kn-r(0x52))&15; if s>=8 then s=s-16 end; return (r(0x51)-r(0x50)-s)&255 end
local OPS={0,0x20,0x40,0x60}; local Y0=E("Y0",0x19)
local ALT={[0x20]={0x90,0x50,0xd0}}; local path={}; local lastplan=0
local function steps(g0,g1,TI0) -- number of knob steps that count between the frame starts g and g+1, for g=g0..g1
 local t={}; local tn=TN or (math.floor(now()/FR+0.01))*FR; for n=1,(g1-g0+3)*3 do local x=tn+n*FR; local e=TI0; if e<=x then e=e+math.ceil((x-e)/IT+1e-6)*IT end; for g=g0,g1 do if e<=S(g)+1 and e>S(g-1)+1 then t[g]=(t[g] or 0)+1 end end end
 for g=g0,g1 do t[g]=t[g] or 0 end; return t end
local function simulate(plan) -- plan: list {g=,l=}; slots 7..0 in the game's order; returns inc[g], last impact
 local h={}; for l=0,15 do h[l]=r(0x3ac+l) end; local sh={}; local inc={}; local last=0; local pg={}; for _,p in ipairs(plan) do pg[p.g]=p.l end; local lp=#plan>0 and plan[#plan].g or 0
 for i=0,7 do local y=r(0x2d3+i); if y~=0 then sh[i]={y=y,l=r(0x2ad+i)&15,c=r(0x2f2+i)} end end
 for g=G+1,G+70 do
  if pg[g] then local ok=false; for i=7,0,-1 do if not sh[i] then sh[i]={y=Y0-9,l=pg[g],c=0}; ok=true; break end end; if not ok then return inc,0 end end
  local alive=false
  for i=0,7 do local s=sh[i]; if s then s.y=s.y+(s.c==0 and 9 or 5); if s.y>=0xf0 then s.top=true end end end
  for i=7,0,-1 do local s=sh[i]; if s then alive=true; local H=h[s.l]
    if H>0 and s.y>=H then h[s.l]=s.top and 0 or s.y; inc[g]=(inc[g] or 0)+1; last=g; s.c=s.c+1 end
    if s.c>=2 or s.top then sh[i]=nil end end end
  if not alive and g>lp then break end end
 return inc,last end
local function evaluate(plan,cn) -- constraints from the digits; nil when not allowed
 local inc,last=simulate(plan); if last==0 then return end
 local C={}; local D=dg; local ph=phase; local fr={}; for _,p in ipairs(plan) do if fr[p.g] then return end; fr[p.g]=true; C[p.g]={lo=p.l*16,hi=p.l*16+15,fire=true,lane=p.l} end
 local pts=0; local d1
 local ext=0; for g=G+1,last+8 do local n=inc[g] or 0; if g>last+1 and D~=0x33 then break end
  if n>0 then
   if ph=="write" and V[D] then if fr[g-1] then return end; if g-1<=G then return end; C[g-1]={v=ALT[D] or {V[D]},d=D} end
   for k=1,n-1 do local q=bcd(D,k); if ph=="write" and V[q] then return end end
   local o=D; D=bcd(D,n); pts=pts+n
   if ph=="pre" then if D<o then if D~=1 then return end; ph="one"; d1=g end
   elseif ph=="one" then ph="write" 
   elseif D<o then return end
   if ph=="write" then if D==0x40 then D=0x41 end; if D==0x33 and not inc[g+1] then if C[g] then C[g].m4=true else C[g]={m4=true} end end; if D>0x43 then return end; if V[D]==nil and (D==2 or D==9) and false then return end end
  elseif ph=="one" and g>d1 then return
  elseif ph=="write" and D==0x33 and n==0 then if C[g] then C[g].m4=true else C[g]={m4=true} end end
 end
 if ph=="one" then return end
 if ph=="pre" and D==0x99 and (last-G)<0 then return end
 for i=8,11 do local y=r(0x2d3+i); if y~=0 then local e=EV[i] or 9; local gh=G+math.ceil((y-0x10)/e); for g=math.max(G+1,gh-1),gh do if g<=last+1 then C[g]=C[g] or {any=true}; C[g].av=C[g].av or {}; C[g].av[r(0x2ad+i)&15]=true end end end end
 return C,last,pts,D,ph end
EV={}; EY={}
local function dp(C,last,cn,pos) -- path of the knob value through all constraints
 local F0={[pos]=true}; local cur={[pos]=-1}; local hist={}; local prevg=G
 local gs={}; for g in pairs(C) do gs[#gs+1]=g end; table.sort(gs)
 for _,g in ipairs(gs) do local c=0; for q=prevg+1,g do c=c+cn[q] end; if c==0 then return end
  local set={}; if C[g].lo then local a,b=C[g].lo,C[g].hi; for k=a+1,b-1 do if not C[g].m4 or k&4==0 then set[k]=0 end end elseif C[g].v==nil then for k=0,255 do if not C[g].m4 or k&4==0 then set[k]=0 end end else for _,v in ipairs(C[g].v) do for _,o in ipairs(OPS) do if g>G+1 or o==((cons[g] and cons[g].v) and cons[g].o or 0) then set[(v-o)&255]={o,v} end end end end
  if C[g].av then for k in pairs(set) do if C[g].av[k>>4] then set[k]=nil end end end
  local nx={}; for k,_ in pairs(set) do local bc,bp=1e9; for p in pairs(cur) do local d=((k-p+128)&255)-128; if d<=8*c and d>=-7*c or c>=18 then local cst=math.abs(d)/c+cost0(cur[p]); if cst<bc then bc=cst; bp=p end end end; if bp then nx[k]=bc; hist[g]=hist[g] or {}; hist[g][k]=bp end end
  if next(nx)==nil then return end; cur=nx; hist[g].set=set; prevg=g end
 local bk,bc=nil,1e9; for k,c in pairs(cur) do if c<bc then bk,bc=k,c end end
 local out={}; for i=#gs,1,-1 do local g=gs[i]; local s=hist[g].set[bk]; out[g]={K=bk}; if C[g].lo then out[g].fire=true; out[g].lane=C[g].lane elseif C[g].v==nil then out[g].free=true else out[g].o=s[1]; out[g].v=s[2]; out[g].d=C[g].d end; bk=hist[g][bk] end
 return out,bc end
function cost0(c) return c<0 and 0 or c end
local function pick()
 local pos=POS(); local ok={}; local n=0; local blocked={}
 for l=0,LN-1 do local h=r(0x3ac+l); if h>0 then local good=true; for i=0,6 do local e=r(0x2df+i); local el=r(0x2b9+i)&15; if e~=0 and (el==l or ((r(0x283+i)&7)~=3 and (el+1)&15==l)) and e<h+30 then good=false end end; if good then ok[#ok+1]=l; n=n+1 end end end
 if n==0 then fail="no lane" return end
 local cn=steps(G+1,G+70,TI); local best,bx=1e9
 local air=0; for i=0,7 do if r(0x2d3+i)~=0 then air=air+1 end end; if air>=8 then return end
 local RATE=E("RATE",2.6); local function rank(pl) local C,last,pts,D,ph=evaluate(pl,cn); if not C then return end; local sc=(last-G)-pts*RATE
   if phase~="write" and ph=="write" then sc=sc-6 end; if ph=="write" and D>=0x40 and D~=0x43 then sc=sc+((D==0x41) and 2 or 12) end; if ph=="write" and D==0x43 then sc=sc-8 end
   local o=dp(C,last,cn,pos); if o then return sc,{o=o,last=last,p=pl,D=D,pts=pts} end; return nil end
 local beam={}; local W=E("BEAM",7)
 local function grow(from,list) local g0=#from>0 and from[#from].g or G+1; local l0=#from>0 and from[#from].l or pos//16
   for d=1,(#from>0 and 5 or 9) do for _,l in ipairs(ok) do local near=math.abs(((l-l0+8)&15)-8); if near<=1+d*0.9 and (#from==0 or near<=2) and (#from==0 or math.random()<0.8) and (#from>0 or d%2==1 or math.random()<0.5) then
     local p={}; for i,x in ipairs(from) do p[i]=x end; p[#p+1]={g=g0+d,l=l}; list[#list+1]=p end end end end
 local base={}; if BP then for _,x in ipairs(BP) do if x.g>G then base[#base+1]=x end end end; if #base>0 then if base[#base].g>G+4 or #base+air>=8 then return end; local s=rank(base); if not s then return end; best=s end
 local cur={base}
 for depth=1,math.min(8-air-#base,E("DEPTH",6)) do local list={}; for _,pl in ipairs(cur) do grow(pl,list) end; local sc={}
   for _,pl in ipairs(list) do local s,b=rank(pl); if s then if s<best then best=s; bx=b end; sc[#sc+1]={s=s+math.random()*0.5,p=pl} end end
   table.sort(sc,function(x,y) return x.s<y.s end); cur={}; for i=1,math.min(W,#sc) do cur[i]=sc[i].p end; if #cur==0 then
     if depth==1 then -- a pair may be allowed where a single shot is not (99, or 39)
       for i=1,math.min(#list,14) do local l2={}; grow(list[math.random(#list)],l2); for _,pl in ipairs(l2) do local s,b=rank(pl); if s then if s<best then best=s; bx=b end; cur[#cur+1]=pl; if #cur>=W then break end end end; if #cur>=W then break end end end
     if #cur==0 then break end end end
 if not bx and #base>0 then return end
 if not bx then nop=(nop or 0)+1; if nop>25 and air==0 then fail="no plan" end return end
 nop=0; BP=bx.p; for g in pairs(cons) do if g>G then cons[g]=nil end end; for g,c in pairs(bx.o) do cons[g]=c end; lastfire=bx.p[#bx.p].g; planend=bx.last
 if DBG>0 then local s=""; for _,p in ipairs(bx.p) do s=s..string.format(" %d:%X",p.g-G,p.l) end; say("  G%d f%d digits %02X plan%s -> %02X at +%d",G,f,dg,s,bx.D,bx.last-G) end
end
local LNX
T1=mem:install_read_tap(0xd704,0xd704,"irq",function(o) if cpu.state["CURPC"].value==o then TI=now() end end)
T2=mem:install_read_tap(0x9749,0x9749,"cur",function(o) if live and cpu.state["CURPC"].value==o then G=G+1; Ts=TI+0.1; SDL=now()-Ts end end)
if DBG>2 then T10=mem:install_write_tap(0x01,0x01,"w01",function(o,d) if TR and live and phase=="kill" then TR[#TR+1]=string.format("         write 01=%02X by %04X t%.1f",d,cpu.state["CURPC"].value,now()-Ts) end end); T9=mem:install_write_tap(0x82,0xa7,"wrs",function(o,d) if TR and live and phase=="write" and o~=0xa1 and o~=0x88 and o~=0x90 and o~=0x91 then TR[#TR+1]=string.format("         write %02X=%02X by %04X t%.1f",o,d,cpu.state["CURPC"].value,now()-Ts) end end) end
T3=mem:install_read_tap(0xb1b6,0xb1b6,"dsp",function(o) if not live or cpu.state["CURPC"].value~=o then return end
 Td=now(); dur=Td-Ts; local nd=r(0x40)
 if cons[G-1] and cons[G-1].v then local c=cons[G-1]; local got=r((BASE+c.d)&255); if c.d==0x25 and false then end; if got~=c.v then fail=string.format("digits %02X wrote %02X, wanted %02X (K %02X got %02X, o %02X raw %02X, late %.1f/%.1f dur %.1f frames %s)",c.d,got,c.v,c.K,KK or 0,c.o,RAWN or 0,DTN or 0,SDL or 0,DU1 or 0,BH or "") end end
 if cons[G] and cons[G].fire then local hit=false; for i=0,7 do if r(0x2d3+i)~=0 and r(0x2d3+i)<=0x1a and r(0x2ad+i)==cons[G].lane then hit=true end end; if not hit then fail=string.format("shot not fired in time (want lane %X) lane %X K %02X late %.1f dur %.1f frames %s",cons[G].lane,r(0x200),r(0x51),Td-(PD or 0),dur,BH or "") end end
 do local s=""; for i=0,7 do if r(0x2d3+i)~=0 then local l=r(0x2ad+i)&15; s=s..string.format(" l%X:%02X/%d(%02X)",l,r(0x2d3+i),r(0x2f2+i),r(0x3ac+l)) end end; for i=0,6 do if r(0x2df+i)~=0 then s=s..string.format(" E%d@%X:%02X",r(0x283+i)&7,r(0x2b9+i)&15,r(0x2df+i)) end end; TR=TR or {}; TR[#TR+1]=string.format("     G%d d%02X K%02X%s",G,nd,r(0x51),s); while #TR>(DBG>2 and 40 or 5) do table.remove(TR,1) end end
 for i=8,11 do local y=r(0x2d3+i); if y~=0 and EY[i] and EY[i]>y then EV[i]=EY[i]-y end; EY[i]=y end
 KK=r(0x51); RAWP=RAWN; RAWN=r(0x4c); DTP=DTN; DTN=Td-(PD or 0); DU0=DU1; DU1=dur; PD=Td+9*IT; local prev=dg; dg=nd
 if SPV[7] and (phase=="write" or phase=="pre" or phase=="kill") then for l=LN,15 do if r(0x3ac+l)~=SPV[l] then fail=string.format("spike %X is %02X",l,r(0x3ac+l)) end end end
 if phase=="write" and r(1)~=1 and r(1)~=0x9c then fail=string.format("$01 is %02X",r(1)) end
 if phase=="pre" and r(1)==0 and nd<0x20 then fail="99 passed wrongly" end
 if phase=="pre" and r(1)==1 then phase="write"; g01=G; say("frame %d: digits %02X, $01=1, the spikes run from now on",f,nd) end
 -- shots in the air
 local ns=0; local gI=1e9; local cnt=0; for i=0,7 do local y=r(0x2d3+i); if y~=0 then ns=ns+1; local h=r(0x3ac+(r(0x2ad+i)&15)); local c=r(0x2f2+i); local g=G+(c>0 and 1 or n_of(y,h)); if h>0 then if g<gI then gI=g; cnt=1 elseif g==gI then cnt=cnt+1 end end; if c>0 then gI=-1 end end end
 if DBG>1 then say(" G%d f%d d%02X K%02X raw%02X ns%d gI%d $01 %02X lane %d dur %.1f",G,f,nd,r(0x51),r(0x4c),ns,gI-G,r(1),r(0x200),dur) end
 
 if phase=="write" and dg==0x43 then phase="kill"; ksh=nil; GK=G end
 if phase=="kill" then
  if G>(GK or G)+90 then fail="no kill" end; if not GK then GK=G end
  if dg~=0x43 and dg~=0x93 then fail=string.format("kill missed %02X",dg) end
  if not ksh and ns==0 and not fail and (skip or 0)==0 then local pos=POS(); local bs=1e9; local B
   for i=0,6 do local y=r(0x2df+i); local ty=r(0x283+i)&7; if y~=0 and (ty==3 or ty==0) then local l=r(0x2b9+i)&15; local h=r(0x3ac+l); if h==0 then h=0xf0 end
     if ty==0 and r(0x283+i)&0x80~=0 then if r(0x283+i)&0x40~=0 then l=(l+1)&15 end end
     local v=(ty==3 and 5.2 or 3.7)*((r(0x28a+i)&0x80~=0) and -1 or 1); if y<=0x20 then v=0 end
     if y<=h+4 or y<0x20 then for q=0,3 do local kc=0x9c-0x20*q; local function dd(a,b) return math.abs(((a-b+128)&255)-128) end
       for k=l*16+1,l*16+14,4 do local go=math.max(2,math.ceil(dd(pos,k)/14)+1); local fl=(y-v*go-0x19)/(9+v); local tr=math.ceil(dd(k,kc)/14); if fl>=tr+1 or (tr==0 and fl>=2) then local c=go+fl+math.random()*4; if c<bs then bs=c; B={g=G+go,l=l,k=k,kc=kc,o=0x20*q,tr=math.max(tr,2),fl=fl,e=i,ty=ty,y=y} end end end end end end end
   if B then ksh=B.g; for g in pairs(cons) do if g>G then cons[g]=nil end end; cons[B.g]={K=B.k,lane=B.l,fire=true}; for g=B.g+B.tr,B.g+45 do cons[g]={K=B.kc,o=B.o} end; lastfire=B.g
    if DBG>0 then say("  G%d f%d kill shot at enemy %d type %d lane %X y%02X: fire +%d, then hold K%02X o%02X, about %d frames",G,f,B.e,B.ty,B.l,B.y,B.g-G,B.kc,B.o,B.fl//1) end end
  elseif ksh and G>ksh+1 and ns==0 and dg==0x43 then ksh=nil end
 end
 if (G>=lastfire or BP) and G>=(skipG or 0)-1 and not fail and dg~=0x43 and (skip or 0)==0 and (phase=="pre" or phase=="write") then pick() end
end)
local function knob() -- called at the notifier: returns buttons and knob step
 local tn=now(); local ek=TI+IT; while ek<tn do ek=ek+IT end; ek=ek+0.05; local eb=ek; while eb<tn+FR do eb=eb+IT end; local eb2=eb; while eb2<tn+2*FR do eb2=eb2+IT end
 local o,fi=0,0
 for g=G+1,G+4 do local c=cons[g]; if c then local s,d=S(g),S(g)+dur; if c.o and d-9<eb+FR and d+6>=eb then o=c.o end; if c.fire and s-10<eb+IT+FR and s+6>=eb+IT then fi=1 end end end
 -- knob
 local pos=POS(); local want
 for g=G+1,G+40 do local c=cons[g]; if c and S(g)>=ek-1 then if c.K then want=c.K end; break end end
 local d=want and ((want-pos+128)&255)-128 or 0; if d>8 then d=8 elseif d<-7 then d=-7 end
 return fi,o,d
end
local ck; local CK={}; local ckf,ckd=0,-1; local tries=0; local pend; local FIX=os.getenv("SP")
local function finish(w) if HS then local hf=io.open("hash.txt","w"); for a=1,#L do if HS[a] then hf:write(a," ",HS[a],"\n") end end; hf:close() end; for k,v in pairs(STAT) do say("STAT %s %d",k,v) end; say("END %s f=%d digits %02X tries %d",w,f,r(0x40),tries); local s=""; for a=0x8e,0xa7 do s=s..string.format("%02X ",r(a)) end; say("8E..A7: %s",s); local o=io.open(os.getenv("OUT") or "wr.txt","w"); for i=1,f do o:write(L[i] or L[N0],"\n") end; o:close(); m:exit() end
SPV={}; do local i=0; for x in (FIX or ""):gmatch("%x+") do SPV[i]=tonumber(x,16); i=i+1 end end
function QUIET() if r(0x3ab)>0 then return false end; local air=0; for i=0,7 do if r(0x2d3+i)~=0 then air=air+1 end end; local n=0; local t=1e9; local why=""; for i=0,6 do local y=r(0x2df+i); if y~=0 then local ty=r(0x283+i)&7; local w
   if ty==3 then local sl=r(0x2b9+i)&15; if sl>=LN and (r(0x28a+i)&0x80==0 or y<SPV[sl]) then why=why.."L" end; w=(r(0x28a+i)&0x80~=0) and (0xf0-y)/5.2+58 or (y-0x20+0xd0)/5.2+58 elseif ty==2 or ty==0 then w=(y-0x18)/3.7 elseif ty==1 then local q=0x20; w=(y>0xa0) and (y-0xa0)/3.7+(0xa0-q)/1.25 or (y-q)/1.25 else w=0; why=why.."F" end; n=n+1; if w<t then t=w end end end; WLEFT=t
 for i=0,7 do if r(0x2d3+i)~=0 and (r(0x2ad+i)&15)>=LN then why=why.."A" break end end; if t<E("WMIN",70) then why=why.."T"..(t//10) end; if n==0 then why="none" end; STAT[why]=(STAT[why] or 0)+1; return why=="" end
STAT={}
st=0; local si,hold,v,lastb,t0=1,0,0,nil,0
function raw(b) local k=(lastb or b)&15; lastb=b; local bb=(((b>>4)&1)<<3)|(((b>>5)&1)<<2)|(((b>>6)&1)<<1)|(((b>>7)&1)<<4); L[f]=string.char(48+bb)..string.format("%X",k); put(L[f]) end
function ld(j) ST={}; for l in io.lines("../"..(os.getenv("PROG") or "st")..j..".txt") do local k,t=l:match("(%w+) (.*)"); ST[k]={}; for x in t:gmatch("%x+") do ST[k][#ST[k]+1]=tonumber(x,16) end end; ORG=ST.ORG[1] end
W93={}; T11=mem:install_write_tap(0x93,0x93,"w93",function(o,d) if live then W93[#W93+1]=string.format("%02X:%04X@G%d",d,cpu.state["CURPC"].value,G); if #W93>8 then table.remove(W93,1) end end end)
T5=mem:install_read_tap(0x8e,0x8e,"s2",function(o) if not GU and st==0 and live and not fail and phase=="kill" and cpu.state["CURPC"].value==o then GU=true; local bad=""; for d,x in pairs(V) do local g=r((BASE+d)&255); if d==0x25 then x=0x4e end; if g~=x and not (d==0x20 and (g==0x90 or g==0xd0)) then bad=bad..string.format(" %02X:%02X",BASE+d,g) end end; GU=false; if bad~="" then fail="loader bytes"..bad return end; GU=true;
 st=1; t0=f; live=false; local e=r(0x4e); local j=0; for i=0,7 do j=j+((e>>i)&1) end; J=j; ld(j); kn=r(0x52)&15; v=r(0x50); local s=""; for a=0x82,0xa6 do s=s..string.format("%02X ",r(a)) end; say("writes to $93: %s; $42 %02X $0455 %02X G%d",table.concat(W93," "),r(0x42),r(0x455),G); say("frame %d: LOADER RUNS at $008E, digits %02X, X=%02X, %d old button edges, tries %d, bytes %s",f,r(0x40),cpu.state["X"].value,j,tries,s) end end)
T6=mem:install_read_tap(0x55,0x5b,"s3",function(o) if st==1 and o==ORG and cpu.state["CURPC"].value==o then st=2; say("frame %d: second loader runs at $%04X after %d frames",f,o,f-t0); si=0; wt=0; lastb=nil end end)
T7=mem:install_read_tap(0x500,0x5ff,"pl",function(o) if st==2 and cpu.state["CURPC"].value==o then st=3; t0=f; say("frame %d: OWN PROGRAM RUNS at $%04X",f,o) end end)
function stage()
 if (st==1 or st==2) and f-t0<E("SD",0) then GU=true; local s=""; for a=0x53,0x60 do s=s..string.format("%02X ",r(a)) end; say("  f%d st%d si%d v%02X TBHD %02X otb %02X raw %02X edges %02X PC %04X X %02X P %02X | %s",f,st,si,v,r(0x50),r(0x52),r(0x4c),r(0x4e),cpu.state["PC"].value,cpu.state["X"].value,cpu.state["P"].value,s); GU=false end
 if st==1 then if f-t0<3 then out(0,0,kn) return end
  if hold==1 then out(0,0,kn); hold=0; si=si+1 elseif si<=#ST.L1 then local d=((ST.L1[si]-v+128)&255)-128; if d>7 then d=7 elseif d<-7 then d=-7 end; kn=(kn+d)&15; v=(v+d)&255; local go=v==ST.L1[si]; out(go and 1 or 0,0,kn); if go then hold=1 end else out(0,0,kn) end
 elseif st==2 then si=si+1; if si<=#ST.L2 then raw(ST.L2[si]) else raw(ST.L2[#ST.L2]) end
 elseif st==3 then L[f]="00"; put("00"); if f==t0+120 then m.video:snapshot(); say("alive two seconds later: PC=%04X SP=%02X",cpu.state["PC"].value,cpu.state["SP"].value&255); finish("PROGRAM RUNS") end end
 if f-t0>3000 then say("stuck st %d si %d PC %04X",st,si,cpu.state["PC"].value); finish("stuck") end
end
local boot=0; BAD={}; for _,x in ipairs{0,1,2,5,9} do BAD[x]=true end
SUB=emu.add_machine_frame_notifier(function()
 TN=now()
 if boot<6 then boot=boot+1; put(L[N0]); if boot==5 then m:load(os.getenv("STATE")); boot=6 end return end
 if pend then pend.n=pend.n-1; if pend.n>0 then put(L[math.max(1,ck.f-pend.n)]) return end
   if pend.n==0 then put(L[ck.f]); m:load("wck"..ck.id) return end
   f=ck.f; kn=ck.kn; G,Ts,Td,dur=ck.G,ck.Ts,ck.Td,ck.dur; cons={}; planned={}; phase=ck.phase; dg=ck.dg; lastfire=G+1; skipG=G+2; BP=nil; ksh=nil; GK=nil; planend=G; nop=0; fail=nil; pend=nil; live=true; skip=math.random(0,3) end
 f=f+1
 if E("HASH",0)>0 and st==0 then HS=HS or {}; local h=0; for a=0,0xff do h=(h*31+r(a))&0xffffffff end; for a=0x200,0x3ff do h=(h*31+r(a))&0xffffffff end; HS[f]=string.format("%08X %02X%02X%02X %02X %02X",h,r(0x42),r(0x41),r(0x40),r(0x53),r(0x50)) end
 if st>0 then stage() return end
 if f==N0+1 then live=true; Ts=now(); dg=r(0x40); lastfire=G+2; phase="pre"; planend=G; ckd=-1; for i=0,15 do SPV[i]=r(0x3ac+i) end; say("start f%d digits %02X nymphs %d lives %02X spikes %02X %02X %02X %02X %02X %02X %02X %02X %02X",f,dg,r(0x3ab),r(0x48),SPV[7],SPV[8],SPV[9],SPV[10],SPV[11],SPV[12],SPV[13],SPV[14],SPV[15]) end
 local q=r(0)
 if phase=="play" and f>N0+3 and r(0x201)>=0x80 and q==4 and r(0x40)>=E("DLO",0x86) and r(0x40)<=0x97 and r(0x48)>=2 and r(0x3ab)>=E("NLEFT",3) and r(0x3ab)<=E("NMAX",8) and (r(0x42)>=0x18 or score()>=179900) then phase="respawn"; fail=nil; say("frame %d: life lost with digits %02X, %d nymphs, lives %d",f,r(0x40),r(0x3ab),r(0x48)) end
 if phase=="respawn" then if q==4 and r(0x201)<0x80 then phase="pre"; lastfire=G; planend=G; ckd=-1; dg=r(0x40); say("frame %d: next life starts, digits %02X, nymphs %d lives %d spikes %02X %02X %02X; spikes set by hand now",f,dg,r(0x3ab),r(0x48),r(0x3ac),r(0x3ad),r(0x3ae));  elseif f>N0+E("LIM",4000) or r(0x46)>99 then finish("limit") return else f=f; if r(0x40)>=0x98 or q==0x0c then fail="respawn" else out(0,0,kn) return end end end
 if not fail and f>N0+3 and (q~=4 or r(0x201)>=0x80) and r(1)~=0x9c then fail=string.format("state %02X dead %02X",q,r(0x201)) end
 if fail and ck then tries=tries+1; if DBG>0 then say("  f%d fail: %s (digits %02X)",f,fail,r(0x40)); if DBG>1 and TR and phase~="play" then for _,x in ipairs(TR) do say("%s",x) end end end; if tries>E("TRIES",300) then finish("too many") return end; ck.fail=ck.fail+1; if ck.fail>5+#CK%4 and #CK>1 then local n=1; if math.random()<0.35 then n=math.random(1,5) end; for i=1,n do if #CK>1 then table.remove(CK) end end; ck=CK[#CK]; ck.fail=ck.fail+1 end; f=ck.f; ckf=f; ckd=ck.dg; newmode(); pend={n=4}; live=false; fail=nil; put(L[ck.f-3]) return end
 if fail and not ck then finish(fail) return end
 local fi,o,d
 if phase=="play" and r(0x3ab)==0 and lastnym~=0 then local s=""; for i=0,6 do local y=r(0x2df+i); if y~=0 then s=s..string.format(" %d@%X:%02X%s",r(0x283+i)&7,r(0x2b9+i)&15,y,r(0x28a+i)&0x80~=0 and "v" or "^") end end; say("  nym0 f%d d%02X%s P%02X",f,r(0x40),s,r(0x157)) end; lastnym=r(0x3ab)
 if phase=="play" then local dd=r(0x40); local en=0; for i=0,6 do if r(0x2df+i)~=0 then en=en+1 end end
   if r(0x42)>=0x18 and (BAD[dd] or r(0x42)>=0xd0) then fail=string.format("bad digits %02X",dd) end
   if not fail and (r(0x42)>=0x18 or score()>=E("FROM",179900)) and QUIET() and dd>=E("DLO",0x60) and dd<=0x97 then phase="pre"; lastfire=G; planend=G; ckd=-1; say("frame %d score %d nymphs %d enemies %d, %d frames of peace: spikes set by hand now",f,score(),r(0x3ab),en,WLEFT//1);  end
 end
 if phase=="play" then fi,_z,d=decide(); o=0; if fi==0 then end; d=-d elseif skip and skip>0 then skip=skip-1; fi,o,d=0,0,math.random(-7,7) else fi,o,d=knob() end
 kn=(kn-d)&15; out(fi,o,kn); BH=string.format("%s %02X@%.1f",(BH or ""):sub(-40),o+fi*16,now()-Td); if TR and live then local s=""; for g=G+1,G+9 do local c=cons[g]; if c then s=s..string.format(" %d:%s%s",g,c.fire and "F" or "",c.v and string.format("v%02Xo%02X",c.v,c.o) or "") end end; TR[#TR+1]=string.format("       f%d G%d t%.1f fi%d o%02X K>%02X ph %s lf %d%s",f,G,now()-Ts,fi,o,POS(),phase,lastfire,s) end
 local quiet=true; for g=G-1,G+2 do if cons[g] and (cons[g].v or cons[g].fire) then quiet=false end end
 if phase~="play" then for i=0,7 do if r(0x2d3+i)~=0 then quiet=false end end; if r(0x40)==ckd then quiet=false end elseif f-ckf<120 then quiet=false end
 if quiet and f>N0+6 and Td>Ts and (fi==0 or phase=="play") and not fail then ckd=r(0x40); ckf=f; local id=#CK%50; m:save("wck"..id); CK[#CK+1]={f=f,kn=kn,G=G,Ts=Ts,Td=Td,dur=dur,phase=phase,dg=r(0x40),id=id,fail=0}; ck=CK[#CK]; if DBG>0 then say(" ck %d f%d score %d %s",#CK,f,score(),phase) end end
 if st>0 then return end
 if f>N0+E("LIM",4000) then finish("limit") end
end)
