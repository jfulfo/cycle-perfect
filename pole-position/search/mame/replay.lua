-- Plays two input lists (and an autopilot around them) for Pole Position in MAME. Keeps a second, correctly added score beside the game's own.
local m=manager.machine
local set=emu.romname()
local p=m.ioport.ports
local s1=m.devices[":sub1"].spaces["program"]
local cpu=m.devices[":sub1"]
local jp=(set=="poleposj")
local dA,dB=p[":DSWA"],p[":DSWB"]
local function dip(port,mask,v) for n,f in pairs(port.fields) do if f.mask==mask then f.user_value=v end end end
if jp then dip(dA,0x60,0) dip(dA,0x80,0) dip(dB,0x07,4) dip(dB,0x38,0x28) dip(dB,0x40,0x40)
else dip(dA,6,0) dip(dA,1,0) dip(dB,0xe0,0xa0) dip(dB,0x1c,0x10) dip(dB,2,0) end
local gas,st,gear,coin
for n,f in pairs(p[":ACCEL"].fields) do gas=f end
for n,f in pairs(p[":STEER"].fields) do st=f end
for n,f in pairs(p[":IN0"].fields) do if f.mask==2 then gear=f elseif f.mask==16 then coin=f end end
local CL=io.open("controls.log","w") local cv={dial=0,gas=0,brk=0,gear=0,coin=0} local function wrapf(f,k) return setmetatable({},{__index=function(_,q) if q=="set_value" then return function(_,v) cv[k]=v f:set_value(v) end end return f[q] end}) end
gas=wrapf(gas,"gas") st=wrapf(st,"dial") gear=wrapf(gear,"gear") coin=wrapf(coin,"coin")
local function r16(a) return s1:read_u16(a) end
local function s16(a) local v=r16(a) if v>=32768 then v=v-65536 end return v end
local function bcd(v) local r,mul=0,1 for i=1,8 do r=r+(v&15)*mul v=v>>4 mul=mul*10 end return r end
LOG=io.open((os.getenv("OUT") or "ref")..".add","w")
local fr,dial=0,0
local X=tonumber(os.getenv("X") or "0") local K=tonumber(os.getenv("K") or "200")
local shadow,prev,badn,hiw=0,0,0,0
local on=false
tapw=s1:install_write_tap(0x81b8,0x81bb,"sc",function(off,data,mask)
  if off<0x81ba then hiw=data else local new=bcd((hiw<<16)|data)
    if new==0 then shadow=0 prev=0 return end
    if on then
      local d=new-prev
      local q
      local s8=r16(0x8012) local t8=r16(0x8014)
      if d>=19000 then q=20000 elseif d>=4900 then q=5000
      else q=(s1:read_u32(0x8170)>>1)//0x4300 if r16(0x81b4)==0 then q=0 end end
      LOG:write(string.format("%d %d %08x %d/%d\n",fr,q,(hiw<<16)|data,s8,t8))
      if d~=q then badn=badn+1 end
      shadow=shadow+q prev=new end end end)
local last=""
local lastlap=-1
-- records a reference: every frame 0x8000-0xAFFF, registers of both Z8002 (first frame), every Z80 write to the shared input cells
local OUT=os.getenv("OUT") or "ref"
local FS=tonumber(os.getenv("FS") or "1000")
local fram=io.open(OUT..".ram","wb") local fz=io.open(OUT..".z80","w") local freg=io.open(OUT..".reg","w")
local scr=m.screens[":screen"] local mainp=m.devices[":maincpu"].spaces["program"]
local s2=m.devices[":sub2"]
local function vp() local t=scr:time_until_vblank_start() if type(t)~="number" then t=t.attoseconds/1e18+t.seconds end return math.floor(264-t*60.606060606*264+0.0001) end
local t8b={} local nf=0
tz=mainp:install_write_tap(0x4000,0x5fff,"z80w",function(off,data,mask)
  if nf>0 then local a=0x8001+2*(off-0x4000) if a~=0x8031 or t8b[a]~=data then t8b[a]=data fz:write(string.format("%d %d %04x %02x\n",nf,vp(),a,data)) end end end)
local function regs(c) local t={} for i=0,15 do t[#t+1]=string.format("%04x",c.state["R"..i].value) end
  t[#t+1]=string.format("%04x",c.state["PC"].value) t[#t+1]=string.format("%04x",c.state["FCW"].value) return table.concat(t," ") end
function record()
  if fr<FS then return end
  if fr==FS then local ks={} for k,v in pairs(cpu.state) do ks[#ks+1]=k end print("T state "..table.concat(ks," ")) end
  nf=nf+1 fram:write(s1:read_range(0x8000,0xafff,8)) freg:write(fr.." "..vp().." "..regs(cpu).." | "..regs(s2).."\n")
end
-- replay of two input lists (QIN: qualifying lap, IN: race); before, between and after them a simple autopilot
local GH=2 local gp={}
local brk for n,f in pairs(p[":BRAKE"].fields) do brk=f end brk=wrapf(brk,"brk")
local function mk(name,file,sch,st0,lead) local z={name=name,plan={},sched={},bad=0,shown=0,st0=st0,lead=lead}
  for l in io.lines(file) do local k,w,a,b,g=l:match("^(%d+) (%-?%d+) (%d+) (%d+) (%d+)") if k then z.plan[tonumber(k)]={tonumber(w),tonumber(a),tonumber(b),tonumber(g)} z.n=tonumber(k) end end
  for a,b in sch:gmatch("(%-?%d+):(%d+)") do z.sched[#z.sched+1]={tonumber(a),tonumber(b)} end gp[#gp+1]=z end
if os.getenv("QIN") then mk("Q",os.getenv("QIN"),os.getenv("QLGS") or "-9:1",3,81) end
if os.getenv("IN") then mk("R",os.getenv("IN"),os.getenv("LGS") or "-9:1",7,241) end
local lastw=false
local function play(z)
  if not z.start then if r16(0x8012)==3 and r16(0x8014)==z.st0 then z.start=fr+z.lead end return false end
  local j=fr-z.start if j<-3 or j>z.n then return false end
  local q=z.plan[j]
  if q then local d=(r16(0x819c)-r16(0x800c))&255 if d>127 then d=d-256 end
    local pl=(((r16(0x8008)&255)+32)&255)//16-4 if pl<0 then pl=0 elseif pl>7 then pl=7 end
    local g=r16(0x801a)&1
    if d~=q[1] or pl~=q[2] or g~=q[4] then z.bad=z.bad+1 if z.shown<40 then z.shown=z.shown+1 print(string.format("T tick %d %s wanted wheel %d gas %d gear %d, got %d %d %d",j,z.name,q[1],q[2],q[4],d,pl,g)) end if os.getenv("STOP") then manager.machine:exit() end end end
  local lag=1 for i=1,#z.sched do if j>=z.sched[i][1] then lag=z.sched[i][2] end end
  local s=z.plan[j+1] if s then dial=(dial-s[1])%256 st:set_value(dial) gas:set_value(s[2]==0 and 0 or 0x20+16*s[2]) brk:set_value(s[3]*32) else gas:set_value(0x90) if j<0 and z.name=="R" then autodial() end end
  local a=z.plan[j+lag] if a then lastw=a[4]==1 gear:set_value(a[4]) end
  if j==z.n then print("T "..z.name.." list done, wrong inputs "..z.bad) end
  return true end
local WAIT=tonumber(os.getenv("WAIT") or "0") local g0=0
local function auto()
  if r16(0x8012)==3 and r16(0x8014)==4 then g0=g0+1 end
  gas:set_value((fr>1000 and not (r16(0x8014)==4 and g0<WAIT)) and 0x90 or 0)
  local v=r16(0x818c)
  local hi=(r16(0x801a)&1)==1 local wanthi=v>118
  if os.getenv("CFG") then if fr>1041 then local w=wanthi if fr%8~=0 then w=lastw end lastw=w gear:set_value(((w and true or false)==(GH==2)) and 1 or 0) end
  elseif fr>1041 and fr%8==0 and hi~=wanthi then gear:set_value(1) else gear:set_value(0) end
  autodial() end
function autodial()
  local x=s16(0x8188) local ang=s16(0x825c) local y=r16(0x8184)
  local function cv(o) local c=s1:read_u8(0x36e0+(((y>>8)+o)&255)) if c>127 then c=c-256 end return c end
  local cb=cv(tonumber(os.getenv("LA") or "4")) local cc=cv(tonumber(os.getenv("LB") or "4"))
  local XT=-X*cc/16 if XT>X then XT=X elseif XT<-X then XT=-X end
  local want=cb+(x-XT)/K if want>127 then want=127 elseif want<-127 then want=-127 end
  local d=(want-ang)/3 if d>9 then d=9 elseif d<-9 then d=-9 end
  d=math.floor(d+0.5) dial=(dial-d)%256 st:set_value(dial) end
emu.register_frame_done(function()
  fr=fr+1 record()
  if fr<640 then coin:set_value((fr>600 and fr<612) and 1 or 0) end
  if fr==1000 then on=true end
  local nc=os.getenv("NOCARS") -- 1: never cars; 2: no cars in qualifying only
  if nc and fr>1000 and (nc=="1" or r16(0x8014)<7) then for i=0,6 do s1:write_u16(0x8b00+32*i,0) end end
  local busy=false for i=1,#gp do if play(gp[i]) then busy=true end end if not busy then auto() end CL:write(string.format("%d %d %d %d %d %d\n",fr,cv.dial,cv.gas,cv.brk,cv.gear,cv.coin))
  if os.getenv("CARS") and r16(0x8014)==8 and r16(0x8012)==3 then rt=(rt or 0)+1 if rt==1 or rt==400 or rt==1200 or rt==2000 then local o="" for i=0,6 do local a=0x8b00+32*i o=o..string.format(" [%04x %d %d %d]",r16(a),r16(a+2),s16(a+6),r16(a+20)) end print(string.format("T race tick %d random %04x tickcount %04x y %d cars %d:%s",rt,r16(0x8898),r16(0x8820),r16(0x8184),r16(0x828a),o)) end end
  local k=string.format("st %d/%d lap %d",r16(0x8012),r16(0x8014),r16(0x81fc))
  if fr>1041 and (k~=last or (os.getenv("V") and fr%30==0)) then last=k
   print(string.format("T f%d %s y=%04x x=%d v=%d score=%08x true=%d.%02d bad=%d clock=%d left=%d lap=%08x tot=%08x cars=%d",fr,k,r16(0x8184),s16(0x8188),r16(0x818c),s1:read_u32(0x81b8),shadow//100,shadow%100,badn,r16(0x81f0),r16(0xa802),s1:read_u32(0xa828),s1:read_u32(0xa84a),r16(0x828a))) end
end)
