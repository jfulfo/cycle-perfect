-- Autopilot test drive for Pole Position in MAME. Keeps a second, correctly added score beside the game's own.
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
emu.register_frame_done(function()
  fr=fr+1 record()
  if fr<640 then coin:set_value((fr>600 and fr<612) and 1 or 0) end
  if fr==1000 then on=true end
  if os.getenv("NOCARS") and fr>1000 then for i=0,6 do s1:write_u16(0x8b00+32*i,0) end end
  gas:set_value(fr>1000 and 0x90 or 0)
  local v=r16(0x818c)
  local hi=(r16(0x801a)&1)==1 local wanthi=v>118
  if fr>1041 and fr%8==0 and hi~=wanthi then gear:set_value(1) else gear:set_value(0) end
  local x=s16(0x8188) local ang=s16(0x825c) local y=r16(0x8184)
  local cur=s16(0x8198)
  local ya=((y>>8)+(tonumber(os.getenv("LA") or "4")))&255
  local cb=s1:read_u8(0x36e0+ya) if cb>127 then cb=cb-256 end
  local yb=((y>>8)+(tonumber(os.getenv("LB") or "4")))&255 local cc=s1:read_u8(0x36e0+yb) if cc>127 then cc=cc-256 end local XT=-X*cc/16 if XT>X then XT=X elseif XT<-X then XT=-X end
  local want=cb+(x-XT)/K
  if want>127 then want=127 elseif want<-127 then want=-127 end
  local d=(want-ang)/3 if d>9 then d=9 elseif d<-9 then d=-9 end
  d=math.floor(d+0.5) dial=(dial-d)%256 st:set_value(dial)
  local stt,sub,lap=r16(0x8012),r16(0x8014),r16(0x81fc)
  local k=string.format("st %d/%d lap %d",stt,sub,lap)
  if fr>1041 and (k~=last or (os.getenv("V") and fr%30==0)) then last=k
   print(string.format("T f%d %s y=%04x x=%d v=%d score=%08x true=%d.%02d bad=%d clock=%d left=%d lap=%08x tot=%08x cars=%d",fr,k,y,x,v,s1:read_u32(0x81b8),shadow//100,shadow%100,badn,r16(0x81f0),r16(0xa802),s1:read_u32(0xa828),s1:read_u32(0xa84a),r16(0x828a))) end
end)
