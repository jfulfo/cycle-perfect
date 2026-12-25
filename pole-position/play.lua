-- play.lua : plays controls.txt into MAME's own controls (wheel, gas, brake, lever, coin) and changes nothing else in the game.
-- It also watches: every tick is compared with model.txt, and every award is added up as a plain whole number beside MAME's own total.
local m=manager.machine local s=m.devices[":sub1"].spaces["program"] local p=m.ioport.ports
local function w(a) return s:read_u16(a) end local function sw(a) local v=w(a) return v>32767 and v-65536 or v end
local function bcd(v) local r,k=0,1 for i=1,8 do r=r+(v&15)*k v=v>>4 k=k*10 end return r end
local function one(port,mask) for _,f in pairs(p[port].fields) do if not mask or f.mask==mask then return f end end end
local F={one(":STEER"),one(":ACCEL"),one(":BRAKE"),one(":IN0",2),one(":IN0",16)}
print("switches:") for _,d in ipairs{":DSWA",":DSWB"} do for n,f in pairs(p[d].fields) do local v=f.user_value print("  "..n.." = "..(f.settings[v] or v)) end end
local plan,model={},{}
for l in io.lines("controls.txt") do local f,a,b,c,d,e=l:match("^(%d+),(%-?%d+),(%d+),(%d+),(%d+),(%d+)") if f then plan[tonumber(f)]={tonumber(a),tonumber(b),tonumber(c),tonumber(d),tonumber(e)} end end
for l in io.lines("model.txt") do local f,y,x,a,v=l:match("^(%d+) (%x+) (%-?%d+) (%-?%d+) (%d+)") if f then model[tonumber(f)]={tonumber(y,16),tonumber(x),tonumber(a),tonumber(v)} end end
local sum,prev,hi=0,0,0 local n={dist=0,car=0,sec=0,pole=0,cars=0,secs=0}
-- The score is 81B8, eight decimal digits, 1/100 points. An award is 50 per car, 200 per second left, 200 per step of the pole bonus,
-- or the distance of this tick, which the game works out as (forward speed / 2) / 0x4300.
tap=s:install_write_tap(0x81b8,0x81bb,"score",function(o,d,mask) if o<0x81ba then hi=d return end
  local v=bcd((hi<<16)|d) if v==0 then sum=0 for k in pairs(n) do n[k]=0 end prev=0 return end
  if w(0x8012)==3 then local a=v-prev local q
    if a>=19000 then q=20000 if w(0x8014)==12 then n.sec=n.sec+q n.secs=n.secs+1 else n.pole=n.pole+q end
    elseif a>=4900 then q=5000 n.car=n.car+q n.cars=n.cars+1
    else q=(s:read_u32(0x8170)>>1)//0x4300 if w(0x81b4)==0 then q=0 end n.dist=n.dist+q end
    sum=sum+q end prev=v end)
local fr,ok,bad,over=0,0,0,0 local function pt(x) return string.format("%d.%02d",x//100,x%100) end
emu.register_frame_done(function() fr=fr+1
  local q=model[fr] if q then if w(0x8184)==q[1] and sw(0x8188)==q[2] and sw(0x825c)==q[3] and w(0x8258)==q[4] then ok=ok+1 else bad=bad+1 if bad==1 then print("first different tick: frame "..fr) end end end
  local c=plan[fr] if c then for i=1,5 do F[i]:set_value(c[i]) end end
  if fr>12919 and w(0x8012)==4 and over>=0 then over=over+1 if over==60 then over=-1
    print("ticks compared with the model: "..(ok+bad)..", different: "..bad)
    print("CORRECT SUM       "..pt(sum).."  = distance "..pt(n.dist).." + pole "..pt(n.pole).." + "..n.cars.." cars "..pt(n.car).." + "..n.secs.." seconds "..pt(n.sec))
    print("MAME'S OWN TOTAL  "..pt(bcd(s:read_u32(0x81b8))).."  (screen cuts to tens; too high because MAME 0.289 adds decimal numbers wrongly)")
    m.screens[":screen"]:snapshot("end.png") end end end)
