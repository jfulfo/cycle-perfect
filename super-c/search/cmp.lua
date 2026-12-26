-- pictures of the credits at 24 moments, shots/cmp_TAG_*.png, for cmppix.py. Environment: DIR = folder, INP = pads without .inp, TAG, HAND=1: the normal credits, started by hand at frame 4,700
local D=os.getenv("DIR").."/"; local TAG=os.getenv("TAG"); client.unpause(); client.speedmode(6400)
local NAME,HAND=os.getenv("INP"),os.getenv("HAND")=="1"
local names={"Up","Down","Left","Right","Start","Select","B","A"}; local bit={8,4,2,1,0x10,0x20,0x40,0x80}
local f=io.open(D..NAME..".inp","rb"); local d=f:read("*a"); f:close(); local T={}
for _,x in ipairs({2,30,100,200,300,500,700,900,1100,1300,1500,1700,1900,2100,2300,2500,2700,2900,3100,3300,3500,3700,3900,4200}) do T[x]=true end
local st=nil; local log=io.open(D.."shots/cmp_"..TAG..".txt","w")
while emu.framecount()<12000 do local fc=emu.framecount(); local j=fc+1; local a,b=d:byte(2*j-1) or 0,d:byte(2*j) or 0; if HAND and fc>=4700 then a=0;b=0 end; local p={}
 for k=1,8 do p["P1 "..names[k]]=(math.floor(a/bit[k])%2==1); p["P2 "..names[k]]=(math.floor(b/bit[k])%2==1) end joypad.set(p)
 if HAND and fc==4700 then memory.write_u8(0x50,7,"RAM"); memory.write_u8(0x38,4,"RAM"); memory.write_u8(0x3E,5,"RAM"); memory.write_u8(0x3F,1,"RAM") end
 emu.frameadvance(); if not st and memory.read_u8(0x38,"RAM")==8 and memory.read_u8(0x3E,"RAM")>0 then st=emu.framecount(); log:write("credits start "..st.."\n"); log:flush() end
 if st then local q=emu.framecount()-st; if T[q] then client.screenshot(D.."shots/cmp_"..TAG.."_"..string.format("%05d",q)..".png") end; if q>4205 then break end end end
log:close(); client.exit()
