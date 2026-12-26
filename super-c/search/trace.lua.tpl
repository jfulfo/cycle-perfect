local D="@DIR@/"; client.unpause(); client.speedmode(6400)
local names={"Up","Down","Left","Right","Start","Select","B","A"}; local bit={8,4,2,1,0x10,0x20,0x40,0x80}
local f=io.open(D.."h1_far.inp","rb"); local d=f:read("*a"); f:close(); local out=io.open(D.."cy2.txt","w")
local on=false; event.on_bus_exec_any(function(a) if on then out:write(string.format("%d %04X\n",emu.totalexecutedcycles(),a)) end end,"x","System Bus")
while emu.framecount()<406 do local j=emu.framecount()+1; on=(j>=402); local a,b=d:byte(2*j-1),d:byte(2*j); local p={}
 for k=1,8 do p["P1 "..names[k]]=(math.floor(a/bit[k])%2==1); p["P2 "..names[k]]=(math.floor(b/bit[k])%2==1) end joypad.set(p); emu.frameadvance() end
out:close(); client.exit()
