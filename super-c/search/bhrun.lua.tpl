local D="@DIR@/"; client.unpause(); client.speedmode(6400)
local names={"Up","Down","Left","Right","Start","Select","B","A"}; local bit={8,4,2,1,0x10,0x20,0x40,0x80}
local f=io.open(D.."@INP@","rb"); local d=f:read("*a"); f:close(); local out=io.open(D.."@OUT@","wb"); local OFF=@OFF@; local A,B=@A@,@B@
local nm,wd=0,0; event.on_bus_exec(function() nm=emu.totalexecutedcycles() end,0xFB67,"n","System Bus")
local N=math.floor(#d/2); local function pk(n) return string.char(n%256,math.floor(n/256)%256,math.floor(n/65536)%256,math.floor(n/16777216)%256) end
while emu.framecount()<math.min(N,B) do local i=emu.framecount()+1; local j=i+OFF; local a,b=0,0; if j>=1 and j<=N then a=d:byte(2*j-1); b=d:byte(2*j) end local t={}
 for k=1,8 do t["P1 "..names[k]]=(math.floor(a/bit[k])%2==1); t["P2 "..names[k]]=(math.floor(b/bit[k])%2==1) end joypad.set(t); emu.frameadvance()
 if i>=A then out:write(pk(i)..pk(nm)); local r=mainmemory.read_bytes_as_array(0,2048); local s={}; for q=1,2048 do s[q]=string.char(r[q]) end out:write(table.concat(s)) end end
@EXTRA@
out:close(); client.exit()
