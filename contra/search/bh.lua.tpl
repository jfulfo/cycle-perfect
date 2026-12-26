local D="@DIR@/"; client.unpause(); client.speedmode(6400)
local names={"Up","Down","Left","Right","Start","Select","B","A"}; local bit={8,4,2,1,0x10,0x20,0x40,0x80}
local f=io.open(D.."@INP@","rb"); local d=f:read("*a"); f:close(); local out=io.open(D.."@OUT@","wb"); local OFF=@OFF@
local ed=0; event.on_bus_exec(function() ed=emu.totalexecutedcycles() end,0xC0AD,"e","System Bus")
local N=math.floor(#d/5); local function pk(n) return string.char(n%256,math.floor(n/256)%256,math.floor(n/65536)%256,math.floor(n/16777216)%256) end
while emu.framecount()<N+@TAIL@ do local i=emu.framecount()+1; local j=i+OFF; local a,b,k,l,w=0,0,0,0,0; if j>=1 and j<=N then a,b,k,l,w=d:byte(5*j-4,5*j) end
 if k%2==1 then mainmemory.writebyte(0x30,l) end if math.floor(k/2)%2==1 then mainmemory.writebyte(0x32,9) mainmemory.writebyte(0x33,9) end if math.floor(k/4)%2==1 then mainmemory.writebyte(0xAA,w) mainmemory.writebyte(0xAB,w) end
 local t={}; for q=1,8 do t["P1 "..names[q]]=(math.floor(a/bit[q])%2==1); t["P2 "..names[q]]=(math.floor(b/bit[q])%2==1) end joypad.set(t); emu.frameadvance()
 out:write(pk(i)..pk(ed)); local r=mainmemory.read_bytes_as_array(0,2048); local s={}; for q=1,2048 do s[q]=string.char(r[q]) end out:write(table.concat(s)) end
out:close(); client.screenshot(D.."@OUT@.png"); client.exit()
