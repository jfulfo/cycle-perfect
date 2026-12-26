local D="@DIR@/"; client.unpause(); client.speedmode(6400)
local names={"Up","Down","Left","Right","Start","Select","B","A"}; local bit={8,4,2,1,0x10,0x20,0x40,0x80}
local f=io.open(D.."@INP@","rb"); local d=f:read("*a"); f:close(); local out=io.open(D.."@OUT@.ram","wb"); local OFF=@OFF@; local N=math.floor(#d/2); local every=@SHOT@; local from=@FROM@
while emu.framecount()<N+@TAIL@ do local j=emu.framecount()+1+OFF; local a=0; if j>=1 and j<=N then a=d:byte(2*j-1) end
 local t={}; for q=1,8 do t["P1 "..names[q]]=(math.floor(a/bit[q])%2==1) end joypad.set(t); emu.frameadvance()
 local r=memory.read_bytes_as_array(0,2048,"RAM"); local s={}; for i=1,2048,64 do s[#s+1]=string.char(table.unpack(r,i,i+63)) end out:write(table.concat(s))
 if every>0 and emu.framecount()>=from and emu.framecount()%every==0 then client.screenshot(D.."shots/@OUT@_"..emu.framecount()..".png") end end
out:close(); client.exit()
