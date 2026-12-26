-- Plays a movie (one byte of buttons per picture: A B Select Start Up Down Left Right from bit 7 down) in NesHawk without help, and writes for every interrupt: pushed address, stack pointer; and a sum of RAM every 1000 pictures.
local f=io.open(os.getenv("NMI"),"rb"); local N=tonumber(os.getenv("NMN")); local inp=f:read(N); f:close(); local sh=tonumber(os.getenv("NMS") or "0")
local out=io.open(os.getenv("NMO"),"w"); local pcs={}; local n=0; local v=memory.read_u8(0x7FFA,"PRG ROM")+256*memory.read_u8(0x7FFB,"PRG ROM")
local names={"A","B","Select","Start","Up","Down","Left","Right"}
event.onmemoryexecute(function() local s=emu.getregisters()["S"]; n=n+1; pcs[n]=string.format("%02X%02X %02X",memory.read_u8(0x100+((s+3)%256),"System Bus"),memory.read_u8(0x100+((s+2)%256),"System Bus"),s); if n0==nil then n0=0 end; n0=n0+1; if n0%40==0 then local r=memory.read_bytes_as_array(0,0x755,"System Bus"); local h=0; for q=1,#r do h=(h*31+r[q])%1000003 end; pcs[n]=pcs[n].." "..h end end,v)
pcall(client.speedmode,6400); pcall(client.unpause); local t0=os.time()
for i=1,N do local b=inp:byte(i+sh) or 0; local j={}; for k=1,8 do j["P1 "..names[k]]=math.floor(b/2^(8-k))%2==1 end; joypad.set(j); emu.frameadvance()
  if n>0 then out:write(table.concat(pcs,"\n",1,n).."\n"); n=0 end
  if i%1000==0 then out:flush() end end
out:write(string.format("end %d pictures in %d s\n",N,os.time()-t0)); out:close(); client.exit()
