-- plays a movie by inputs; the only memory change: 16 spike bytes SP written once at frame FP (BY HAND test). Snapshot at the end.
local m=manager.machine; if TT then print("RESET SEEN") m:exit() return end; TT=1
local mem=m.devices[":maincpu"].spaces["program"]; local P=m.ioport.ports; local coin,S1,F,Z,S2,K=P[":IN0"]:field(4),P[":IN2"]:field(0x20),P[":BUTTONSP1"]:field(2),P[":BUTTONSP1"]:field(1),P[":IN2"]:field(0x40),P[":KNOBP1"]:field(15)
local L={}; for l in io.lines(os.getenv("MOVIE")) do L[#L+1]=l end; local f=0; local FP=tonumber(os.getenv("FP") or "0"); local SP=os.getenv("SP") or ""
SUB=emu.add_machine_frame_notifier(function() f=f+1; local l=L[f]
 if f==FP then local i=0; for x in SP:gmatch("%x+") do mem:write_u8(0x3ac+i,tonumber(x,16)); i=i+1 end; print("spikes written at frame "..f) end
 if l then local b=l:byte(1)-48; coin:set_value(b&1); S1:set_value((b>>1)&1); F:set_value((b>>2)&1); Z:set_value((b>>3)&1); S2:set_value((b>>4)&1); K:set_value(tonumber(l:sub(2,2),16)) end
 if os.getenv("AT") and (" "..os.getenv("AT").." "):find(" "..f.." ") then print(string.format("at %d score %02X%02X%02X lives %d",f,mem:read_u8(0x42),mem:read_u8(0x41),mem:read_u8(0x40),mem:read_u8(0x48))) end
 if os.getenv("HF") then if not HT then HT={}; for l in io.lines(os.getenv("HF")) do local a,b=l:match("^(%d+) (.*)$"); HT[tonumber(a)]=b end end
  if HT[f] and (NB or 0)<4 then local function r(a) return mem:read_u8(a) end; local h=0; for a=0,0xff do h=(h*31+r(a))&0xffffffff end; for a=0x200,0x3ff do h=(h*31+r(a))&0xffffffff end
   local s=string.format("%08X %02X%02X%02X %02X %02X",h,r(0x42),r(0x41),r(0x40),r(0x53),r(0x50)); if s~=HT[f] then NB=(NB or 0)+1; print("DIFF f"..f.." replay "..s.." | original "..HT[f].." | input "..L[f-1].." "..L[f]) end end end
 if os.getenv("WAVELOG") and f>40000 then local a=string.format("wave byte %02X speed %02X%02X lives %02X open %02X state %02X",mem:read_u8(0x46),mem:read_u8(0x168),mem:read_u8(0x163),mem:read_u8(0x48),mem:read_u8(0x111),mem:read_u8(0)); if a:sub(1,28)~=WL0 then WL0=a:sub(1,28); local q=""; for i=0,15 do q=q..string.format(" %02X",mem:read_u8(0x3ac+i)) end; print("f"..f.." "..a.." digits "..string.format("%02X",mem:read_u8(0x40)).." |"..q) end end
 if f==#L then local q=""; for i=0,15 do q=q..string.format(" %02X",mem:read_u8(0x3ac+i)) end; print(string.format("frames compared: differences %d; score %02X%02X%02X lives %02X nymphs %d; spikes at end%s",NB or 0,mem:read_u8(0x42),mem:read_u8(0x41),mem:read_u8(0x40),mem:read_u8(0x48),mem:read_u8(0x3ab),q)) end
 if f==#L then m.video:snapshot(); print(string.format("end f=%d PC=%04X",f,m.devices[":maincpu"].state["PC"].value)); m:exit() end end)
