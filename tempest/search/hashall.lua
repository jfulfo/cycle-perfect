-- plays MOVIE by controls only (FP/SP: 16 spike bytes once = BY HAND) and writes a checksum of all RAM and vector RAM for every frame to OUT
local m=manager.machine; if TT then print("RESET SEEN") m:exit() return end; TT=1
local mem=m.devices[":maincpu"].spaces["program"]; local P=m.ioport.ports; local coin,S1,F,Z,S2,K=P[":IN0"]:field(4),P[":IN2"]:field(0x20),P[":BUTTONSP1"]:field(2),P[":BUTTONSP1"]:field(1),P[":IN2"]:field(0x40),P[":KNOBP1"]:field(15)
local L={}; for l in io.lines(os.getenv("MOVIE")) do L[#L+1]=l end; local f=0; local FP=tonumber(os.getenv("FP") or "0"); local SP=os.getenv("SP") or ""
local STOP=tonumber(os.getenv("STOP") or tostring(#L)); local RAWAT=tonumber(os.getenv("RAWAT") or "0")
local out=io.open(os.getenv("OUT"),"w")
local up=string.unpack; local fm="<"..string.rep("I8",32)
local function hash(s) local h=0; for p=1,#s,256 do local t={up(fm,s,p)}; for i=1,32 do h=h*0x100000001b3+t[i] end end; return h end
SUB=emu.add_machine_frame_notifier(function() f=f+1; local l=L[f]
 local a=mem:read_range(0,0x7ff,8); local b=mem:read_range(0x2000,0x2fff,8); out:write(string.format("%d %016x %016x\n",f,hash(a),hash(b)))
 if f==RAWAT then local o=io.open(os.getenv("RAW"),"wb"); o:write(a); o:write(b); o:close() end
 if f==FP then local i=0; for x in SP:gmatch("%x+") do mem:write_u8(0x3ac+i,tonumber(x,16)); i=i+1 end; print("spikes written at frame "..f) end
 if l then local b=l:byte(1)-48; coin:set_value(b&1); S1:set_value((b>>1)&1); F:set_value((b>>2)&1); Z:set_value((b>>3)&1); S2:set_value((b>>4)&1); K:set_value(tonumber(l:sub(2,2),16)) end
 if f>=STOP then out:close(); print(string.format("end f=%d score %02X%02X%02X",f,mem:read_u8(0x42),mem:read_u8(0x41),mem:read_u8(0x40))); m:exit() end end)
