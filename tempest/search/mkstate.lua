-- replay MOVIE by inputs, save a state named STATE at its last frame, exit
local m=manager.machine; if TT then m:exit() return end; TT=1
local mem=m.devices[":maincpu"].spaces["program"]; local P=m.ioport.ports; local coin,S1,F,Z,S2,K=P[":IN0"]:field(4),P[":IN2"]:field(0x20),P[":BUTTONSP1"]:field(2),P[":BUTTONSP1"]:field(1),P[":IN2"]:field(0x40),P[":KNOBP1"]:field(15)
local L={}; for l in io.lines(os.getenv("MOVIE")) do L[#L+1]=l end; local f=0; local function r(a) return mem:read_u8(a) end
SUB=emu.add_machine_frame_notifier(function() f=f+1; local l=L[f] or L[#L]; local b=l:byte(1)-48; coin:set_value(b&1); S1:set_value((b>>1)&1); F:set_value((b>>2)&1); Z:set_value((b>>3)&1); S2:set_value((b>>4)&1); K:set_value(tonumber(l:sub(2,2),16))
 if f==#L then m:save(os.getenv("STATE")); print(string.format("saved f=%d score %02X%02X%02X wave %d flag %02X nym %d",f,r(0x42),r(0x41),r(0x40),r(0x46)+1,r(0x455),r(0x3ab))) end
 if f==#L+4 then m:exit() end end)
