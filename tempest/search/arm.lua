-- controls only: start during the demo, then log every state/display dispatch around the level choice
local m=manager.machine; if TT then m:exit() return end; TT=1
local cpu=m.devices[":maincpu"]; local mem=cpu.spaces["program"]; local P=m.ioport.ports; local f=0; local function r(a) return mem:read_u8(a) end
local coin,S1,F,K=P[":IN0"]:field(4),P[":IN2"]:field(0x20),P[":BUTTONSP1"]:field(2),P[":KNOBP1"]:field(15)
local START,OFF,NOF=tonumber(os.getenv("START") or "2660"),tonumber(os.getenv("OFF") or "1"),os.getenv("NOF")
local irq=0; local on=false; local function say(...) print(string.format(...)) end
local function pc(a,n,fn) return mem:install_read_tap(a,a,n,function(o) if on and cpu.state["CURPC"].value==o then fn() end end) end
T={pc(0xd704,"irq",function() irq=irq+1 end),pc(0xc7bd,"ex",function() say("f %d irq %d STATE $00=%02X",f,irq,r(0)) end),pc(0xb1b6,"di",function() say("f %d irq %d  DISP $00=%02X $01=%02X display %02X lane %d wave %d",f,irq,r(0),r(1),r(0x2000),r(0x200),r(0x46)) end),pc(0xb20d,"ds",function() say("f %d irq %d   DSTATE",f,irq) end),mem:install_write_tap(0x455,0x455,"q",function(o,d) if on then say("f %d irq %d flag=%02X",f,irq,d) end end)}
SUB=emu.add_machine_frame_notifier(function() f=f+1; on=f>START-6 and f<START+22
 coin:set_value(f>START-60 and f<START-50 and 1 or 0); S1:set_value(f>=START and f<START+4 and 1 or 0)
 if not NOF then F:set_value(f>=START+OFF and f<START+OFF+3 and 1 or 0) end
 if f>=START then K:set_value(((f-START)*7)&15) end
 if f>START+30 then say("flag %02X wave %d",r(0x455),r(0x46)); m:exit() end end)
