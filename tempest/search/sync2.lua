-- does save/load restore exactly? play fixed pseudo-random inputs, save at S, run 400, load, repeat the same inputs, compare signatures
local m=manager.machine; if TT then m:exit() return end; TT=1
local mem=m.devices[":maincpu"].spaces["program"]; local P=m.ioport.ports; local coin,S1,F,K=P[":IN0"]:field(4),P[":IN2"]:field(0x20),P[":BUTTONSP1"]:field(2),P[":KNOBP1"]:field(15)
local function sig() local s=""; for _,a in ipairs{3,7,0x50,0x51,0x53,0x40,0x41,0x2df,0x2e0,0x2d3,0x1b} do s=s..string.format("%02X ",mem:read_u8(a)) end; for a=0x200,0x2ff do end; return s end
local f=0; local S,A={},{}; local ph=0; local n=0
local function inp(f)  local v=(f*7919+(f//13)*31)%997; F:set_value((v//3)%2); K:set_value((v*5//7)%16) end
SUB=emu.add_machine_frame_notifier(function()
 if ph==0 then f=f+1; if f<900 then coin:set_value(f>200 and f<210 and 1 or 0); S1:set_value(f>250 and f<260 and 1 or 0) end; S[f]=sig(); inp(f); if f==1000 then m:save("sy") end; if f>=1397 then inp(f-400) end; if f==1400 then m:load("sy"); ph=1; n=0 end
 else n=n+1; local s=sig(); if n<=5 then local hit=""; for g=995,1405 do if S[g]==s then hit=hit.." "..g end end; if n<3 then print("after load notifier",n,s,"equals frame",hit) end end
  if n==1 then base=nil end
  local g=(tonumber(os.getenv("BASE") or "1000"))+n; if n>=1 then if S[g]~=s and not bad then bad=true; print("first difference at frame",g,s,S[g]) end; inp(g) end
  if n==380 then print(bad and "DIFFERENT" or "IDENTICAL"); m:exit() end end end)
