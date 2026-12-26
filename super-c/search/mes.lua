-- Super C from power-on in Mesen 2, two controllers, one pair of pads per frame. env MPAD MO MN MSTART MSHOT MRESET MSUBC(0-3 master clocks added to the picture chip)
local pf=assert(io.open(os.getenv("MPAD"),"rb")); local inp=pf:read("a"); pf:close(); local O=os.getenv("MO"); local N=tonumber(os.getenv("MN")); local S0=tonumber(os.getenv("MSHOT") or "999999"); local RV=tonumber(os.getenv("MRESET"))
local rf=assert(io.open(O..".ram","wb")); local out=assert(io.open(O..".txt","w")); local ram=emu.memType.nesInternalRam; local function rd(a) return emu.read(a,ram) end
local a,b=os.getenv("MSTART"):match("(%d+)/(%d+)"); local once=false
emu.addMemoryCallback(function() if once then return end once=true for i=0,2047 do emu.write(i,((i&4)~=0) and 0xFF or 0,ram) end
  local s=emu.getState(); emu.setState({["ppu.cycle"]=tonumber(a),["cpu.cycleCount"]=tonumber(b),["apu.dmc.bitsRemaining"]=tonumber(os.getenv("MBITS") or "8"),["apu.dmc.timer.timer"]=tonumber(os.getenv("MDMC") or "1016"),["ppu.masterClock"]=s["ppu.masterClock"]+tonumber(os.getenv("MSUBC") or "0")})
  local z=emu.getState(); out:write(string.format("start dot %d count %d ppu clock %d\n",z["ppu.cycle"],z["cpu.cycleCount"],z["ppu.masterClock"])) end, emu.callbackType.exec, RV, RV)
local function btn(b) return { a=b&1~=0, b=b&2~=0, select=b&4~=0, start=b&8~=0, up=b&16~=0, down=b&32~=0, left=b&64~=0, right=b&128~=0 } end
local fr=0; local buf={}; local pack=string.pack; local r32=emu.read32; local last=""
local rc=0; emu.addMemoryCallback(function() rc=rc+1 end, emu.callbackType.exec,0,0x7FFF)
emu.addEventCallback(function() if fr>=N then return end
  for i=0,511 do buf[i+1]=pack("<I4",r32(i*4,ram)) end rf:write(table.concat(buf))
  local k=string.format("18=%02X 38=%02X 3E=%02X 50=%02X",rd(0x18),rd(0x38),rd(0x3E),rd(0x50)); if k~=last then out:write(string.format("frame %d %s code outside ROM %d\n",fr+1,k,rc)); out:flush(); last=k end
  if fr>=S0 and ((fr+1)%200==0 or (fr+1>=4790 and fr+1<=4800)) then local g=io.open(O.."_"..(fr+1)..".png","wb"); g:write(emu.takeScreenshot()); g:close() end
  local i=(fr+1)*2; emu.setInput(btn(i+1<#inp and inp:byte(i+1) or 0),0,0); emu.setInput(btn(i+1<#inp and inp:byte(i+2) or 0),0,1)
  fr=fr+1; if fr>=N then out:write(string.format("end %d pc %04X\n",fr,emu.getState()["cpu.pc"])); out:close(); rf:close(); emu.stop(0) end end, emu.eventType.inputPolled)
