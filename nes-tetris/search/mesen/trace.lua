-- Independent check in Mesen 2: plays the input bytes, logs every interrupt exactly like tools/nmitrace.cpp.
local dir = "SCRIPTDIR/" -- replaced by mrun.py
local cfg = dofile(dir .. "cfg.lua")
local f = assert(io.open(dir .. cfg.input, "rb")); local inp = f:read("a"); f:close()
local out = assert(io.open(dir .. cfg.out, "wb"))
local k, nmi, last = 0, 0, 0
local ram = emu.memType.nesInternalRam
local function btn(b) return { a=b&0x80~=0, b=b&0x40~=0, select=b&0x20~=0, start=b&0x10~=0, up=b&8~=0, down=b&4~=0, left=b&2~=0, right=b&1~=0 } end
emu.addEventCallback(function()
  k = k + 1
  if k >= #inp or k >= cfg.frames then out:close(); emu.stop(0); return end
  emu.setInput(btn(inp:byte(k + 1)), 0)
end, emu.eventType.inputPolled)
emu.addEventCallback(function()
  nmi = nmi + 1
  local s = emu.getState()
  local sp = s["cpu.sp"]
  local pc = emu.read(0x100 + ((sp + 2) & 255), ram) | emu.read(0x100 + ((sp + 3) & 255), ram) << 8
  local h = 0
  for j = 0, 2047, 4 do h = (h * 31 + emu.read32(j, ram)) & 0xFFFFFFFF end
  out:write(string.format("%d %d %04X %02X %08X\n", nmi, s["cpu.cycleCount"], pc, sp, h))
end, emu.eventType.nmi)
