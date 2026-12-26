-- Mesen: plays a movie from power-on without any help and writes one line per piece: number of the piece, level, lines, and a hash of the board. Notes a crash.
local dir = "SCRIPTDIR/" -- replaced by mrun.py
local cfg = dofile(dir .. "cfg.lua")
local f = assert(io.open(dir .. cfg.input, "rb")); local inp = f:read("a"); f:close()
local out = assert(io.open(dir .. cfg.out, "wb"))
local ram, k, crash, last, n, over = emu.memType.nesInternalRam, 0, nil, -1, 0, 0
local function btn(b) return { a=b&0x80~=0, b=b&0x40~=0, select=b&0x20~=0, start=b&0x10~=0, up=b&8~=0, down=b&4~=0, left=b&2~=0, right=b&1~=0 } end
local function rd(a) return emu.read(a, ram) end
emu.addEventCallback(function()
  k = k + 1
  if rd(0xC0) == 4 then if rd(0x68) == 10 then over = over + 1 end
    local c = rd(0x1A); if c ~= last then last = c; n = n + 1; local h = 0; for a = 0x400, 0x4C7 do h = (h * 31 + rd(a)) & 0xFFFFFFFF end
      out:write(string.format("%d %d %02X%02X %d %d %08X\n", n, rd(0x64), rd(0x71), rd(0x70), rd(0x62), rd(0xBF), h)) end end
  if k >= #inp then out:write(string.format("end: pictures %d crash %s game over seen %d mode %d state %d level %d\n", k, tostring(crash), over, rd(0xC0), rd(0x68), rd(0x64))); out:close(); emu.stop(0); return end
  emu.setInput(btn(inp:byte(k + 1)), 0)
end, emu.eventType.inputPolled)
emu.addMemoryCallback(function(a) if not crash then crash = string.format("code fetched at %04X in picture %d", a, k) end end, emu.callbackType.exec, 0, 0x1FFF)
