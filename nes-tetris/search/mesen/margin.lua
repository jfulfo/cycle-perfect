-- Mesen: play a movie from power-on without help up to the scoring routine of its last piece, then (AIDED from here on)
-- reload that moment again and again with the picture moved by z CPU cycles, and see whether the next piece still appears.
local dir = "SCRIPTDIR/" -- replaced by mrun.py
local cfg = dofile(dir .. "cfg.lua")
local f = assert(io.open(dir .. cfg.input, "rb")); local inp = f:read("a"); f:close()
local out = assert(io.open(dir .. cfg.out, "wb"))
local ram, prg = emu.memType.nesInternalRam, emu.memType.nesPrgRom
local k, state, z, frames, active, bad = 0, nil, nil, 0, false, nil
local cnt0, board0
local function btn(b) return { a=b&0x80~=0, b=b&0x40~=0, select=b&0x20~=0, start=b&0x10~=0, up=b&8~=0, down=b&4~=0, left=b&2~=0, right=b&1~=0 } end
local function key() local t = {} for a = 0x400, 0x4C7 do t[#t+1] = string.char(emu.read(a, ram)) end
  for _, a in ipairs{0x62,0x64,0x70,0x71,0x73,0x74,0x75,0xBF,0x1A,0x19} do t[#t+1] = string.char(emu.read(a, ram)) end return table.concat(t) end
local ref
local function done(res) out:write(string.format("%d %s\n", z, res)); out:flush(); active = false; bad = nil
  if z >= cfg.zmax then out:close(); emu.stop(0) else z = z + 1; want = true end end
want = false
emu.addEventCallback(function()
  k = k + 1
  if not state then emu.setInput(btn(inp:byte(k + 1) or 0), 0); if k > #inp then out:write("scoring routine not reached\n"); out:close(); emu.stop(1) end return end
  emu.setInput(btn(0), 0)
  if active then frames = frames + 1
    if emu.read(0x68, ram) == 1 and emu.read(0x1A, ram) ~= cnt0 then done("ok " .. string.format("%08X", (function() local h = 0 for c in key():gmatch(".") do h = (h * 31 + c:byte()) & 0xFFFFFFFF end return h end)()) .. " frames " .. frames)
    elseif frames > 60 then done("stuck") end end
end, emu.eventType.inputPolled)
-- code running from RAM is a crash
emu.addMemoryCallback(function(a) if active then done(string.format("crash: code fetched at %04X", a)) end end, emu.callbackType.exec, 0x0000, 0x1FFF)
local function start()
  if z ~= 0 then local s = emu.getState(); local c, l = s["ppu.cycle"] - 3 * z, s["ppu.scanline"]; while c < 0 do c = c + 341; l = l - 1 end while c > 340 do c = c - 341; l = l + 1 end
    emu.setState({ ["ppu.cycle"] = c, ["ppu.scanline"] = l }) end
  frames = 0; active = true; want = false end
emu.addMemoryCallback(function()
  if state or k < cfg.after then return end
  state = emu.createSavestate(); cnt0 = emu.read(0x1A, ram); z = cfg.zmin
  local s = emu.getState(); out:write(string.format("scoring starts: cycle %d scanline %d dot %d\n", s["cpu.cycleCount"], s["ppu.scanline"], s["ppu.cycle"])); start()
end, emu.callbackType.exec, 0x9B58)
emu.addMemoryCallback(function() if want then emu.loadSavestate(state); start() end end, emu.callbackType.exec, 0x8000, 0xFFFF)
