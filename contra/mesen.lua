-- Plays a recording of Contra in Mesen 2.1.1: it presses the buttons of both controllers, reads the console's memory and never writes to it.
-- At power-on it sets where the picture chip, the processor's clock and the sample player begin, because these differ from one power-on to the next.
-- $0018 what the game is doing (05 play, 06 the ending), $0019 the step of it, $0064 the screen of the level, $03C8 to $03CD the six bullet positions
-- the last button, then, counted from it, the frames in which the ending begins, its last page begins and this script stops,
-- and the pictures of the ending: a sum of the picture memory at five moments, the same sums as in BizHawk
local last, starts, final, stop = 3486, 1, 5195, 5600
local want = { [350] = 2266154578, [1000] = 2666024684, [2500] = 651813723, [4000] = 1922501656, [5500] = 1080364106 }

local out, dot, cycle = os.getenv("CO_OUT"), os.getenv("CO_PHASE"):match("(%d+)/(%d+)")
local log = io.open(out .. "/result.txt", "w")
local function say(s) log:write(s .. "\n"); log:flush() end
local function rb(a) return emu.read(a, emu.memType.nesInternalRam) end
local function six() local t = {}; for a = 0x3C8, 0x3CD do t[#t + 1] = string.format("%02X", rb(a)) end return table.concat(t, " ") end
local function sum() local s = 0; for i = 0, 2047 do s = (s * 31 + emu.read(i, emu.memType.nesNametableRam)) % 4294967296 end return s end

-- the recording: one line a frame, "|..|UDLRSsBA|UDLRSsBA|"
local names, pads = { "up", "down", "left", "right", "start", "select", "b", "a" }, {}
for l in io.lines(out .. "/buttons.txt") do
  local one, two = l:match("^|[^|]*|([^|]*)|([^|]*)|")
  if one and #one == 8 and #two == 8 then
    local p = { {}, {} }
    for i, n in ipairs(names) do p[1][n] = one:sub(i, i) ~= "."; p[2][n] = two:sub(i, i) ~= "." end
    pads[#pads + 1] = p
  end
end
say("Mesen, start phase " .. dot .. "/" .. cycle .. ", recording of " .. #pads .. " frames")
local shots = {}; for n in os.getenv("CO_SHOTS"):gmatch("%d+") do shots[tonumber(n)] = true end
local nothing = {}; for _, n in ipairs(names) do nothing[n] = false end
local function press(f) local p = pads[f] or { nothing, nothing }; emu.setInput(p[1], 0, 0); emu.setInput(p[2], 0, 1) end

local on = false
emu.addMemoryCallback(function()
  if on then return end
  on = true
  emu.setState({ ["ppu.cycle"] = tonumber(dot), ["cpu.cycleCount"] = tonumber(cycle), ["apu.dmc.bitsRemaining"] = 8, ["apu.dmc.timer.timer"] = 1011 })
end, emu.callbackType.exec, 0xC001)

local f, begin, page, good, total = 0, nil, nil, 0, 0
for _ in pairs(want) do total = total + 1 end
emu.addEventCallback(function()
  if f > last + stop then return end
  f = f + 1
  local what, step = rb(0x18), rb(0x19)
  if f == last or f == last + 1 then say("frame " .. f .. ": screen " .. rb(0x64) .. " of the level, the six bullet positions are " .. six()) end
  if f >= last and not begin and what == 6 then begin = f - last; say("frame " .. f .. ": the ending begins") end
  if begin and not page and what == 6 and step == 5 then page = f - last; say("frame " .. f .. ": the last page") end
  if want[f - last] then
    local s = sum(); if s == want[f - last] then good = good + 1 end
    say("frame " .. f .. ": the picture of the ending is " .. (s == want[f - last] and "right" or "wrong"))
  end
  if shots[f] then local g = io.open(out .. "/" .. f .. ".png", "wb"); g:write(emu.takeScreenshot()); g:close() end
  if f == last + stop then
    if not begin then say("frame " .. f .. ": no ending") end
    local ok = begin == starts and page == final and good == total
    say(ok and "OK" or "FAILED"); log:close(); emu.stop(ok and 0 or 1); return
  end
  press(f + 1)
end, emu.eventType.inputPolled)
