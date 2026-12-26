-- Plays a recording of Castlevania III in Mesen 2.1.1: it presses the buttons of both controllers, reads the console's memory and never writes to it.
-- At power-on it sets where the picture chip, the processor's clock and the sample player begin, because these differ from one power-on to the next.
-- $0018 what the game is doing (04 a stage, 0C and 0D the ending), $0019 the step of it, $0032 $0033 $0034 the room,
-- $0027 the buttons newly pressed on controller 2, $0028 and $0029 all that are held on controller 1 and 2
-- everything that belongs to one recording stands in these few lines; the frames of the ending are counted from the last button
-- (the last page comes one frame later than in BizHawk)
local starts, thanks, stop = 0, 8830, 9100
-- the text of the ending: a sum of the picture memory at five moments, the same sums as in BizHawk
local want = { [1000] = 3077785072, [2500] = 1965533437, [4500] = 1793783308, [6000] = 3823627495, [8900] = 1519544086 }

local out, dot, cycle = os.getenv("CV_OUT"), os.getenv("CV_PHASE"):match("(%d+)/(%d+)")
local log = io.open(out .. "/result.txt", "w")
local function say(s) log:write(s .. "\n"); log:flush() end
local function rb(a) return emu.read(a, emu.memType.nesInternalRam) end
local function room() return string.format("block %d-%02d, part %X", rb(0x32) + 1, rb(0x33) + 1, rb(0x34)) end
local function sum() local s = 0; for i = 0, 2047 do s = (s * 31 + emu.read(i, emu.memType.nesNametableRam)) % 4294967296 end return s end

-- the recording: one line a frame, "|..|UDLRSsBA|UDLRSsBA|"
local names, pads, last = { "up", "down", "left", "right", "start", "select", "b", "a" }, {}, 0
for l in io.lines(out .. "/buttons.txt") do
  local one, two = l:match("^|[^|]*|([^|]*)|([^|]*)|")
  if one and #one == 8 and #two == 8 then
    local p = { {}, {} }
    for i, n in ipairs(names) do p[1][n] = one:sub(i, i) ~= "."; p[2][n] = two:sub(i, i) ~= "." end
    pads[#pads + 1] = p
    if (one .. two):find("[^.]") then last = #pads end
  end
end
if last == 0 then say("there are no buttons in this recording"); say("FAILED"); emu.stop(1); return end
say("Mesen, start phase " .. dot .. "/" .. cycle .. ", recording of " .. #pads .. " frames, last button in frame " .. last)
local shots = {}; for n in os.getenv("CV_SHOTS"):gmatch("%d+") do shots[tonumber(n)] = true end
local nothing = {}; for _, n in ipairs(names) do nothing[n] = false end
local function press(f) local p = pads[f] or { nothing, nothing }; emu.setInput(p[1], 0, 0); emu.setInput(p[2], 0, 1) end

local on = false
emu.addMemoryCallback(function()
  if on then return end
  on = true
  emu.setState({ ["ppu.cycle"] = tonumber(dot), ["cpu.cycleCount"] = tonumber(cycle), ["apu.dmc.bitsRemaining"] = 8, ["apu.dmc.timer.timer"] = 1011 })
end, emu.callbackType.exec, 0xE00B)

local f, begin, final, seen, now, since, good, total = 0, nil, nil, "", "", 0, 0, 0
for _ in pairs(want) do total = total + 1 end
emu.addEventCallback(function()
  if f > last + stop then return end
  f = f + 1
  local what, step = rb(0x18), rb(0x19)
  if room() ~= now then now, since = room(), f end
  if what == 4 and f < last and now ~= seen and f - since >= 5 then seen = now; say("frame " .. since .. ": " .. seen) end
  if f == last then say(string.format("frame %d: the buttons in the memory are %02X %02X %02X", f, rb(0x27), rb(0x28), rb(0x29))) end
  if f >= last and not begin and what == 0x0C then begin = f - last; say("frame " .. f .. ": the ending begins") end
  if begin and not final and what == 0x0D and step == 0x0B then final = f - last; say("frame " .. f .. ": the last page") end
  if want[f - last] then
    local s = sum(); if s == want[f - last] then good = good + 1 end
    say("frame " .. f .. ": the text of the ending is " .. (s == want[f - last] and "right" or "wrong"))
  end
  if shots[f] then local g = io.open(out .. "/" .. f .. ".png", "wb"); g:write(emu.takeScreenshot()); g:close() end
  if f == last + stop then
    if not begin then say("frame " .. f .. ": no ending") end
    local ok = begin == starts and final == thanks and good == total
    say(ok and "OK" or "FAILED"); log:close(); emu.stop(ok and 0 or 1); return
  end
  press(f + 1)
end, emu.eventType.inputPolled)
