-- Watches a recording of Contra play in BizHawk. It reads the console's memory and never presses or writes anything.
-- $0018 what the game is doing (05 play, 06 the ending), $0019 the step of it, $0064 the screen of the level, $03C8 to $03CD the six bullet positions
-- the last button, then, counted from it, the frames in which the ending begins, its last page begins and this script stops,
-- the pictures of the ending (a check sum of the picture memory at five moments), and the frames in which the bullet positions 2 to 6 get their last values
local last, starts, final, stop = 3486, 1, 5195, 5600
local want = { [350] = "6B960E2C317603B7", [1000] = "3E7D6E7F94B87F95", [2500] = "8BBE89A308B5FB49", [4000] = "9F3BC39766969FE7", [5500] = "71F17592487345E4" }
local set = { [2383] = true, [2469] = true, [2627] = true, [2799] = true, [2939] = true }

local out, mode, from = os.getenv("CO_OUT"), os.getenv("CO_MODE"), tonumber(os.getenv("CO_FROM"))
local shots = {}; for n in os.getenv("CO_SHOTS"):gmatch("%d+") do shots[tonumber(n)] = true end
local rb = mainmemory.readbyte
local log = io.open(out .. "/result.txt", "w")
local function say(s) log:write(s .. "\n"); log:flush() end
local function six() local t = {}; for a = 0x3C8, 0x3CD do t[#t + 1] = string.format("%02X", rb(a)) end return table.concat(t, " ") end
say("BizHawk " .. client.getversion() .. ", game file " .. gameinfo.getromhash():lower() .. ", recording of " .. movie.length() .. " frames")

local begin, page, deep, deepat, good, total = nil, nil, 255, 0, 0, 0
for _ in pairs(want) do total = total + 1 end
client.unpause(); client.speedmode((mode == "watch" and from <= 1) and 100 or 6400)
while true do
  local f, what, step = emu.framecount(), rb(0x18), rb(0x19)
  if mode == "watch" and f == from then client.speedmode(100) end
  if mode == "check" then
    if set[f] or f == last + 1 then say("frame " .. f .. ": the six bullet positions are " .. six()) end
    if f > 3400 and f <= last and emu.getregister("S") < deep then deep, deepat = emu.getregister("S"), f end
    if f == last then say(string.format("frame %d: screen %d of the level; since frame 3400 the stack was deepest at $01%02X, in frame %d", f, rb(0x64), deep, deepat)) end
    if f >= last and not begin and what == 6 then begin = f - last; say("frame " .. f .. ": the ending begins") end
    if begin and not page and what == 6 and step == 5 then page = f - last; say("frame " .. f .. ": the last page") end
    if want[f - last] then
      local right = memory.hash_region(0, 2048, "CIRAM (nametables)"):sub(1, 16) == want[f - last]
      if right then good = good + 1 end
      say("frame " .. f .. ": the picture of the ending is " .. (right and "right" or "wrong"))
    end
    if shots[f] then client.screenshot(out .. "/" .. f .. ".png") end
    if f >= last + stop then
      if not begin then say("frame " .. f .. ": no ending") end
      say((begin == starts and page == final and good == total) and "OK" or "FAILED"); log:close(); client.exit(); return
    end
  end
  emu.frameadvance()
end
