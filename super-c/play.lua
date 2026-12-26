-- Watches a recording of Super C play in BizHawk. It reads the console's memory and never presses or writes anything.
-- $0038 is what the game is doing (03 a level, 08 the credits), $00F1 to $00F4 are the buttons as the game keeps them
local out, mode, from, name = os.getenv("SC_OUT"), os.getenv("SC_MODE"), tonumber(os.getenv("SC_FROM")), os.getenv("SC_NAME")
local shots = {}; for n in os.getenv("SC_SHOTS"):gmatch("%d+") do shots[tonumber(n)] = true end
local text = name:sub(1, 4) == "text"
local ours = { [10] = "THIS TEXT IS NOT IN SUPER C", [14] = "TYPED WITH TWO CONTROLLERS", [18] = "NOW THE ENDING" }
-- the text of the credits: a check sum of the picture memory at five moments, the same five in both recordings
local pages = { "F5266B9E5EAD2B1F", "1656934709C8791C", "69312F5F6C164E89", "934B5876468655F4", "C1C9CC9D133E9DB3" }
local when = text and { 6060, 6760, 7460, 7960, 11000 } or { 5200, 5900, 6600, 7100, 10300 }
local want = {}; for i, f in ipairs(when) do want[f] = pages[i] end
local begin, last = text and 5653 or 4796, text and 11010 or 10310
local rb = mainmemory.readbyte
local log = io.open(out .. "/result.txt", "w")
local function say(s) log:write(s .. "\n"); log:flush() end
say("BizHawk " .. client.getversion() .. ", game file " .. gameinfo.getromhash():lower() .. ", recording " .. name .. ", " .. movie.length() .. " frames")

-- a line of the screen as text: in this game's font 0 is a space and 11 to 36 are A to Z
local function line(row)
  local s = ""
  for i = 0, 31 do local c = memory.readbyte(row * 32 + i, "CIRAM (nametables)"); s = s .. (c == 0 and " " or c >= 11 and c <= 36 and string.char(54 + c) or "?") end
  return (s:gsub("^ +", ""):gsub(" +$", ""))
end

local start, good, right, bytes, step = nil, 0, 0, "", 0
client.unpause(); client.speedmode((mode == "watch" and from <= 1) and 100 or 6400)
while true do
  local f = emu.framecount()
  if mode == "watch" and f == from then client.speedmode(100) end
  if mode == "check" then
    if not text and f >= 4792 and f <= 4799 then
      local b = string.format("%02X %02X %02X %02X", rb(0xF1), rb(0xF2), rb(0xF3), rb(0xF4))
      if b ~= bytes then say("frame " .. f .. ": the buttons in the memory are " .. b); bytes = b end
    end
    if text and step == 0 and rb(0xF9) == 0x4C and rb(0xFA) == 0xF3 and rb(0xFB) == 0 then step = 1; say("frame " .. f .. ": the circle is closed, only the buttons run") end
    if text and step == 1 and rb(0xFA) == 0xA0 then step = 2; say("frame " .. f .. ": the loader starts") end
    if text and (f == 5110 or f == 5640) then
      for _, r in ipairs({ 10, 14, 18 }) do
        local s = line(r); if s == ours[r] then right = right + 1 end
        say("frame " .. f .. ": the screen says " .. s)
      end
    end
    if not start and rb(0x38) == 8 then start = f; say("frame " .. f .. ": the game goes to its credits") end
    if want[f] then
      local ok = memory.hash_region(0, 2048, "CIRAM (nametables)"):sub(1, 16) == want[f] and rb(0x38) == 8
      if ok then good = good + 1 end
      say("frame " .. f .. ": the text of the credits is " .. (ok and "right" or "wrong"))
    end
    if shots[f] then client.screenshot(out .. "/" .. f .. ".png") end
    if f >= last then
      say((start == begin and good == 5 and (not text or right == 6)) and "OK" or "FAILED"); log:close(); client.exit(); return
    end
  end
  emu.frameadvance()
end
