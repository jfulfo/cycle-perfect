-- Watches a recording of Castlevania III play in BizHawk. It reads the console's memory and never presses or writes anything.
-- $0018 what the game is doing (04 a stage, 0C and 0D the ending), $0019 the step of it, $0032 $0033 $0034 the room, $0035 the lives,
-- $0026 and $0027 the buttons newly pressed on controller 1 and 2, $0028 and $0029 all that are held on controller 1 and 2
-- everything that belongs to one recording stands in these few lines: the last button, then, counted from it, the frames in which the ending
-- begins, its last page begins and this script stops, and the text of the ending: a check sum of the picture memory at five moments
local fast = { 25948, 0, 8957, 9230, { [1000] = "2ECA1020FB2FE3CE", [2500] = "D03BD660A13185F5", [4500] = "B994E79833F95792", [6000] = "860357BFAA3FED6C", [8900] = "A6F3737AF0A6AD17" } }
local both = { 26346, 0, 8957, 9230, { [1000] = "2ECA1020FB2FE3CE", [2500] = "D03BD660A13185F5", [4500] = "B994E79833F95792", [6000] = "860357BFAA3FED6C", [8900] = "A6F3737AF0A6AD17" } }
local last, starts, thanks, stop, want = table.unpack(os.getenv("CV_RUN"):find("both") and both or fast)

local out, mode, from = os.getenv("CV_OUT"), os.getenv("CV_MODE"), tonumber(os.getenv("CV_FROM"))
local shots = {}; for n in os.getenv("CV_SHOTS"):gmatch("%d+") do shots[tonumber(n)] = true end
local rb = mainmemory.readbyte
local log = io.open(out .. "/result.txt", "w")
local function say(s) log:write(s .. "\n"); log:flush() end
local function room() return string.format("block %d-%02d, part %X", rb(0x32) + 1, rb(0x33) + 1, rb(0x34)) end
say("BizHawk " .. client.getversion() .. ", game file " .. gameinfo.getromhash():lower() .. ", recording of " .. movie.length() .. " frames")

local begin, final, seen, now, since, good, total = nil, nil, "", "", 0, 0, 0
for _ in pairs(want) do total = total + 1 end
client.unpause(); client.speedmode((mode == "watch" and from <= 1) and 100 or 6400)
while true do
  local f, what, step = emu.framecount(), rb(0x18), rb(0x19)
  if mode == "watch" and f == from then client.speedmode(100) end
  if mode == "check" then
    if room() ~= now then now, since = room(), f end
    if what == 4 and f < last and now ~= seen and f - since >= 5 then seen = now; say("frame " .. since .. ": " .. seen) end
    if f == last then say(string.format("frame %d: the buttons in the memory are %02X %02X %02X %02X", f, rb(0x26), rb(0x27), rb(0x28), rb(0x29))) end
    if f >= last and not begin and what == 0x0C then begin = f - last; say("frame " .. f .. ": the ending begins") end
    if begin and not final and what == 0x0D and step == 0x0B then final = f - last; say("frame " .. f .. ": the last page") end
    if want[f - last] then
      local right = memory.hash_region(0, 2048, "CIRAM (nametables)"):sub(1, 16) == want[f - last]
      if right then good = good + 1 end
      say("frame " .. f .. ": the text of the ending is " .. (right and "right" or "wrong"))
    end
    if shots[f] then client.screenshot(out .. "/" .. f .. ".png") end
    if f >= last + stop then
      if not begin then say("frame " .. f .. ": no ending") end
      say((begin == starts and final == thanks and good == total) and "OK" or "FAILED"); log:close(); client.exit(); return
    end
  end
  emu.frameadvance()
end
