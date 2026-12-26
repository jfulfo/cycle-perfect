-- Watches a recording of Castlevania play in BizHawk. It reads the console's memory and never presses or writes anything.
-- $0018 what the game is doing (05 a stage, 0F the ending), $0019 the step of it, $0033 the page of the credits, $0028 the stage (05 is stage 5, 00 the first of the second quest),
-- $00F5 to $00F8 the buttons as the game keeps them
local out, mode, from = os.getenv("CV_OUT"), os.getenv("CV_MODE"), tonumber(os.getenv("CV_FROM"))
local shots = {}; for n in os.getenv("CV_SHOTS"):gmatch("%d+") do shots[tonumber(n)] = true end
-- the text of the ending: a check sum of the picture memory at five moments
local want = { [10300] = "E25CD9D13E40D7A0", [11100] = "44D95ECABDD21439", [12300] = "4CC1BF6985392260", [12900] = "51421B8690885C75", [13300] = "6CD8E98864C923E2" }
local rb = mainmemory.readbyte
local log = io.open(out .. "/result.txt", "w")
local function say(s) log:write(s .. "\n"); log:flush() end
say("BizHawk " .. client.getversion() .. ", game file " .. gameinfo.getromhash():lower() .. ", recording of " .. movie.length() .. " frames")

local begin, page, quest, good = nil, nil, nil, 0
client.unpause(); client.speedmode((mode == "watch" and from <= 1) and 100 or 6400)
while true do
  local f, what = emu.framecount(), rb(0x18)
  if mode == "watch" and f == from then client.speedmode(100) end
  if mode == "check" then
    if f == 9377 then say(string.format("frame %d: stage %d, the buttons in the memory are %02X %02X %02X %02X", f, rb(0x28), rb(0xF5), rb(0xF6), rb(0xF7), rb(0xF8))) end
    if f > 9377 and not begin and what == 0x0F then begin = f; say("frame " .. f .. ": the ending begins") end
    if begin and not page and rb(0x33) == 0x0B and what == 0x0F then page = f; say("frame " .. f .. ": the last page, THANK YOU FOR PLAYING") end
    if page and not quest and what ~= 0x0F and rb(0x28) == 0 then quest = f; say("frame " .. f .. ": the second quest begins") end
    if want[f] then
      local h = memory.hash_region(0, 2048, "CIRAM (nametables)"):sub(1, 16)
      if h == want[f] then good = good + 1 end
      say("frame " .. f .. ": the text of the ending is " .. (h == want[f] and "right" or "wrong"))
    end
    if shots[f] then client.screenshot(out .. "/" .. f .. ".png") end
    if f >= 13500 then
      if not begin then say("frame " .. f .. ": no ending") end
      say((begin == 9381 and page == 13121 and quest == 13424 and good == 5) and "OK" or "FAILED"); log:close(); client.exit(); return
    end
  end
  emu.frameadvance()
end
