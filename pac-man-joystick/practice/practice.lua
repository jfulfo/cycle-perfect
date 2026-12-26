-- Pac-Man, level 9: practice for the wrong addition at the energizer, with the joystick alone.
-- Reads the game's memory and its input port and never writes memory. In the modes "watch" and "exact" it moves the joystick.
--   MODE=watch  the script does everything.
--   MODE=exact  the script moves the joystick, you do only the exact push and the last one.
--   MODE=all    you do everything.
-- START: names of saved starts with commas, used one after the other. FIRST: frame of play on level 9 with which they begin. HELP=0: no countdown. TRIES: stop after so many.
-- After every try it says which push was how many frames too early or too late and what the score did, on the screen and in made/results.txt.
local mode = os.getenv("MODE") or "all"
local help = os.getenv("HELP") ~= "0"
local first = tonumber(os.getenv("FIRST") or "") or 0
local tries = tonumber(os.getenv("TRIES") or "") or 0
local starts = {}; for x in (os.getenv("START") or "level794"):gmatch("[^,]+") do starts[#starts + 1] = x end
local start = starts[1]

-- frames of play on level 9; the first one is 0
local ENERGIZER, EXACT = 2975, 2850
local LAST_FROM, LAST_OPEN = 2962, 2960            -- the last push: first good frame; from here on it is yours
local OPEN_BEFORE, OPEN_AFTER = 20, 12             -- mode "exact": the joystick is yours from 20 frames before the exact push to 12 after it

local mac = manager.machine
local mem = mac.devices[":maincpu"].spaces["program"]
local function r(a) return mem:read_u8(a) end
local in0 = mac.ioport.ports[":IN0"]
local field = {up = in0:field(1), left = in0:field(2), right = in0:field(4), down = in0:field(8)}
local function hold(d) for name, f in pairs(field) do f:set_value(name == d and 1 or 0) end end
local function free() for _, f in pairs(field) do f:clear_value() end end

local pushes = {}
for l in io.lines("pushes.txt") do
  local k, d, a, b = l:match("^(%d+) (%a+) (%-?%d+) (%-?%d+)")
  if k then pushes[#pushes + 1] = {k = tonumber(k), d = d, a = tonumber(a), b = tonumber(b)} end
end
local path = {}
for l in io.lines("made/path.txt") do local n, x, y = l:match("(%d+) (%d+) (%d+)"); path[tonumber(n)] = {tonumber(x), tonumber(y)} end
local plan = {}
for l in io.lines("made/stick.txt") do local a, d = l:match("(%d+) (%a+)"); plan[#plan + 1] = {a = tonumber(a), d = d} end
local function planned(i) local d = "right"; for _, m in ipairs(plan) do if i >= m.a then d = m.d end end; return d end

local log = io.open("made/results.txt", "a")
local function say(s) print(s); log:write(s, "\n"); log:flush() end
local function show(s) mac:popmessage(s) end
local function score() return tonumber(string.format("%02X%02X%02X", r(0x4E82), r(0x4E81), r(0x4E80))) or -1 end

local now = 0                                      -- the joystick as the game itself reads it
tap = mem:install_read_tap(0x5000, 0x5000, "practice", function(offset, data, mask) now = ~data & 0xFF end)
local function direction(v)                        -- when two are held, the game takes them in this order
  if v & 2 ~= 0 then return "left" elseif v & 4 ~= 0 then return "right" elseif v & 1 ~= 0 then return "up" elseif v & 8 ~= 0 then return "down" end
end

local n, running, done, wait, try = 0, false, false, 0, 0
local read, left_path, before, ghost = {}, nil, 0, false

local function off(x)
  if x == 0 then return "exact" end
  return string.format("%d frame%s too %s", math.abs(x), math.abs(x) == 1 and "" or "s", x < 0 and "early" or "late")
end
local function find(d, from, to) for i = from, math.min(n - 1, to) do if direction(read[i] or 0) == d then return i end end end

local function check_all()                         -- mode "all": every push so far; returns what to say about the exact one and the first push outside its window
  local at, bad, exact = first - 1, nil, nil
  for _, p in ipairs(pushes) do if p.b >= first then
    local f = find(p.d, at + 1, p.b + 60)
    if not f then if n > p.b then say(string.format("  push %d (%s): not seen", p.k, p.d)); bad = bad or p.k end; break end
    at = f
    local a = math.max(p.a, 0)
    local o = f < a and f - a or f > p.b and f - p.b or 0
    if p.a == p.b then exact = off(o); say(string.format("  THE EXACT PUSH %d (%s): %s", p.k, p.d, exact))
    elseif o ~= 0 then say(string.format("  push %d (%s): %s (window: frames %d to %d)", p.k, p.d, off(o), a, p.b)) end
    if o ~= 0 then bad = bad or p.k end
  end end
  if not bad then say(at < first and "  no push was seen" or "  all pushes seen so far were inside their windows") end
  return exact, bad
end

local function report(why)
  try = try + 1; say(string.format("--- try %d (%s, %s): %s", try, mode, start, why))
  local exact, bad, last
  if mode == "all" then exact, bad = check_all() end
  if mode == "exact" and n > EXACT - OPEN_BEFORE then
    local f = find("down", EXACT - OPEN_BEFORE, EXACT + 60)
    exact = not f and "not seen" or f >= EXACT + OPEN_AFTER and "not pushed in time" or off(f - EXACT)
    say("  THE EXACT PUSH (down): " .. exact)
  end
  if left_path then say(string.format("  Pac-Man left the path in frame %d (%.1f seconds after play began)", left_path, left_path / 60.6)) end
  if n >= ENERGIZER and mode ~= "watch" then
    local f = find("right", LAST_OPEN, ENERGIZER + 5)
    if not f then last = "not seen"
    elseif f > ENERGIZER then last = off(f - ENERGIZER)
    elseif f < LAST_FROM then last = (mode == "exact" and f == LAST_OPEN) and "too early" or off(f - LAST_FROM)
    else last = string.format("good, %d frame%s before the energizer (1 to 14 are good)", ENERGIZER + 1 - f, f == ENERGIZER and "" or "s") end
    say("  the last push (right): " .. last)
  end
  local message = why
  if n > ENERGIZER + 8 then
    local gain, text = score() - before, nil
    if before ~= 129960 or gain ~= 250 and gain ~= 10050 and gain ~= 50 then
      text = "a miss: " .. (before == 127960 and gain ~= 0 and "the fruit was not eaten" or "Pac-Man was not at the energizer in the right frame")
    elseif gain == 10050 then text = "THE GLITCH: 9,800 points too many"
    elseif gain == 250 then text = "no glitch, the right sum (+250)"
    elseif ghost then text = "a wrong sum, but the ghost's 200 points are lost"
    else text = "a miss: no ghost was on the energizer" end
    say(string.format("  score %d -> %d: %s", before, before + gain, text)); message = text
  else message = "a miss: " .. why; say("  " .. message) end
  if last then message = message .. "\nlast push: " .. last end
  if exact then message = message .. "\nexact push: " .. exact end
  if bad then message = message .. "\nfirst push outside its window: " .. bad end
  show(message)
end

frame_of_play = function() return running and n or nil end
say(string.format("Pac-Man practice, MAME %s, switches %02X", emu.app_version(), r(0x5080)))
subscription = emu.add_machine_frame_notifier(function()
  if wait > 0 then                                 -- five seconds to read the result, then the next try
    wait = wait - 1
    if mode == "watch" then hold(nil) else free() end
    if wait == 0 then
      if tries > 0 and try >= tries then return mac:exit() end
      running, done, n, start = false, false, 0, starts[try % #starts + 1]; mac:load(start)
    end
    return
  end
  local play = r(0x4E00) == 3 and r(0x4E04) == 3 and r(0x4E13) == 8
  if not running then
    if play and (first > 0 or r(0x4E0E) == 0) and not done then running, n, read, left_path = true, first, {}, nil end
  else
    read[n] = now
    if n == ENERGIZER - 1 then before = score(); ghost = false end
    if n >= ENERGIZER and n <= ENERGIZER + 3 and r(0x4DA4) ~= 0 then ghost = true end
    local p = path[n]
    if p and not left_path and n <= ENERGIZER and (math.abs(p[1] - r(0x4D08)) > 6 or math.abs(p[2] - r(0x4D09)) > 6) then left_path = n end
    n = n + 1
    local why
    if n > ENERGIZER + 12 then why = "to the energizer"
    elseif not play then why = "Pac-Man was caught or the level ended"
    elseif left_path and n > left_path + 20 then why = "off the path" end
    if why then report(why); running, done, wait = false, true, 300; return end
  end
  if running and help then
    if n == EXACT - 90 then show("... EXACT PUSH: down in 3") elseif n == EXACT - 60 then show("... 2") elseif n == EXACT - 30 then show("... 1") end
  end
  local i = n + 1                                  -- set now, read by the game in the next frame
  local yours = mode == "all" or mode == "exact" and running and (i >= EXACT - OPEN_BEFORE and i < EXACT + OPEN_AFTER or i >= LAST_OPEN)
  if yours then free() elseif not running then hold(nil) elseif i > ENERGIZER - 6 then hold("right") else hold(planned(i)) end
end)
