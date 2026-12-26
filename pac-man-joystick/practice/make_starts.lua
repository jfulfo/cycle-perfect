-- Makes the starting points for practice.lua on this PC: plays a recording from power-on to level 9 and saves MAME's state there.
-- The recording goes through MAME's input ports; the memory of the game is only read. COIN names the recording: 794 (the whole game itself) or 808, 813, 815, 816,
-- the same game with the coin some frames later. The time of the coin decides about the luck on level 9, so there are five.
local zlib = require("zlib")
local function load(name) local f = assert(io.open(name, "rb")); local z = f:read("a"); f:close(); return (zlib.inflate()(z)) end
local coin = os.getenv("COIN")
local game = load("../recordings/pacman-joystick-3337380.inputs.gz")
local way = coin == "794" and game or load("to-level-9-coin-" .. coin .. ".inputs.gz")
local LEVEL9 = 45073                                                                    -- input of the whole game with which play begins on level 9
local begin = ({["794"] = LEVEL9, ["808"] = 45085, ["813"] = 45091, ["815"] = 45091, ["816"] = 45091})[coin]
local saves = {[-130] = "level", [2332] = "end", [2640] = "exact"}                       -- frame of play on level 9: from the start, the last 10 seconds, just before the exact push
local STOP = 2985

local mac = manager.machine
local mem = mac.devices[":maincpu"].spaces["program"]
local function r(a) return mem:read_u8(a) end
local in0, in1 = mac.ioport.ports[":IN0"], mac.ioport.ports[":IN1"]
local fields = {}
for _, k in ipairs{0x01, 0x02, 0x04, 0x08, 0x20} do fields[#fields + 1] = {in0:field(k), k, 1} end
fields[#fields + 1] = {in1:field(0x20), 0x20, 2}
local function score() return tonumber(string.format("%02X%02X%02X", r(0x4E82), r(0x4E81), r(0x4E80))) or -1 end
local function give_up(why) print("coin " .. coin .. ": " .. why .. ". Is this MAME 0.289 with the set pacman?"); mac:exit() end

local path, stick = {}, {}
if coin == "794" then                                                                    -- the joystick of level 9, for the modes in which the script plays
  local names, before = {[0] = "none", [1] = "up", [2] = "left", [4] = "right", [8] = "down"}, nil
  for i = 0, 2980 do
    local d = names[game:byte(2 * (LEVEL9 + i) + 1) & 15]
    if d ~= before then stick[#stick + 1] = i .. " " .. d; before = d end
  end
end
local n = 0
subscription = emu.add_machine_frame_notifier(function()
  n = n + 1
  local k = n - begin                                                                    -- frame of play on level 9
  local play = r(0x4E00) == 3 and r(0x4E04) == 3 and r(0x4E13) == 8
  if k == -1 and play or k == 0 and (not play or score() ~= 126400) then return give_up("level 9 does not begin as it should") end
  if k >= 1 and k <= 2981 then path[#path + 1] = string.format("%d %d %d", k - 1, r(0x4D08), r(0x4D09)) end
  if saves[k] then mac:save(saves[k] .. coin) end
  if k == STOP then
    local s = score()
    if coin == "794" then
      if s ~= 140010 then return give_up("the score after the energizer is " .. s .. " and not 140010") end
      local f = io.open("made/path.txt", "w"); f:write(table.concat(path, "\n"), "\n"); f:close()
      f = io.open("made/stick.txt", "w"); f:write(table.concat(stick, "\n"), "\n"); f:close()
    end
    local f = io.open("made/ready" .. coin .. ".txt", "w"); f:write("made by make_starts.lua\n"); f:close()
    print("coin " .. coin .. ": ready"); return mac:exit()
  end
  local i, v = n + 1, {0, 0}                                                             -- set now, read by the game in the next frame
  if i <= begin then v = {way:byte(2 * i + 1) or 0, way:byte(2 * i + 2) or 0} else v[1] = game:byte(2 * (LEVEL9 + i - begin) + 1) end
  for _, x in ipairs(fields) do x[1]:set_value((v[x[3]] & x[2]) ~= 0 and 1 or 0) end
end)
