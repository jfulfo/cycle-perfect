-- Gives the recorded inputs (two bytes for each frame from power-on) to MAME's input ports and writes what happens to the file named by REPORT.
-- Joystick, one coin and the start button only. The memory of the game is only read.
local f = io.open(os.getenv("INPUTS"), "rb"); local b = f:read("a"); f:close(); local count = #b // 2
local short = os.getenv("SHORT") == "1"                      -- stop on level 9, shortly after the energizer
local out = io.open(os.getenv("REPORT"), "w")
local function P(...) out:write(string.format(...), "\n"); out:flush() end
local mac = manager.machine
local mem = mac.devices[":maincpu"].spaces["program"]
local function r(a) return mem:read_u8(a) end
local function dec(x) return (x >> 4) * 10 + (x & 15) end
local in0, in1 = mac.ioport.ports[":IN0"], mac.ioport.ports[":IN1"]
local fields = {}                                            -- up, left, right, down, coin; start button of player 1
for _, k in ipairs{0x01, 0x02, 0x04, 0x08, 0x20} do fields[#fields + 1] = {in0:field(k), k, 1} end
fields[#fields + 1] = {in1:field(0x20), 0x20, 2}
local fast = tonumber(os.getenv("FASTUNTIL") or "") or 0     -- up to this frame as fast as the PC can
if fast > 0 then mac.video.throttled = false end

-- what the rules can give in one frame: a dot (10) or an energizer (50), and a ghost or a fruit; "two": in two frames
local once, two = {}, {}
for _, x in ipairs{0, 10, 50} do for _, y in ipairs{0, 200, 400, 800, 1600, 100, 300, 500, 700, 1000, 2000, 3000, 5000} do
  once[x + y] = true; for _, z in ipairs{0, 10, 50} do two[x + y + z] = true end
end end

-- coins, start button, and inputs that are neither of these nor the joystick
local coins, starts, other, stick_only_from = 0, 0, 0, 0
for i = 0, count - 1 do
  local x, y = b:byte(2 * i + 1), b:byte(2 * i + 2); local px, py = 0, 0
  if i > 0 then px, py = b:byte(2 * i - 1), b:byte(2 * i) end
  if x & 0x20 ~= 0 and px & 0x20 == 0 then coins = coins + 1 end
  if y & 0x20 ~= 0 and py & 0x20 == 0 then starts = starts + 1 end
  if x & ~0x2F ~= 0 or y & ~0x20 ~= 0 then other = other + 1 end
  if x & ~0x0F ~= 0 or y ~= 0 then stick_only_from = i + 1 end
end

local n, millions, last, held, begin, wrong = 0, 0, 0, nil, nil, 0
local function finish()
  if held then wrong = wrong + 1; P("not explained by the rules: level %d, frame %d: %d -> %d", held.level, held.n, held.from, held.to) end
  P("wrong additions: %d; %s: %d", wrong, short and "score after the second energizer of level 9" or "score at the end of the game", millions * 1000000 + last)
  out:close(); mac:exit()
end
subscription = emu.add_machine_frame_notifier(function()
  n = n + 1
  if n == fast then mac.video.throttled = true end
  if n == 600 then P("MAME %s, switches %02X; coins %d, start button %d, other buttons %d; only the joystick from input %d of %d on",
    emu.app_version(), r(0x5080), coins, starts, other, stick_only_from, count) end
  if n > 1000 then
    local s = dec(r(0x4E82)) * 10000 + dec(r(0x4E81)) * 100 + dec(r(0x4E80))
    if s < last - 900000 then millions = millions + 1; last = last - 1000000 end
    local d, level = s - last, r(0x4E13) + 1
    if held and two[s - held.from] then held = nil           -- one frame ended in the middle of an addition, and the next one has the right sum
    elseif held and d ~= 0 and n == held.n + 1 then held.to = s
    else
      if held then wrong = wrong + 1; P("not explained by the rules: level %d, frame %d: %d -> %d", held.level, held.n, held.from, held.to); held = nil end
      if not once[d] then held = {n = n, level = level, from = last, to = s} end
    end
    last = s
    if not begin and level == 9 and r(0x4E00) == 3 and r(0x4E04) == 3 then
      begin = n; P("level 9: play begins in frame %d, score %d, lives %d", n, s, r(0x4E14))
    end
    if begin and (n == begin + 2974 or n == begin + 2990) then P("level 9, %s the second energizer: score %d", n == begin + 2974 and "before" or "after", s) end
    if short and begin and n == begin + 3000 then return finish() end
  end
  local i = n + 1                                            -- set now, read by the game in the next frame
  local v = {0, 0}
  if i < count then v = {b:byte(2 * i + 1), b:byte(2 * i + 2)} end
  for _, x in ipairs(fields) do x[1]:set_value((v[x[3]] & x[2]) ~= 0 and 1 or 0) end
  if n == count + 60 then
    if short then P("level 9 was not reached") end
    finish()
  end
end)
