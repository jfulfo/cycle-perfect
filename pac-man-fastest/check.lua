-- Gives the recorded inputs (two bytes for each frame) to MAME's input ports and writes what happens to the file named by REPORT.
-- Joystick, coin and start button only. The memory of the game is only read.
local f = io.open(os.getenv("INPUTS"), "rb"); local b = f:read("a"); f:close(); local count = #b // 2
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
local n, coins, start, other, coin = 0, 0, nil, 0, 0
local millions, last, lives, state, begin, dots, done, lost, lost256 = 0, 0, nil, 0, nil, nil, nil, 0, 0
local function clock(frames)                                 -- 18.432 MHz / 3 / (384 * 264) = 60.606 frames a second
  local s = frames * 384 * 264 / 6144000
  return string.format("%d:%02d:%04.1f", s // 3600, s % 3600 // 60, s % 60)
end
-- all inputs that are not joystick, coin or start button; there should be none
for i = 0, count - 1 do local x, y = b:byte(2 * i + 1), b:byte(2 * i + 2); if x & ~0x2F ~= 0 or y & ~0x20 ~= 0 then other = other + 1 end end
subscription = emu.add_machine_frame_notifier(function()
  n = n + 1
  if n == fast then mac.video.throttled = true end
  if n == 600 then P("switches %02X; other inputs than joystick, coin and start button: %d", r(0x5080), other) end
  if n > 1000 and not done then
    local s = dec(r(0x4E82)) * 10000 + dec(r(0x4E81)) * 100 + dec(r(0x4E80))
    if s < last - 900000 then millions = millions + 1 end
    last = s; s = s + millions * 1000000
    local level, l, st = r(0x4E13) + 1, r(0x4E14), r(0x4E04)
    if lives and l < lives then if level < 256 then lost = lost + 1 else lost256 = lost256 + 1 end end
    lives = l
    if r(0x4E0E) == 244 and begin and not dots then dots = n end
    if st == 3 and state ~= 3 then
      if dots then P("  last dot %d frames after its begin, next board after %d", dots - begin, n - begin) end
      P("level %d: play begins in frame %d, score %d, lives %d", level, n, s, l); begin = n; dots = nil
    end
    state = st
    if s >= 3333360 then
      done = n; P("last dot in frame %d, score %d", n, s)
      P("coins %d; start button first pressed in input %d", coins, start)
      P("lives lost before level 256: %d; on level 256: %d", lost, lost256)
      P("from the start button to the last dot: %d frames, %s", n - start, clock(n - start))
    end
  end
  local i = n + 1                                            -- set now, read by the game in the next frame
  local v = {0, 0}
  if i < count then v = {b:byte(2 * i + 1), b:byte(2 * i + 2)} end
  if v[1] & 0x20 ~= 0 and coin == 0 then coins = coins + 1 end
  coin = v[1] & 0x20
  if v[2] & 0x20 ~= 0 and not start then start = i + 1 end   -- counted from 1
  for _, x in ipairs(fields) do x[1]:set_value((v[x[3]] & x[2]) ~= 0 and 1 or 0) end
  if n == count + 600 then
    if not done then P("3333360 points were NOT reached; score %d", millions * 1000000 + last) end
    out:close(); mac:exit()
  end
end)
