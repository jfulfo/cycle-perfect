-- Writes every change of score, lives and level to the file named by REPORT. Only reads memory.
local out = io.open(os.getenv("REPORT"), "w")
local function P(...) out:write(string.format(...), "\n"); out:flush() end
local mac = manager.machine
local mem = mac.devices[":maincpu"].spaces["program"]
local function r(a) return mem:read_u8(a) end
local last, n = "", 0
-- INPUTS: play a list of inputs (two bytes for each frame) through the input ports instead of a recording.
-- VARIANT: "nocoin" leaves out the coins from input frame FROM on, "late" gives them one frame later.
local b, count, variant, from = nil, 0, os.getenv("VARIANT") or "", tonumber(os.getenv("FROM") or "0")
if (os.getenv("INPUTS") or "") ~= "" then local f = io.open(os.getenv("INPUTS"), "rb"); b = f:read("a"); f:close(); count = #b // 2 end
-- FASTUNTIL: as fast as the PC can up to this frame, then at normal speed.
local fast = tonumber(os.getenv("FASTUNTIL") or "0")
if fast > 0 then mac.video.throttled = false end
local fields = {}
if b then
  local in0, in1 = mac.ioport.ports[":IN0"], mac.ioport.ports[":IN1"]
  for _, k in ipairs{0x01, 0x02, 0x04, 0x08, 0x20, 0x40} do fields[#fields + 1] = {in0:field(k), k, 1} end
  fields[#fields + 1] = {in1:field(0x20), 0x20, 2}
end
subscription = emu.add_machine_frame_notifier(function()
  n = n + 1
  if n == fast then mac.video.throttled = true end
  if n == 200 then P("switches %02X", r(0x5080)) end
  if n > 600 then
    local s = string.format("%02X%02X%02X, lives %d, level %d", r(0x4E82), r(0x4E81), r(0x4E80), r(0x4E14), r(0x4E13) + 1)
    if s ~= last then P("frame %d: %s", n, s); last = s end
  end
  if b then
    local i = n + 1   -- set in this notification, an input is read in the next frame
    local v = {0, 0}
    if i >= 0 and i < count then v = {b:byte(2 * i + 1), b:byte(2 * i + 2)} end
    if i >= from and variant == "nocoin" then v[1] = v[1] & 0x1F end
    if i >= from and i < count and variant == "late" then v[1] = (v[1] & 0x1F) | (b:byte(2 * i - 1) & 0xE0) end
    for _, f in ipairs(fields) do f[1]:set_value((v[f[3]] & f[2]) ~= 0 and 1 or 0) end
  end
end)
