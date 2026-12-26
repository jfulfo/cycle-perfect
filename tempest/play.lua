-- Gives a recording of the controls, one line for each frame from power-on, to MAME's own controls. It writes nothing to the memory of the game.
-- MODE=watch: nothing else, and the game's memory is not read either. MODE=check: it also reads the memory once a frame, writes the steps to REPORT and compares.
if STARTED then io.open(os.getenv("REPORT"), "a"):write("the machine was reset\nown program: not running\n"); manager.machine:exit(); return end; STARTED = true
local mac = manager.machine; local ports = mac.ioport.ports
local buttons = {ports[":IN0"]:field(4), ports[":IN2"]:field(0x20), ports[":BUTTONSP1"]:field(2), ports[":BUTTONSP1"]:field(1), ports[":IN2"]:field(0x40)}
local knob = ports[":KNOBP1"]:field(15)                      -- buttons: coin, start 1, fire, superzapper, start 2
local line = {}; for l in io.lines(os.getenv("INPUTS")) do line[#line + 1] = l end
local watch = os.getenv("MODE") == "watch"; local fast = tonumber(os.getenv("FASTUNTIL") or "") or 0
if watch and fast > 0 then mac.video.throttled = false end
local n = 0

local function controls()
  local l = line[n]; if not l then return end                -- after the last line the controls stay as they are
  local b = l:byte(1) - 48
  for i, x in ipairs(buttons) do x:set_value((b >> (i - 1)) & 1) end
  knob:set_value(tonumber(l:sub(2, 2), 16))
end

-- our own bytes: the nine spikes, and the program that arrives last (listed in programs.txt)
local spikes = "A7 40 A5 4C 65 51 95 6E 60"
local program = "A9 00 85 53 A2 56 BD A9 05 9D FF 1F CA D0 F7 A9 00 85 53 F0 FA " ..
  "40 80 00 71 78 00 40 1F C0 60 05 68 00 70 8A A8 3B A8 42 A8 83 A8 B4 A8 8A A8 23 A8 A2 A8 8A A8 B4 A8 42 A8 83 A8 B4 A8 60 A8 65 A8 8A A8 " ..
  "40 80 00 71 28 00 7C 1F C0 60 01 68 00 70 42 A8 60 A8 B4 A8 8A A8 3B A8 23 A8 B4 A8 32 A8 00 A8 5A A8 23 A8 40 80 20 20"

local out, mem, cpu, text
if not watch then
  out = io.open(os.getenv("REPORT"), "w"); cpu = mac.devices[":maincpu"]; mem = cpu.spaces["program"]
  local function r(a) return mem:read_u8(a) end
  local function P(...) out:write(string.format(...), "\n"); out:flush() end
  local function bytes(a, count) local t = {}; for i = 0, count - 1 do t[#t + 1] = string.format("%02X", r(a + i)) end; return table.concat(t, " ") end
  local function score() return string.format("%X%02X%02X", r(0x42), r(0x41), r(0x40)) end
  local seen, other, mine, inside = {}, 0, 0, 0
  local function once(k, ok, ...) if ok and not seen[k] then seen[k] = true; P(...) end end
  text = function()
    once("flag", n > 60 and r(0x0455) ~= 0, "frame %d: the title screen sets the flag of the copy protection", n)
    once("start", seen.flag and r(0x48) == 3 and r(0x46) == 0, "frame %d: a game on one coin begins on level 1, and the flag is still set", n)
    once("180", n > 3000 and r(0x42) >= 0x18, "frame %d: %s points; from here on the last two digits of the score choose a memory address, and 1 is added there", n, score())
    once("nine", bytes(0x03B3, 9) == spikes, "frame %d: the nine spikes are %s", n, spikes)
    once("jump", seen.nine and r(1) == 1, "frame %d: score %s; the game now runs the nine spikes as a program", n, score())
    once("load", seen.jump and r(1) == 0x9C, "frame %d: score %s; the first loader, written by shots and knob, is started", n, score())
    if n > 60 then for _, a in ipairs{0x011B, 0x011F, 0x00B5, 0x016C, 0x0720} do if n <= 46593 and r(a) ~= 0 then other = other + 1 end end end
    if n > #line then
      local pc = cpu.state["PC"].value; if pc >= 0x0595 and pc <= 0x05A9 then inside = inside + 1 end
    end
    if n == #line then P("frame %d: end of the recording", n); mac.screens[":screen"]:snapshot("end.png") end
    if n == #line + 600 then
      local ok = seen.flag and seen.nine and seen.jump and seen.load and other == 0 and bytes(0x0595, 107) == program and bytes(0x2000, 86) == program:sub(-257) and inside > 0
      P("the flags of the five other checks were set in %d frames", other)
      P("600 frames later: our program is in the memory: %s; its picture list is in the display memory: %s; the processor was in it at the end of %d of these frames",
        bytes(0x0595, 107) == program and "yes" or "no", bytes(0x2000, 86) == program:sub(-257) and "yes" or "no", inside)
      P(ok and "own program: running" or "own program: not running"); out:close(); mac.screens[":screen"]:snapshot("later.png"); mac:exit()
    end
  end
end

subscription = emu.add_machine_frame_notifier(function()
  n = n + 1; controls()
  if watch then if n == fast then mac.video.throttled = true end else text() end
end)
