-- Reads only: reports what happens while MAME plays an .inp back. No input, no memory write, no taps.
local out=io.open(os.getenv("REPORT") or "report.txt","w"); local function P(...) out:write(string.format(...),"\n"); out:flush() end
local mac=manager.machine; local mem=mac.devices[":maincpu"].spaces["program"]
local function r(a) return mem:read_u8(a) end
local HF=tonumber(os.getenv("HASH_FRAMES") or "0")
P("MAME %s, set %s, DIP switches %02X, read-only script",emu.app_version(),emu.romname(),r(0x7d80))
local fr,last,riv,st,h=0,-1,8,0,0
S=emu.add_machine_frame_notifier(function()
  fr=fr+1
  local s=mem:read_range(0x6000,0x6aff,8); for i=1,#s,8 do h=(h*1000003+string.unpack("<I8",s,i))&0x7fffffffffffffff end
  local g=r(0x600a)
  if g~=last then
    if g==0x0c then st=fr; riv=8; P("frame %d: play starts, level %d screen type %d, bonus %d, lives %d, random bytes %02X %02X %02X, difficulty %d",fr,r(0x6229),r(0x6227),r(0x62b1),r(0x6228),r(0x6018),r(0x6019),r(0x601a),r(0x6380)) end
    if g==0x16 then P("frame %d: SCREEN COMPLETED, level %d screen type %d",fr,r(0x6229),r(0x6227)) end
    if g==0x0d then P("frame %d (frame %d of the screen): JUMPMAN DIES, level %d screen type %d, rivets left %d",fr,fr-st,r(0x6229),r(0x6227),r(0x6290)) end
    last=g end
  if g==0x0c and r(0x6227)==4 and r(0x6290)~=riv then riv=r(0x6290); if riv<8 then P("frame %d (frame %d of the screen): rivet removed, %d of 8 gone, bonus timer state %d",fr,fr-st,8-riv,r(0x6386)) end end
  if fr==HF then P("hash of work RAM over frames 1 to %d: %016x",fr,h) end
end)
