-- plays IN0/IN2 bytes from DKI (2 bytes per frame) through the input ports; dumps RAM each frame from frame DKA to DKN
local W=os.getenv("DKW"); local NF=tonumber(os.getenv("DKN")); local FA=tonumber(os.getenv("DKA") or "0")
local f=io.open(os.getenv("DKI"),"rb"); local inp=f:read("a"); f:close()
local out=io.open(W.."/ram.bin","wb"); local tr=io.open(W.."/time.txt","w")
local mac=manager.machine; local mem=mac.devices[":maincpu"].spaces["program"]
local CY=1e18/3072000
local function cyc() local t=mac.time; return t.seconds*3072000 + t.attoseconds/CY end
local vb,n,d1,d0=0,0,0,0
local FR=0
T1=mem:install_read_tap(0x0066,0x0066,"nmi",function(o,d,m) n=cyc()-vb; if FR+1>=FA then out:write(mem:read_range(0x6000,0x6bff,8),mem:read_range(0x7400,0x77ff,8)) end end)
T2=mem:install_write_tap(0x7d85,0x7d85,"dma",function(o,d,m) if d==1 then d1=cyc()-vb else d0=cyc()-vb end end)
local P=mac.ioport.ports; local I0,I2=P[":IN0"].fields,P[":IN2"].fields
local A={{I0["P1 Right"],1,1},{I0["P1 Left"],1,2},{I0["P1 Up"],1,4},{I0["P1 Down"],1,8},{I0["P1 Button 1"],1,16},{I2["Coin 1"],2,0x80},{I2["1 Player Start"],2,4}}
local fr=0
local PK={}; if os.getenv('DKP') then for l in io.lines(os.getenv('DKP')) do local a,b,c=l:match('(%d+) (%d+) (%d+)'); PK[#PK+1]={tonumber(a),tonumber(b),tonumber(c)} end end
S=emu.add_machine_frame_notifier(function()
  fr=fr+1; FR=fr
  if fr>=FA then tr:write(string.format("%d %.0f %.0f %.0f\n",fr,n,d1,d0)) end
  n,d1,d0=0,0,0
  for _,p in ipairs(PK) do if p[1]==fr then mem:write_u8(p[2],p[3]) end end
  vb=cyc()
  local b={inp:byte(2*fr+3) or 0,inp:byte(2*fr+4) or 0} -- the ports show a value set here one frame later
  for i=1,7 do local a=A[i]; a[1]:set_value((b[a[2]]&a[3])~=0 and 1 or 0) end
  if fr>=NF then out:close(); tr:close(); mac:exit() end
end)
