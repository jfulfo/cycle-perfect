local W=os.getenv("PMW"); local name=os.getenv("PMDUMP"); local out=io.open(W.."/"..name..".result.txt","w")
local function P(...) out:write(string.format(...).."\n"); out:flush() end
local f=io.open(W.."/"..name,"rb"); local n=string.unpack("<I4",f:read(4)); local REC=2+2+64+0x1000
local mac=manager.machine; local mem=mac.devices[":maincpu"].spaces["program"]
local a0,a1=0xff,0xff; local ev={}; local t0=0; local HZ=3072000
T0=mem:install_read_tap(0x5000,0x5000,"a",function(o,d,m) return a0 end)
T1=mem:install_read_tap(0x5040,0x5040,"b",function(o,d,m) return a1 end)
local function now() return mac.time.seconds*HZ+mac.time.attoseconds*1e-18*HZ end
W1=mem:install_write_tap(0x4e80,0x4e80,"c",function(o,d,m) ev[#ev+1]={1,now()} end)
W2=mem:install_write_tap(0x4c82,0x4c82,"d",function(o,d,m) ev[#ev+1]={0,now()} end)
local PK={}; local pf=os.getenv('PMPOKE'); if pf and pf~='' then for l in io.lines(W..'/'..pf) do local a,b,c=l:match('(%d+) (%d+) (%d+)'); PK[#PK+1]={tonumber(a),tonumber(b),tonumber(c)} end end
local pend,k=nil,0; local shift=nil; local bad,first,hist,evbad=0,-1,{},0; local SKIP=tonumber(os.getenv("PMSKIP") or "0")
local function skipaddr(a) return false end
local lastt=0; pend=f:read(REC)
SUB=emu.add_machine_frame_notifier(function()
  local ok,e=pcall(function()
  local t=now(); NT=(NT or 0)+1; if NT<=4 then P('notifier %d at cycle %.1f',NT,t) end
  if SKIP>0 then SKIP=SKIP-1; ev={}; lastt=t; return end
  if pend then
    k=k+1; local c,q,s=0,{},k
    for a=0,0x7ff do if mem:read_u8(0x4000+a)~=pend:byte(68+a+1) then c=c+1; if #q<8 then q[#q+1]=string.format("%04X:%02X/%02X",0x4000+a,mem:read_u8(0x4000+a),pend:byte(68+a+1)) end end end
    for a=0xc00,0xfef do if mem:read_u8(0x4000+a)~=pend:byte(68+a+1) then c=c+1; if #q<8 then q[#q+1]=string.format("%04X:%02X/%02X",0x4000+a,mem:read_u8(0x4000+a),pend:byte(68+a+1)) end end end
    if c>0 then bad=bad+1; if first<0 then first=k end; if bad<=12 then P("frame %d: %d bytes differ (MAME/ours) %s",k,c,table.concat(q," ")) end end
    local ne=string.unpack("<I2",pend,3); if ne~=#ev then evbad=evbad+1; if evbad<9 then P("frame %d: %d timed writes in MAME, %d ours",k,#ev,ne) end end
    for i=1,math.min(ne,#ev,16) do local v=string.unpack("<I4",pend,5+4*(i-1)); local kind=(v>=0x80000000) and 1 or 0; local d=math.floor(ev[i][2]-lastt-(v&0xffff)+0.5); local key=kind..":"..d; hist[key]=(hist[key] or 0)+1; 
      if not (d==10 or d==4) then EE=(EE or 0)+1; if EE<=30 then P("  odd: frame %d event %d kind %d ours %d diff %d (score task B side %s)",k,i,kind,v&0xffff,d,"") end end
      if ev[i][1]~=kind then hist["order"]=(hist["order"] or 0)+1 end end
  end
  if PK then for _,p in ipairs(PK) do if p[1]==k then mem:write_u8(p[2],p[3]) end end end
  local sc=string.format('%02X%02X%02X',mem:read_u8(0x4e82),mem:read_u8(0x4e81),mem:read_u8(0x4e80)); if os.getenv('PMSCORE') and sc~=LS then P('frame %d score %s lives %d level %d',k,sc,mem:read_u8(0x4e14),mem:read_u8(0x4e13)); LS=sc end
  ev={}; lastt=t; pend=f:read(REC)
  if not pend then P("DONE %s: %d frames compared, %d with a difference, first %d; score %02X%02X%02X level %d lives %d",name,k,bad,first,mem:read_u8(0x4e82),mem:read_u8(0x4e81),mem:read_u8(0x4e80),mem:read_u8(0x4e13),mem:read_u8(0x4e14)); local ks={}; for a in pairs(hist) do ks[#ks+1]=a end table.sort(ks,function(x,y) return hist[x]>hist[y] end); for i=1,math.min(#ks,14) do P("  time difference MAME-ours (kind:cycles) %s x %d",ks[i],hist[ks[i]]) end; P('  distinct %d',#ks); mac:exit(); return end
  a0=0xff-pend:byte(1); a1=0xff-pend:byte(2)
  end); if not ok then P("ERROR %s",tostring(e)); mac:exit() end end)
