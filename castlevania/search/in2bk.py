# in2bk.py OUT.bk2 FILE.in2 MOVIE.bk2 [blank] : two-pad play -> movie from power-on (4:34 movie of eien86, sharkface, Challenger to the base frame, then our buttons)
import struct,sys,zipfile
def conv(name,path,mov,blank=300,extra=()):
    d=open(path,'rb').read(); base,lock,n=struct.unpack('<iii',d[:12]); s=[(d[12+2*i],d[13+2*i]) for i in range(n)]+list(extra)
    build(name,base,s,blank,mov)
    hit=base+lock-13; print(name,'base',base,'crash frame about',hit,'end of buttons',base+len(s)); return base,s
def build(name,base,s,blank,mov):
    z=zipfile.ZipFile(mov); o=zipfile.ZipFile(name,'w',zipfile.ZIP_DEFLATED); f=lambda b:''.join(c if b&m else '.' for c,m in zip('UDLRSsBA',(8,4,2,1,0x10,0x20,0x40,0x80)))
    for n in z.namelist():
        t=z.read(n)
        if n=='Input Log.txt':
            L=[l for l in t.decode('utf-8-sig').splitlines() if l.startswith('|')][:base]; k='P1 Up|P1 Down|P1 Left|P1 Right|P1 Start|P1 Select|P1 B|P1 A|'
            t=('\r\n'.join(['[Input]','LogKey:#Power|Reset|#'+k+'#'+k.replace('P1','P2')]+[l+'........|' for l in L]+['|..|%s|%s|'%(f(x),f(y)) for x,y in list(s)+[(0,0)]*blank]+['[/Input]'])+'\r\n').encode()
        if n=='SyncSettings.json': t=t.replace(b'"NesRightPort":"UnpluggedNES"',b'"NesRightPort":"ControllerNES"')
        if n=='Header.txt': t=t.replace(b'Challenger',b'Challenger (to frame %d), then our own buttons'%base)
        o.writestr(n,t)
    o.close()
if __name__=='__main__': conv(sys.argv[1],sys.argv[2],sys.argv[3],int(sys.argv[4]) if len(sys.argv)>4 else 300)
