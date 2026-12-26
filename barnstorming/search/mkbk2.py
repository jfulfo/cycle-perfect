# input listing -> BizHawk .bk2 (and its bare Input Log). Difficulty switches become edge toggles.
import sys,zipfile
src,dst,note=sys.argv[1:4]
rows=[l.split() for l in open(src) if not l.startswith('#')]
log=['[Input]','LogKey:#Reset|Select|Power|Toggle Left Difficulty|Toggle Right Difficulty|#P1 Up|P1 Down|P1 Left|P1 Right|P1 Button|#P2 Up|P2 Down|P2 Left|P2 Right|P2 Button|']
la=ra=False; pl=pr=False
for i,s in rows:
    s='' if s=='.' else s
    tl=('A' in s)!=la; tr=('r' in s)!=ra
    assert not(tl and pl) and not(tr and pr),"toggle needs a release frame"
    la^=tl; ra^=tr; pl,pr=tl,tr
    c=lambda b,ch: ch if b else '.'
    log.append('|'+c('R' in s,'r')+'..'+c(tl,'l')+c(tr,'r')+'|'+c('U' in s,'U')+c('D' in s,'D')+'..'+c('B' in s,'B')+'|.....|')
log.append('[/Input]')
hdr="MovieVersion BizHawk v2.0\nrerecordCount 0\nAuthor AI search (Claude), not for submission\nemuVersion Version 2.8\nPlatform A26\nGameName Barnstorming (1982) (Activision) [!]\nSHA1 372663097B419CED64F44EF743FE8D0AF4317F46\nBoardName m4K\nCore Atari2600Hawk\n"
sync='{"o":{"$type":"BizHawk.Emulation.Cores.Atari.Atari2600.Atari2600+A2600SyncSettings, BizHawk.Emulation.Cores","Port1":1,"Port2":1,"BW":false,"LeftDifficulty":true,"RightDifficulty":true,"FastScBios":false}}'
t='\r\n'.join(log)+'\r\n'
open(dst+'.input','w',newline='').write(t)
with zipfile.ZipFile(dst+'.bk2','w',zipfile.ZIP_DEFLATED) as z:
    for n,d in(('Header.txt',hdr),('Comments.txt',note+'\r\n'),('Subtitles.txt','\r\n'),('SyncSettings.json',sync),('Input Log.txt',t)): z.writestr(n,d)
print(dst,len(rows),'frames')
