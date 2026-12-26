#!/usr/bin/env python3
# input file -> BizHawk input log (for bk2). usage: tobk2.py IN OUTLOG
import sys
a=open(sys.argv[1],'rb').read(); o=['[Input]','LogKey:#Power|Reset|#P1 Up|P1 Down|P1 Left|P1 Right|P1 Start|P1 Select|P1 B|P1 A|']
for x in a: o.append('|..|'+''.join(c if x&m else '.' for c,m in (('U',8),('D',4),('L',2),('R',1),('S',16),('s',32),('B',64),('A',128)))+'|')
o.append('[/Input]'); open(sys.argv[2],'w',newline='\r\n').write('\n'.join(o)+'\n')
