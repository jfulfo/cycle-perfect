# clock frames at the knockdowns in a file of tools/bfs.cpp, by stars left. usage: kdt.py KEYLEN+1 file...
import sys,struct,collections
K=int(sys.argv[1])+4
for fn in sys.argv[2:]:
    d=open(fn,'rb').read(); C=collections.defaultdict(collections.Counter)
    for i in range(0,len(d)-K+1,K): C[d[i+4+90]][struct.unpack_from('<i',d,i)[0]]+=1   # 90 = place of $0342 in the key
    print(fn,'; '.join('%d stars left: %s'%(s,sorted(C[s].items())[:8]) for s in sorted(C)) or 'no knockdown')
