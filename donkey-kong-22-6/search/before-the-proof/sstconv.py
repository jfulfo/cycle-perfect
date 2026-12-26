import json,sys
K=["pc","sp","a","b","c","d","e","f","h","l","i","r","ei","wz","ix","iy","af_","bc_","de_","hl_","im","q","iff1","iff2"]
for f in sys.argv[1:]:
    out=[]
    for t in json.load(open(f)):
        i,e=t["initial"],t["final"]
        l=[t["name"].replace(" ","_")]+[i[k] for k in K]+[len(i["ram"])]+[x for r in i["ram"] for x in r]
        p=t.get("ports")
        l+= [1,p[0][0],p[0][1],1 if p[0][2]=="w" else 0] if p else [0]
        l+=[len(t["cycles"])]+[e[k] for k in K]+[len(e["ram"])]+[x for r in e["ram"] for x in r]
        out.append(" ".join(map(str,l)))
    print("\n".join(out))
