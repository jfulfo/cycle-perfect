"""Tables for the theorem about all starts (NesLean/Starts.lean).
usage: python3 tools/starts.py Name N0 H0 TAB1 TAB2 WALKDIR WA WB WC
TAB1: one line per state after 1 picture: "dot parity flag"; TAB2: one line per state after N0 + 1 pictures: "count dot parity flag kind";
WALKDIR: pDOT_PARITY_FLAG_KIND.bin, the buttons that lead from power-on to the movie's state at its picture H, one byte per picture.
Writes local/Name/walks.bin (packed like the movie) and Closed/Name/{Tables,StA..,StB..,StC..,StD,MainAll}.lean.  Can be run again.
dot = the last dot that is over, counted from line 0, dot 0; the model's position is dot + 1 (89,342 is 0)."""
import sys,os
name,n0,h0,t1,t2,wd,wa,wb,wc=sys.argv[1:10]; n0,h0,wa,wb,wc=map(int,(n0,h0,wa,wb,wc)); o=f'Closed/{name}'; a,b,k=list(map(int,open(f'local/{name}/meta.txt').read().split()))[:3]; n=(a+b+k-1)//k
num=lambda d,p,f:(d+1)%89342*4+p*2+f
R1=[num(*map(int,l.split())) for l in open(t1) if l.strip()]; L2=[tuple(map(int,l.split()))[1:] for l in open(t2) if l.strip()]; R2=[(num(d,p,f),q) for d,p,f,q in L2]
def pack(segs):
    vals=sorted({x for s in segs for x in s}); assert len(vals)<=32; codes=[]
    for s in segs:
        c=bytearray(); i=0
        while i<len(s):
            j=i
            while j<len(s) and s[j]==s[i] and j-i<263: j+=1
            m=j-i; v=vals.index(s[i])<<3
            if m>=8: c+=bytes([v|7,m-8])
            else: c.append(v|(m-1))
            i=j
        codes.append(bytes(c))
    pos=32+4*(len(segs)+1); head=bytes(vals)+bytes(32-len(vals)); off=b''
    for c in codes: off+=pos.to_bytes(4,'little'); pos+=len(c)
    return head+off+pos.to_bytes(4,'little')+b''.join(codes)
walks=[]
for d,p,f,q in L2:
    w=open(f'{wd}/p{d}_{p}_{f}_{q}.bin','rb').read(); assert w[:n0+1]==bytes(n0+1),'a walk must begin without buttons'; walks.append(w[n0+1:])
movie=open(f'{wd}/movie_285_{h0}.bin','rb').read(); assert len(movie)==h0-285  # the movie's own buttons from the title screen to picture H0
open(f'local/{name}/walks.bin','wb').write(pack([w+movie for w in walks]))
NA=-(-89342*4//wa); NB=-(-len(R1)//wb); NC=-(-len(R2)//wc)
def w(f,s): open(f'{o}/{f}.lean','w').write('-- Made by tools/starts.py.\n'+s)
w('Tables',f'''import Closed.{name}.Data
import NesLean.Starts
namespace NES.{name}
/-- one start for each state that is left after 1 picture: 4 x position + 2 x parity + flag -/
def starts1 : Array Nat := #{R1}
/-- one start for each state that is left after {n0+1} pictures, with the place of the first byte that differs from the mark -/
def starts2 : Array (Nat × Nat) := #[{', '.join(f'({x}, {y})' for x,y in R2)}]
def walks : ByteArray := ofHex (file_hex% "local/{name}/walks.bin")
end NES.{name}
''')
def part(p,f,stmt): w(f,f'import Closed.{name}.Tables\nnamespace NES.{name}\ntheorem {f[0].lower()+f[1:]} : {stmt} = true := by native_decide\nend NES.{name}\n')
A=f'data.checkA {n0} starts1 starts2 {wa}'; B=f'data.checkB {n0} starts1 starts2 {wb}'; C=f'data.checkC {n0} {h0} starts2 (segBytes walks) {wc}'
for p in range(NA): part(p,f'StA{p:02}',f'{A} {p}')
for p in range(NB): part(p,f'StB{p:02}',f'{B} {p}')
for p in range(NC): part(p,f'StC{p:02}',f'{C} {p}')
part(0,'StD',f'data.checkD {h0}')
for p in range(n): w(f'Any{p:02}',f'import Closed.{name}.Data\nimport NesLean.Fill\nnamespace NES.{name}\ntheorem any{p:02} : data.partm 1 {p} = true := by native_decide\nend NES.{name}\n')
fs=[f'StA{p:02}' for p in range(NA)]+[f'StB{p:02}' for p in range(NB)]+[f'StC{p:02}' for p in range(NC)]+['StD']+[f'Any{p:02}' for p in range(n)]
def allp(nm,N,stmt,pre): return f'theorem {nm} : ∀ p, p < {N} → {stmt} p = true\n'+''.join(f'  | {p}, _ => {pre}{p:02}\n' for p in range(N))+f'  | p + {N}, h => absurd h (by omega)\n'
w('MainAll',''.join(f'import Closed.{name}.{f}\n' for f in fs)+f'namespace NES.{name}\n'+allp('allA',NA,A,'stA')+allp('allB',NB,B,'stB')+allp('allC',NC,C,'stC')+allp('anys',n,'data.partm 1','any')+f'''
set_option maxRecDepth 100000 in -- for `decide` on the sizes of the tables, no other effect
/-- **NES Tetris can be played for ever from every power-on position.**  Put the picture anywhere (89,342 dots), take either parity of the
processor's cycles and either value of the blank flag, and any 2048 bytes of RAM, unless $750 to $754 all hold the mark by which the game knows a warm
start.  Then there is an input for controller 1 (one byte of buttons per picture, for ever) with which nothing happens that the model leaves out, the game is in
play from some moment on, rows are completed again and again, and every picture is reached.  The input depends on the start. -/
theorem forever_all : ∀ ram : ByteArray, ram.size = 2048 → (∃ i, i < 5 ∧ ram.get! (0x750 + i) ≠ warm i) →
    ∀ pos par vbl : Nat, pos < 89342 → par < 2 → vbl < 2 →
      ∃ u : Nat → UInt8, Good (nes.run u (Machine.powerAt data.rom ram data.rule pos.toUInt32 par.toUInt8 vbl.toUInt8, 0)) :=
  data.forever_all (by decide) (by decide) (by decide) {n} (by decide) anys {n0} {h0} starts1 starts2 (segBytes walks) {wa} {wb} {wc} {NA} {NB} {NC}
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) allA allB allC stD
#print axioms forever_all
end NES.{name}
''')
print(len(R1),'states after 1 picture,',len(R2),'after',n0+1,';',NA,NB,NC,'parts A B C and',n,'parts of the movie')
