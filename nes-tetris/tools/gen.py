"""Writes the Lean files that put a packed movie (tools/pack.cpp) into a theorem.
usage: python3 tools/gen.py local/NAME Name SHA1_OF_PRG     makes Closed/Name/*.lean, namespace NES.Name"""
import sys,os,re,hashlib
d,name,sha=sys.argv[1:4]; a,b,k,fill,al,rule,par,vbl=(list(map(int,open(d+'/meta.txt').read().split()))+[0,0])[:8]; n=(a+b+k-1)//k
o=f'Closed/{name}'; os.makedirs(o,exist_ok=True); H='-- Made by tools/gen.py. Reads the files in %s, which contain ROM data: never commit them or .lake.\n'%d
def w(f,s): # lake does not notice a change in a file that is read during elaboration, so its hash goes into the source
    r=''.join(f'-- sha256 {hashlib.sha256(open(p,"rb").read()).hexdigest()} {p}\n' for p in re.findall('file_hex% "([^"]*)"',s)); open(f'{o}/{f}.lean','w').write(H+r+s)
for p in range(n): w(f'Inp{p:02}',f'import NesLean.Pack\nnamespace NES.{name}\ndef inp{p:02} : ByteArray := ofHex (file_hex% "{d}/inp{p:02}.bin")\nend NES.{name}\n')
w('Data','import NesLean.Pack\nimport NesLean.Sha1\n'+''.join(f'import Closed.{name}.Inp{p:02}\n' for p in range(n))+f'''namespace NES.{name}
def rom : ByteArray := ofHex (file_hex% "{d}/prg.bin")
def snaps : ByteArray := ofHex (file_hex% "{d}/snaps.bin")
def file : Nat → ByteArray
'''+''.join(f'  | {p} => inp{p:02}\n' for p in range(n))+f'''  | _ => .empty
def data : Data := {{ rom, fill := {fill}, rule := {rule}, align := {al}, par := {par}, vbl := {vbl}, snaps, a := {a}, b := {b}, k := {k}, file }}
end NES.{name}
''')
for p in range(n): w(f'Part{p:02}',f'import Closed.{name}.Data\nnamespace NES.{name}\ntheorem part{p:02} : data.part {p} = true := by native_decide\nend NES.{name}\n')
w('Main',''.join(f'import Closed.{name}.Part{p:02}\n' for p in range(n))+f'''namespace NES.{name}
/-- the program is the 32 KB of the cartridge -/
theorem rom_sha1 : sha1 rom = "{sha}" := by native_decide

theorem parts : ∀ p, p < {n} → data.part p = true
'''+''.join(f'  | {p}, _ => part{p:02}\n' for p in range(n))+f'''  | p + {n}, h => absurd h (by omega)

/-- **NES Tetris can be played for ever** (on the machine of NesLean/Machine.lean; the meaning of the bytes: SPEC.md) -/
theorem forever : ∃ u : Nat → UInt8, let c := nes.run u (Machine.powerOn rom ⟨Array.replicate 2048 {fill}⟩ {rule} {al} {par} {vbl}, 0)
    (∀ n, 0 < n → (c n).1.bus.fault = 0) ∧
    (∃ N, ∀ n, N ≤ n → (c n).1.bus.ram.get! 0xC0 = 4 ∧ (c n).1.bus.ram.get! 0x68 ≠ 10) ∧
    (∀ N, ∃ n, N ≤ n ∧ (c n).1.bus.ram.get! 0x56 ≠ 0) ∧
    (∀ F, ∃ n, F ≤ (c n).2) :=
  data.forever (by decide) (by decide) (by decide) {n} (by decide) parts
#print axioms rom_sha1
#print axioms forever
end NES.{name}
''')
# Lake builds this theorem again whenever a .bin file in the data folder changes: they are inputs of the library
t=open('lakefile.toml').read()
if f'name = "Closed.{name}"' not in t:
    open('lakefile.toml','a').write(f'''
[[input_dir]]
name = "data{name}"
path = "{d}"
filter = {{ extension = ["bin"] }}

[[lean_lib]]
name = "Closed.{name}"
globs = ["Closed.{name}.+"]
needs = ["data{name}"]
''')
print(n,'parts')
