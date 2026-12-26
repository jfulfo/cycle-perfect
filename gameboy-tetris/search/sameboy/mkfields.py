# lists the fields of SameBoy's save-state sections (top level of GB_gameboy_t, up to "unsaved") as a C table
import re,sys
s=open(sys.argv[1]).read(); s=s[s.index('GB_SECTION(core_state'):s.index('GB_SECTION(unsaved')]
s=re.sub(r'/\*.*?\*/','',s,flags=re.S); s=re.sub(r'//.*','',s)
out=[];depth=0
# drop nested braces' contents (unions/enums), keep declarators that follow them
flat='';
for ch in s:
    if ch=='{': depth+=1; continue
    if ch=='}': depth-=1; flat+=' ' if depth else ' int '; continue
    if depth==0: flat+=ch
for st in flat.split(';'):
    st=re.sub(r'GB_SECTION\(\w+,','',st); st=re.sub(r'GB_ENUM\(uint8_t,\s*int \)','int ',st); st=re.sub(r'GB_PADDING\(bool, (\w+)\)',r'',st)
    m=re.search(r'GB_UNIT\((\w+)\)',st)
    if m: out+= [m[1]+'_cycles',m[1]+'_state']; continue
    st=re.sub(r'\[[^\]]*\]','',st).replace(')',' ').strip()
    parts=st.split(',')
    if not parts[0].split() or len(parts[0].split())<2: continue
    out+=[parts[0].split()[-1].lstrip('*')]+[p.strip().lstrip('*') for p in parts[1:] if p.strip()]
extra=['af','bc','de','hl','sp','pc']
apu=open(sys.argv[2]).read(); i=apu.index('GB_apu_t')
seen=set()
for f in extra+out:
    if f and f!='int' and re.fullmatch(r'\w+',f) and f not in seen: seen.add(f); print('F(%s)'%f)
