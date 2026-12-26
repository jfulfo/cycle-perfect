# legal.py ROM OUT LISTING : legal instruction starts of Contra (USA) from the labelled listing (source order + label addresses)
import re,sys
S=sys.argv[3].rstrip('/')+'/'; rom=open(sys.argv[1],'rb').read()[16:]
LEN={}
for op in range(256):
    lo=op&0x1f
    if op==0x20:L=3
    elif op in(0x40,0x60,0):L=1
    elif lo in(8,0xa,0x18,0x1a,0x12,2):L=2 if op in(0xa2,0x82,0xc2,0xe2) else 1
    elif lo in(0xc,0xd,0xe,0xf,0x19,0x1b,0x1c,0x1d,0x1e,0x1f):L=3
    else:L=2
    LEN[op]=L
MN=set('adc and asl bcc bcs beq bit bmi bne bpl brk bvc bvs clc cld cli clv cmp cpx cpy dec dex dey eor inc inx iny jmp jsr lda ldx ldy lsr nop ora pha php pla plp rol ror rti rts sbc sec sed sei sta stx sty tax tay tsx txa txs tya'.split())
legal=bytearray(0x20000); labels={}
for b in range(8):
    for l in open(S+f'docs/debugging/fceux_namelists/contra/contra.nes.{b}.nl'):
        m=re.match(r'\$([0-9A-F]{4})#([^#]+)#',l)
        if m: labels[(b,m[2])]=int(m[1],16)
miss=0;n=0
for b in range(8):
    skip=[];pc=None
    for ln,l in enumerate(open(S+f'src/bank{b}.asm'),1):
        t=l.split(';')[0].strip()
        if not t: continue
        if t.startswith('.ifdef'): skip.append(True);continue
        if t.startswith('.ifndef'): skip.append(False);continue
        if t.startswith('.else'): skip[-1]=not skip[-1];continue
        if t.startswith('.endif'): skip.pop();continue
        if any(skip): continue
        m=re.match(r'^(@?\w+):\s*(.*)$',t)
        if m:
            k=(b,m[1])
            if k in labels:
                if pc is not None and pc!=labels[k]: miss+=1; print('mismatch',b,ln,m[1],hex(pc),hex(labels[k]))
                pc=labels[k]
            t=m[2].strip()
            if not t: continue
        w=t.split()[0].lower()
        if w in MN:
            if pc is None: continue
            o=b*0x4000+(pc&0x3fff); legal[o]=1;n+=1; pc+=LEN[rom[o]]
        elif w.startswith('.'):
            pc=None if w not in('.addr','.byte','.word') else (pc+ (2 if w!='.byte' else 1)*(t.count(',')+1) if pc is not None else None)
open(sys.argv[2],'wb').write(legal); print(n,'starts',miss,'mismatches')
import json; json.dump({f'{b}:{v:04X}':k for (b,k),v in labels.items()},open('labels.json','w'))
