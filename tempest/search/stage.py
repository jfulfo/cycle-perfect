from asm import *
# loader, placed by stage 1 (address = $6E + score digits); $80,$81,$88,$90,$91 are zeroed by the game before each display call
E0,_=asm(" STY $53",0x8e)                       # entry, then BRK at $90 (skips $91)
LA,_=asm("l: ASL $4E\n BCC l\n BCS $9E",0x92)   # wait for a fire press (bit 4 shifted out: once per press)
LC,_=asm(" INY\n LDA $50\n STA $0054,Y\n STY $53\n BCS $82",0x9e)
LB,_=asm(" .BYTE $AD,$56,$00\n BCS $92",0x82)   # AD -> 4C at the end: JMP $0056
LOAD={0x8e+i:b for i,b in enumerate(E0)}; LOAD.update({0x92+i:b for i,b in enumerate(LA)}); LOAD.update({0x9e+i:b for i,b in enumerate(LC)}); LOAD.update({0x82+i:b for i,b in enumerate(LB)})
def fast(start):   # runs at $56, loads start..page end, one byte per video frame, raw EOR low address
    s,_=asm("""l: LDA $07
w: CMP $07
 BEQ w
 LDA $4C
 ASL
 EOR $52
 AND #$F0
 EOR $52
 CMP $55
 STA $55
 BNE l
 CMP $54
 BEQ l
 STA $54
 EOR p+1
p: STA %d
 LSR $53
 INC p+1
 BNE l
 JMP %d"""%(start-2,start),0x56)
    return s
if __name__=="__main__":
    for a in sorted(LOAD): print("%02X:%02X digits %02d"%(a,LOAD[a],0) if 0 else "%02X:%02X"%(a,LOAD[a]),end=" ")
    f=fast(0x500); print(len(f))
