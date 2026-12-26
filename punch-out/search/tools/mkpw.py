#!/usr/bin/env python3
# input file (one byte per frame: A 80, B 40, Select 20, Start 10, Up 8, Down 4, Left 2, Right 1): power-on -> password -> Tyson
import sys
o=bytearray()
def w(n,b=0): o.extend([b]*n)
def press(b,on=2,off=2): w(on,b); w(off)
start=int(sys.argv[2]) if len(sys.argv)>2 else 700   # 330 to 450: the presses come too early and nothing is entered (tested 24 Dec)
w(start)
press(0x04)                      # Down: password
press(0x01)                      # shows the first digit
for d in "0073735963":
    d=int(d)
    for i in range(d if d<=5 else 10-d): press(0x01 if d<=5 else 0x02)
    press(0x80)
w(4); press(0x10,2,2)
w(int(sys.argv[3]) if len(sys.argv)>3 else 250); press(0x10,2,2)   # fight card: Start
open(sys.argv[1],'wb').write(o); print(len(o))
