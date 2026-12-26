// The bell of the Tyson fight as a record (memory, stack pointer, bank): local/tybell.rec is picture 59,978 of the published run, a real bell and not the one of the main search.
#pragma once
static int tybell(Nes&n,const char*fn){ FILE*f=fopen(fn,"rb"); static unsigned char z[2050]; if(!f||fread(z,1,2050,f)!=2050){ printf("no bell record %s\n",fn); exit(1); } fclose(f); memset(&n,0,sizeof n); memcpy(n.ram,z,2048); n.s=z[2048]; n.prg=z[2049]; n.p=36; if(n.ram[1]!=13||n.ram[0]!=1||n.ram[4]!=0xFF){ printf("not a Tyson bell: fight %d\n",n.ram[1]); exit(1); } return 0; }
