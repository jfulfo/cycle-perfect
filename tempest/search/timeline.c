// analysis of a finished recording in our own engine (reads memory; not part of the recording)
#include "core.h"
#include "load.h"
int main(int ac,char**av){ load_all(getenv("ROMDIR")?getenv("ROMDIR"):"local"); int n; u8*m=load_movie(av[1],&n); static S s; power_on(&s);
 int fl=-1,st=-1,wv=-1,lv=-1,sp=-1,h=0; static const u8 T[9]={0xa7,0x40,0xa5,0x4c,0x65,0x51,0x95,0x6e,0x60}; int ok=0,big=0;
 for(int i=0;i<n;i++){ s.in_b=m[2*i]; s.in_k=m[2*i+1]; run(&s); u8*r=s.ram; int f=(r[0x455]?1:0)|(r[0x11b]?2:0); int sc=(r[0x42]>>4)*100000+(r[0x42]&15)*10000+(r[0x41]>>4)*1000+(r[0x41]&15)*100+(r[0x40]>>4)*10+(r[0x40]&15); int k=0; for(int j=0;j<9;j++) if(r[0x3b3+j]==T[j]) k++;
  if(f!=fl||r[1]!=st||r[0x46]!=wv||r[0x48]!=lv||k!=ok||(sc>=180000&&!big)){ if(i<46700) printf("f%d flag %d state %02X demo/play %02X wavebyte %d lives %d score %d heights %d\n",i+1,f,r[1],r[5],r[0x46],r[0x48],sc,k); fl=f; st=r[1]; wv=r[0x46]; lv=r[0x48]; ok=k; if(sc>=180000) big=1; } }
 printf("end pc %04X dead %d\n",s.pc,s.dead); }
