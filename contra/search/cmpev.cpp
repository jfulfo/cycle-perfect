// cmpev contra.nes file.ev bhrecord shift [show] : our RAM per frame against the BizHawk record (env FS, DMAP, DPAR, NLAT, DREL, DLOAD)
#include "common.hpp"
int main(int c,char**v){ if(!load_rom(v[1])) return 1; 
 memset(LEGAL,1,sizeof LEGAL); auto in=loadev(v[2]); int sh=atoi(v[4]),show=c>5?atoi(v[5]):8; vector<u8> bh; FILE*f=fopen(v[3],"rb"); static u8 b[1<<20]; size_t k; while((k=fread(b,1,sizeof b,f))>0) bh.insert(bh.end(),b,b+k); int RN=bh.size()/2056;
 static Nes n; boot(n); long long le=0,d0=1<<30; int bad=0,fb=0,nd=0; int stk=0,only34=0,last34=0;
 for(int i=1;i<=(int)in.size();i++){ frame(n,in[i-1]); if(endcyc>=0) le=endcyc; int j=i+sh; if(j>RN) break; if(j<1) continue; u8*r=&bh[(j-1)*2056]; long long ed=r[4]|r[5]<<8|r[6]<<16|(long long)r[7]<<24; long long d=le-ed; int m=0; for(int q=0;q<2048;q++) if(!(q>=0x180&&q<0x200)&&r[8+q]!=n.ram[q]) m++; for(int q=0x180;q<0x200;q++) if(r[8+q]!=n.ram[q]) stk++;
  if(m==1&&r[8+0x34]!=n.ram[0x34]){ m=0; only34++; } else if(m==0) last34=i;
  if(m&&!fb) printf("before the first difference: $34 last equal in frame %d\n",last34);
  if(m){ bad++; if(!fb&&i>10) fb=i; if(bad<=show){ printf("frame %d: %d differ:",i,m); int z=0; for(int q=0;q<2048&&z<14;q++) if(!(q>=0x180&&q<0x200)&&r[8+q]!=n.ram[q]){ printf(" %03X:%02X/%02X",q,n.ram[q],r[8+q]); z++; } printf(" end-of-work diff %lld\n",d); } } else if(d!=d0){ if(nd++<12) printf("frame %d same, end-of-work cycle diff %lld\n",i,d); d0=d; } }
 printf("$34 last equal in frame %d; only $34 (sampling moment) %d; first bad %d, bad %d of %zu, stack bytes differing %d, cycle-diff changes %d\n",last34,only34,fb,bad,in.size(),stk,nd); }
