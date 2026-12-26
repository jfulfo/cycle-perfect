// Plays a movie and writes the state every GSTEP pictures (guesses for pverify). Goes on from the last state already in OUT up to END; start with a new OUT if the inputs before it have changed.
// usage: states ROM in.bin OUT END [align fill brq par vbl]
#include "guess.hpp"
#ifdef FAST // -DFAST -I build: with the fast core (src/fast.hpp)
#include "fast.hpp"
#define PLAY(n,b) fast_frame(n,b)
#else
#define PLAY(n,b) (n).frame_run(b)
#endif
int main(int c,char**v){ if(c<5||!load_rom(v[1])) return 1; FILE*f=fopen(v[2],"rb"); long E=atol(v[4]); int al=c>5?atoi(v[5]):0,fill=c>6?atoi(v[6]):0,vb=c>9?atoi(v[9]):0; Nes::brq=c>7?atoi(v[7]):0; Nes::parx=c>8?atoi(v[8]):0;
  static Nes n; n.power(fill,al); n.vbl=vb; long k=vb; { auto g=guesses(v[3],vb,E+1); if(!g.empty()){ k=g.back().k; memcpy((void*)&n,g.back().n,sizeof n); printf("goes on from picture %ld\n",k); } } GuessOut o; if(!f||!o.open(v[3])) return 1; fseek(f,k,SEEK_SET); int b;
  while(k<E&&(b=fgetc(f))!=EOF){ PLAY(n,b); n.viol=0; k++; o.put(k,n); } printf("%ld pictures\n",k); }
