// input lists: bits 0-3 the stick, bit 4: the game stood still in this frame (pause after an eaten ghost)
// what the kernel and the host program share
enum { LEN=3072, ISL=64, SN=128, NS=LEN/SN };                                // a state is kept every SN frames of a play
enum { PLAIN=0, TEXT=1, DOT70=2, DOT170=3, AIM=4, FORM=5 };   // AIM: from a root (ghosts in step from input r0 on) to an event in exactly frame tf
struct Map { u8 fr[64*64]; u8 en[4][3][64*64]; int nen[4]; u8 cr[64*64]; };                 // steps to the fruit; to energizer e with entrance 0 or 1 closed, or (2) all open; cr: to the nearest four-way crossing
struct Meta { int fit,n,fr,ff,ways,mv,pm,wall,t4,dots,flags,ne,cut,pen,T,sn,le,f70; };
struct Snap { S s; int ff,fr,t4,tp,pop,ne,pts,le,f70; };                           // state at frame k*SN with the running values of play1; Meta.sn: these are filled in        // n: inputs up to the last energizer; fr: frame of the text's erase, ff: frame that ate the fruit; flags: 1 event, 2 text in that frame, 4 fruit appears in that frame, 8 upper energizer, 16 on the 0.1-second tick, 32/64 fruit timer can run out, fruit eaten/on the screen; cut: first changed input
enum { NTILE=320 }; struct Dist { short id[64*64]; u8 d[NTILE*NTILE]; }; struct Rootout { int n,lev,ne,eaten,pool,q; }; enum { NPOOL=4096 }; // pool: which state just after an energizer the play started from (-1: level start); q: how far the ghosts were at the energizer (kind energizer state), -1 for a root
 // walking distances between all tiles of the maze; a root found by kroots.cu
struct Isl { int lev,mode,fresh,ne,r0,tf,d70,ban[3],shut; };                                       // ne: which energizer of the level is meant for the event
struct Wt { int way[4][4]; int mv,pm,wall,text,dot7,base,up,goal; };         // estimate of T, fitted by the host program to values from the emulator
// How good is an event? t: T from the card without any bonus of the game's clock; tick: the frame falls on the 0.1-second tick (n mod 6 = 0).
// On a tick the clock adds 52 to 466 cycles, depending on how many digits roll over; which one it is gets chosen by waiting before the coin (measured with poked clocks).
// Result: 50681 minus the distance to the nearest target range. The stick of the last frame takes 0, 30, 604 or 716 cycles off, hence the ranges past the frame's end.
INL int winpen(int kind,int f70,int f,int dots){ if(kind!=3) return 0; if(f70<0) return 700+(dots<70?60*(70-dots):0); int a=f-f70,o=a<541?541-a:a>600?a-600:0; if(o>60) o=60; return 25*o; } // Isl.d70==3: the energizer frame must be 541-600 frames after dot 70
INL int dotpen(int dots,int kind){ if(!kind||kind==3) return 0; int q=kind==1?(dots<70?70-dots:dots-70):dots<81?81-dots:dots>100?dots-100:0; return (kind==1?100:40)*q; } // Isl.d70: 1 exactly the 70th dot, 2: dots 81-100 (first energizer)
// which four-way crossing (3 bits, 1-6, from bit 8 on) and direction (2 bits, from bit 20 on) each ghost chooses at; goes above the ways in Meta.ways, never into a score
INL int crossid(int l,int h){ return 1+(l==0x2f?1:l==0x35?2:0)+(h==0x35?3:0); }
// Isl.ban: up to three known complete sets (Meta.ways>>8): 400 off for each ghost that uses its known crossing and direction of approach, so that a group finds another set
// Isl.shut: 0, or 1 + the direction in which Pac-Man must NOT enter the energizer (1 down, 0 right, 2 left, 3 up); shutv: number of the closed entrance in Map.en
INL int shutv(int shut){ return shut==2?1:0; }
INL int banpen(int w,const int*ban){ int b=0; w>>=8; for(int k=0;k<3;k++) if(ban[k]&&(ban[k]>>20&3)==(w>>20&3)){ int c=0; for(int n=0;n<4;n++) if((ban[k]>>3*n&7)&&(ban[k]>>3*n&7)==(w>>3*n&7)&&(ban[k]>>(12+2*n)&3)==(w>>(12+2*n)&3)) c++; if(c>b) b=c; } return 400*b; }
INL int missing(int w){ return 10-(w&3)-(w>>2&3)-(w>>4&3)-(w>>6&3); } // 0: ways 3,3,3,1 at an event; FORM: Isl.tf is the wanted n mod 240
INL int cdist(int n,int c){ int x=(n%240-c+240)%240; return x>120?240-x:x; }
INL int rdist(int t,int a,int b){ return t<a?a-t:t>b?t-b:0; }
INL int rng3(int t){ int a=rdist(t,50670,50752),b=rdist(t,51275,51330),c=rdist(t,51387,51438); if(b<a) a=b; if(c<a) a=c; return a; }
// kind: bit 0 on the tick, bit 1 (fruit eaten) or 2 (fruit on the screen): also 541-600 frames after dot 70, where the fruit's timer can run out in this frame (sizes measured)
// the last bonus means a wait of 10 hours before the coin: allowed, but worse the farther 1 hour is, so that the search goes on towards it (a fixed 30 made it flat)
INL int foldt(int t,int kind){ int d; if(!(kind&1)) d=rng3(t); else { const int a[7]={52,138,190,276,328,414,466},b[5]={450,502,588,640,726}; d=rng3(t+a[0]); for(int i=1;i<7;i++){ int e=rng3(t+a[i]); if(i==6) e+=10+rng3(t+a[5])/2; if(e<d) d=e; } if(kind&6) for(int i=0;i<5;i++){ int e=rng3(t+b[i]-((kind&4)?152:0)); if(e<d) d=e; } } return 50681-d; }
