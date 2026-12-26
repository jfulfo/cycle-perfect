#include "board.h"
// free-running counters: pixels per line, lines per frame, state at VBLANK, from every power-on state
int main(){ long bad=0; int maxl=0; Board*B=new Board; for(int m=0;m<4;m++){ B->init(); B->delays(m,7); B->n[POR]=1; B->settle(); int cnt=0; i64 t0=0,p0=0; while(cnt<4){ long v=B->nVbl; B->step(); if(B->nVbl!=v){ i64 t=B->tVbl;
      printf("mode %d vblank %d: frame %.3f us = %.3f pixels, 3R %d 3S %d 1H %d 2H %d 2R %d 2S %d, last CPU clock rise %.1f ns before, pixel clock %.1f ns before, CPU clocks %ld\n",m,cnt,(t-t0)/1e6,(t-t0)/1e3/162.760416,B->st3R,B->st3S,B->n[H1],B->n[H2],B->st2R,B->st2S,(t-B->tPhiR)/1e3,(t-B->last[MHZ6])/1e3,B->phi-p0); t0=t; p0=B->phi; cnt++; } } }
  // all power-on states of the counters: does VBLANK always come with 1H = 2H = 0 and settle to 50,688 clocks?
  int n=0; for(int r=0;r<16;r++)for(int s=0;s<16;s++)for(int h=0;h<2;h++)for(int vr=0;vr<16;vr+=5)for(int vs=0;vs<16;vs+=3){ if((r*7+s+h+vr+vs)%5) continue; B->init(); B->k=0; B->now=0; B->nVbl=0; B->delays(2,++n); B->st3R=r;B->st3S=s;B->n[H1]=h;B->st2R=vr;B->st2S=vs;B->n[POR]=1; B->settle(); int c=0; long p0=0,v; while(c<3){ v=B->nVbl; B->step(); if(B->nVbl!=v){ c++; if(B->n[H1]||B->n[H2]){ bad++; } if(c==3&&B->phi-p0!=50688) maxl++; p0=B->phi; } } }
  printf("power-on states tried %d: VBLANK with 1H or 2H high %ld times, third frame not 50688 clocks: %d\n",n,bad,maxl); }
