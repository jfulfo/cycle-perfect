// cmp.c - SameBoy and gb-sim each run the movie on their own; compare every divider read (the game's only random source),
// every VBlank dispatch and, each frame, the falling/next pieces and score. Prints first differences and totals.
#include "Core/gb.h"
#include "gb.h"
#include <stdio.h>
#include <stdlib.h>
static uint32_t px[65536]; static uint32_t rgb(GB_gameboy_t *g, uint8_t r, uint8_t gg, uint8_t b){ return 0; } static void vb(GB_gameboy_t *g, GB_vblank_type_t t){}
static GB_gameboy_t g; static GB s; static int rd; static uint8_t rv; static uint16_t rpc;
static uint8_t rcb(GB_gameboy_t*q,uint16_t a,uint8_t d){ if(a==0xFF04){rd=1;rv=d;rpc=q->pc;} return d; }
typedef struct{ uint64_t t; uint16_t d,pc; }Ev; static Ev qa[4096],qb[4096],va[4096],vb_[4096]; static uint64_t na,nb,ca,ma,mb;
int main(int c,char**v){ static uint8_t rom[32768],m[4000000]; FILE*f=fopen(v[1],"rb");fread(rom,1,32768,f);fclose(f); f=fopen(v[2],"rb");size_t mn=fread(m,1,sizeof m,f);fclose(f); int W=m[6]|m[7]<<8; uint8_t*in=m+32+36*W; uint64_t N=mn-32-36*W; if(c>4&&(uint64_t)atoll(v[4])<N)N=atoll(v[4]);
  GB_init(&g,GB_MODEL_DMG_B); GB_set_pixels_output(&g,px); GB_set_rgb_encode_callback(&g,rgb); GB_set_vblank_callback(&g,vb); GB_set_emulate_joypad_bouncing(&g,0); GB_set_turbo_mode(&g,1,1); GB_set_rendering_disabled(&g,1); GB_set_read_memory_callback(&g,rcb);
  GB_load_boot_rom(&g,v[3]); GB_load_rom_from_buffer(&g,rom,32768); while(!(g.boot_rom_finished&&g.pc==0x100))GB_run(&g); gb_reset(&s,rom); rd=0; s.div_reads=0;
  uint64_t t=0; long hist[41]={0},vh[41]={0}; uint64_t vdiff=0,ldiff=0,pd=0,rdt=0,rmd=0; int far=0; uint64_t vc=0,cv=0;
  for(uint64_t fr=0;fr<N;fr++){ GB_set_key_mask(&g,in[fr]); gb_set_joy(&s,in[fr]);
    while(t<(fr+1)*2*70224){ uint64_t t0=t; t+=GB_run(&g); if(rd){ qa[na++&4095]=(Ev){t0/2,g.div_counter,rpc}; qa[(na-1)&4095].d=rv; rd=0; } if(g.pc==0x40) va[ma++&4095].t=t/2; }
    while(s.t<(fr+1)*70224ull){ uint64_t t0=s.t; uint32_t k=s.div_reads; gb_step(&s); if(s.div_reads!=k){ qb[nb&4095]=(Ev){t0,s.div_read_d16[k&7],s.div_read_pc[k&7]}; nb++; } if(s.pc==0x40) vb_[mb++&4095].t=s.t; }
    while(ca<na&&ca<nb){ Ev a=qa[ca&4095],b=qb[ca&4095]; long d=(long)(a.t-b.t); if(d<-80||d>80)far++; else hist[d/4+20]++; if(d)ldiff++; if(a.d!=b.d>>8){ if(vdiff++<5)printf("divider read %llu differs, frame %llu: SameBoy t=%llu value %02X, gb-sim t=%llu value %02X (pc %04X)\n",(unsigned long long)ca,(unsigned long long)fr,(unsigned long long)a.t,a.d,(unsigned long long)b.t,b.d>>8,b.pc); } ca++; }
    while(cv<ma&&cv<mb){ long d=(long)(va[cv&4095].t-vb_[cv&4095].t); if(d>=-80&&d<=80)vh[d/4+20]++; cv++; }
    static const uint16_t ad[]={0xC203,0xC213,0xFFAE,0xFFE1,0xFF9E,0xFF9F,0xC0A0,0xC0A1,0xC0A2}; int x=0; for(int i=0;i<9;i++){ uint16_t a=ad[i]; uint8_t q=a>=0xFF80?g.hram[a-0xFF80]:g.ram[a&0x1FFF]; if(q!=gb_peek(&s,a))x|=1<<i; }
    if(x&&pd++<5)printf("frame %llu: pieces/score/state differ, mask %03X\n",(unsigned long long)fr,x);
    int y=0; for(int i=0;i<0x2000;i++)y+=g.ram[i]!=s.wram[i]; for(int i=0;i<0x7F;i++)y+=g.hram[i]!=s.hram[i]; if(y&&fr>1000){ if(rmd++<3)printf("frame %llu: %d RAM bytes differ at the frame boundary\n",(unsigned long long)fr,y);} rdt=y; }
  printf("%llu frames. divider reads: SameBoy %llu, gb-sim %llu; values differing %llu; read at a different clock %llu; far %d\n clock offset SameBoy-gb-sim:",(unsigned long long)N,(unsigned long long)na,(unsigned long long)nb,(unsigned long long)vdiff,(unsigned long long)ldiff,far);
  for(int i=0;i<41;i++)if(hist[i])printf(" %+d:%ld",(i-20)*4,hist[i]); printf("\ninterrupt (vector 0040) entry offset:"); for(int i=0;i<41;i++)if(vh[i])printf(" %+d:%ld",(i-20)*4,vh[i]); printf("\nentries %llu/%llu; frames with differing pieces/score/state %llu; frames (after 1000) with any RAM difference %llu, at the end %llu bytes\n",(unsigned long long)ma,(unsigned long long)mb,(unsigned long long)pd,(unsigned long long)rmd,(unsigned long long)rdt); }
