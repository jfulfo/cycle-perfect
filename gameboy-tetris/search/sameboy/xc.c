// xc.c - replay a GBFM movie in SameBoy v1.0.5 (unmodified Core), optionally in lock step with our core (gb.c).
#include "Core/gb.h"
#include "gb.h"
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <unistd.h>
#include <sys/wait.h>
#define U(x) ((unsigned long long)(x))
static uint32_t px[256*256]; static int frames_v;
static uint32_t rgb(GB_gameboy_t *g, uint8_t r, uint8_t gg, uint8_t b){ return r<<16|gg<<8|b; }
static void vb(GB_gameboy_t *g, GB_vblank_type_t t){ frames_v++; }
static uint8_t *slurp(const char *p, size_t *n){ FILE *f=fopen(p,"rb"); if(!f){perror(p);exit(2);} fseek(f,0,SEEK_END); *n=ftell(f); rewind(f); uint8_t *b=malloc(*n+1); if(fread(b,1,*n,f)!=*n)exit(2); fclose(f); return b; }
static uint32_t le(const uint8_t *p,int n){ uint32_t v=0; while(n--) v=v<<8|p[n]; return v; }
static const struct { const char *n; int o, s; } fld[] = {
#define F(x) { #x, offsetof(GB_gameboy_t, x), sizeof(((GB_gameboy_t*)0)->x) },
#include "fields.inc"
};
static const char *fname(int o,int *rel){ for(unsigned i=0;i<sizeof fld/sizeof*fld;i++) if(o>=fld[i].o&&o<fld[i].o+fld[i].s){*rel=o-fld[i].o;return fld[i].n;} *rel=o; return "(padding/unnamed)"; }
static GB_gameboy_t g; static GB s; static int haveS=1;
#define WR(a) (g.ram[(a)&0x1FFF])
#define HR(a) (g.hram[(a)-0xFF80])
// CPU-visible state: registers, IME, IE, IF, divider, all RAM, and FF00-FF7F as a CPU read would return them
static size_t vis(uint8_t *o){ size_t n=0;
#define P(x) memcpy(o+n,&(x),sizeof(x)),n+=sizeof(x)
  P(g.registers); P(g.ime); P(g.ime_toggle); P(g.interrupt_enable); P(g.halted); P(g.div_counter); P(g.keys[0]);
  for(int i=0;i<0x80;i++) o[n++]=GB_safe_read_memory(&g,0xFF00+i);
  memcpy(o+n,g.ram,0x2000);n+=0x2000; memcpy(o+n,g.vram,0x2000);n+=0x2000; P(g.oam); P(g.hram); return n; }
static const char *visname(size_t o,size_t *r){ size_t a=0; struct{const char*n;size_t s;}t[]={{"registers",sizeof g.registers},{"ime",1},{"ime_toggle",1},{"IE",1},{"halted",1},{"div_counter",2},{"held keys",8},{"FF00+",0x80},{"WRAM",0x2000},{"VRAM",0x2000},{"OAM",0xA0},{"HRAM",0x7F}};
  for(int i=0;i<12;i++){ if(o<a+t[i].s){*r=o-a;return t[i].n;} a+=t[i].s;} *r=o; return "?"; }
static void shot(const char *fn){ FILE *f=fopen(fn,"wb"); fprintf(f,"P6\n160 144\n255\n"); for(int i=0;i<160*144;i++){ uint8_t c[3]={px[i]>>16,px[i]>>8,px[i]}; fwrite(c,1,3,f);} fclose(f); }
static void status(const char *w,uint64_t fr){ printf("%s frame %llu: score %02X%02X%02X lines %02X%02X level %d state %02X paused %02X\n",w,U(fr),WR(0xC0A2),WR(0xC0A1),WR(0xC0A0),HR(0xFF9F),HR(0xFF9E),HR(0xFFA9),HR(0xFFE1),HR(0xFFAB)); fflush(stdout); }
int main(int c,char **v){
  const char *boot=0,*sh=0; int laps=3,lock=1,bounce=0,render=1,seed=-1,divp=0; long flip=-1; int flipm=0; uint64_t maxf=~0ull; int lcdp=0,verbose=0,stop=0,period=0,ctl=0;
  if(c<4){fprintf(stderr,"xc ROM MOVIE BOOT [laps=3] [lock=1] [bounce=0] [render=1] [seed=N] [flip=FRAME:MASKhex] [divpoke=CLOCKS] [lcdpoke=CLOCKS] [shot=prefix] [max=frames]\n");return 2;}
  for(int i=4;i<c;i++){ char *e=strchr(v[i],'='); if(!e)return 2; *e++=0;
    if(!strcmp(v[i],"laps"))laps=atoi(e); else if(!strcmp(v[i],"lock"))lock=atoi(e); else if(!strcmp(v[i],"bounce"))bounce=atoi(e); else if(!strcmp(v[i],"render"))render=atoi(e);
    else if(!strcmp(v[i],"seed"))seed=atoi(e); else if(!strcmp(v[i],"flip"))sscanf(e,"%ld:%x",&flip,&flipm); else if(!strcmp(v[i],"divpoke"))divp=atoi(e); else if(!strcmp(v[i],"lcdpoke"))lcdp=atoi(e);
    else if(!strcmp(v[i],"shot"))sh=e; else if(!strcmp(v[i],"stop"))stop=atoi(e); else if(!strcmp(v[i],"period"))period=atoi(e); else if(!strcmp(v[i],"ctl"))ctl=atoi(e); else if(!strcmp(v[i],"max"))maxf=atoll(e); else if(!strcmp(v[i],"verbose"))verbose=atoi(e); else return 2; }
  size_t rn,mn; uint8_t *rom=slurp(v[1],&rn),*m=slurp(v[2],&mn); uint32_t W=le(m+6,2),Pn=le(m+8,4),L=le(m+12,4); const uint8_t *in=m+32+36*W;
  if(memcmp(m,"GBFM",4)||mn!=32+36ull*W+Pn+L){puts("bad movie");return 1;}
  if(seed<0) seed=(int)(time(0)&0x7fffffff); GB_random_seed((uint64_t)seed*0x9E3779B97F4A7C15ull+1); for(int i=0;i<64;i++)GB_random();
  GB_init(&g,GB_MODEL_DMG_B); GB_set_pixels_output(&g,px); GB_set_rgb_encode_callback(&g,rgb); GB_set_vblank_callback(&g,vb); GB_set_emulate_joypad_bouncing(&g,bounce); GB_set_rendering_disabled(&g,!render); GB_set_turbo_mode(&g,true,true); // turbo = do not sleep to real time; changes no emulated timing
 
  if(GB_load_boot_rom(&g,v[3])){puts("no boot rom");return 2;} GB_load_rom_from_buffer(&g,rom,rn);
  uint64_t t=0; while(!(g.boot_rom_finished&&g.pc==0x100)) GB_run(&g);
  printf("SameBoy 1.0.5 DMG-B, boot %s, RAM seed %d, bounce %d, render %d; movie P=%u L=%u\nhand-off: AF=%04X BC=%04X DE=%04X HL=%04X SP=%04X div=%04X LY=%02X line=%d IF=%02X; WRAM[0..7]",v[3],seed,bounce,render,Pn,L,g.af,g.bc,g.de,g.hl,g.sp,g.div_counter,GB_safe_read_memory(&g,0xFF44),g.current_line,GB_safe_read_memory(&g,0xFF0F));
  for(int i=0;i<8;i++)printf(" %02X",g.ram[i]); puts("");
  if(divp){ g.div_counter+=divp; printf("AIDED: div_counter poked by %+d clocks to %04X\n",divp,g.div_counter); }
  if(lcdp){ for(int i=0;i<2*lcdp;i+=8) GB_display_run(&g,8,true); printf("AIDED: picture advanced alone by %d clocks: LY=%02X\n",lcdp,GB_safe_read_memory(&g,0xFF44)); }
  gb_reset(&s,rom); haveS=lock; uint64_t steps=0; uint64_t fr=0; uint8_t joy=0; int gameover=0,piece=0; struct timespec T0,T1; clock_gettime(CLOCK_MONOTONIC,&T0);
  int dead=0;
#define SETJOY(f) do{ uint8_t j=(f)<Pn?in[f]:in[Pn+((f)-Pn)%L]; if((long)(f)==flip){ j^=flipm; printf("CONTROL: input byte of frame %llu changed to %02X\n",U(f),j);} if(j!=joy){GB_set_key_mask(&g,j); joy=j;} if(haveS)gb_set_joy(&s,j);}while(0)
#define STEP() do{ t+=GB_run(&g); if(haveS){ gb_step(&s); steps++; if(s.t*2!=t||s.pc!=g.pc||s.r[rA]!=g.a||(s.r[rF]!=g.f)||s.r[rB]!=g.b||s.r[rC]!=g.c||s.r[rD]!=g.d||s.r[rE]!=g.e||s.r[rH]!=g.h||s.r[rL]!=g.l||s.sp!=g.sp){ \
      printf("LOCKSTEP DIFFERENCE after %llu instructions, movie frame %llu:\n  SameBoy t=%llu.%d pc=%04X af=%04X bc=%04X de=%04X hl=%04X sp=%04X div=%04X\n  gb-sim  t=%llu pc=%04X af=%02X%02X bc=%02X%02X de=%02X%02X hl=%02X%02X sp=%04X div=%04X\n",U(steps),U(fr),U(t/2),(int)(t&1)*5,g.pc,g.af,g.bc,g.de,g.hl,g.sp,g.div_counter,U(s.t),s.pc,s.r[rA],s.r[rF],s.r[rB],s.r[rC],s.r[rD],s.r[rE],s.r[rH],s.r[rL],s.sp,(uint16_t)(gb_div16(&s)+4)); haveS=0; } } }while(0)
  static GB s2; int indep=0; int pc_=0; (void)pc_;
  for(;fr<Pn&&fr<maxf;fr++){ SETJOY(fr); uint64_t end=(fr+1)*2ull*CLK_FRAME;
    int before=haveS;
    while(t<end) STEP();
    if(before&&!haveS&&lock==2){ indep=1; }                                   // keep gb-sim running on its own for a coarse comparison
    if(lock==2&&indep){ gb_set_joy(&s,joy); while(s.t<(fr+1)*(uint64_t)CLK_FRAME) gb_step(&s);
      if(!piece){ uint8_t a[4]={HR(0xFFE1),WR(0xC203),WR(0xC213),HR(0xFFAE)}, b[4]={gb_peek(&s,0xFFE1),gb_peek(&s,0xC203),gb_peek(&s,0xC213),gb_peek(&s,0xFFAE)};
        if(a[0]==0&&b[0]==0&&memcmp(a,b,4)){ piece=1; printf("first different piece data while both are playing: frame %llu, SameBoy active/preview/next %02X %02X %02X, gb-sim %02X %02X %02X\n",U(fr),a[1],a[2],a[3],b[1],b[2],b[3]); } } }
    if(verbose&&fr%verbose==0) status("  ",fr);
    if(!gameover&&HR(0xFFE1)==1&&fr>200){ gameover=1; status("GAME OVER (state 01)",fr); if(stop) return 1; }
    if(fr%200000==199999) { clock_gettime(CLOCK_MONOTONIC,&T1); printf("[%.0fs] ",(T1.tv_sec-T0.tv_sec)+(T1.tv_nsec-T0.tv_nsec)*1e-9); status("",fr+1); }
  }
  status("after lead-in",fr); if(haveS)printf("lock step: %llu instructions executed identically (PC, all registers, elapsed clocks) in SameBoy and gb-sim\n",U(steps));
  if(sh){ char b[300]; snprintf(b,300,"%s-start.ppm",sh); shot(b); }
  if(fr<Pn||!laps) return 0;
  static uint8_t A[0x6000],B[0x6000]; static GB_gameboy_t G0; size_t na=vis(A); GB_display_sync(&g); G0=g; int off=GB_SECTION_OFFSET(core_state),endo=GB_SECTION_OFFSET(unsaved);
  size_t sn=GB_get_save_state_size(&g); uint8_t *sa=malloc(sn),*sb=malloc(sn); GB_save_state_to_buffer(&g,sa); static uint8_t ca[0x5000],cb_[0x5000]; size_t cn=0; if(haveS)cn=gb_canon(&s,ca,3);
  int allok=1;
  fflush(stdout); for(int q=0;q<ctl;q++){ pid_t p=fork(); if(!p){ flip=Pn+300+700*q; flipm=q&1?0x10:0x02; if(in[flip]&flipm&&0)return 0; laps=1; period=0; sh=0; printf("--- control %d (forked): one input byte in the lap changed\n",q+1); break; } waitpid(p,0,0); }
  for(int k=0;k<laps;k++){ int clears=0,badst=0,pause=0,seen3=0,nb=0,bads=0; unsigned minl=9999; uint8_t last=HR(0xFF9E); uint64_t i0=steps; int pieces=0; uint8_t ly=WR(0xC201);
    for(uint32_t i=0;i<L;i++,fr++){ SETJOY(fr); uint64_t end=(fr+1)*2ull*CLK_FRAME;
      while(t<end){ STEP(); if(HR(0xFFE1))badst++; if(HR(0xFFAB))pause++; uint8_t q=HR(0xFF9E); if(q!=last){ if(q!=0x99){ clears+=q+1; seen3++; } last=q; } }
      if(WR(0xC0A0)!=0x99||WR(0xC0A1)!=0x99||WR(0xC0A2)!=0x99||HR(0xFF9E)!=0x99||HR(0xFF9F)!=0x99||HR(0xFFA9)!=20) bads++;
      if(sh&&k==0&&(i==L/3||i==L/2)) { char b[300]; snprintf(b,300,"%s-lap-%u.ppm",sh,i); shot(b); } }
    size_t n=vis(B); int d=0; for(size_t i=0;i<na;i++) if(A[i]!=B[i]){ size_t r; const char*nm=visname(i,&r); if(d++<12)printf("   visible differs: %s+%zX %02X -> %02X\n",nm,r,A[i],B[i]); }
    GB_display_sync(&g); int di=0; const char *lastn=""; for(int o=off;o<endo;o++) if(((uint8_t*)&G0)[o]!=((uint8_t*)&g)[o]){ int r; const char*nm=fname(o,&r); di++; if(strcmp(nm,lastn)) printf("   internal differs: %s+%d %02X -> %02X\n",nm,r,((uint8_t*)&G0)[o],((uint8_t*)&g)[o]); lastn=nm; }
    GB_save_state_to_buffer(&g,sb); int ds=0; for(size_t i=0;i<sn;i++) ds+=sa[i]!=sb[i];
    char tag[40]; sprintf(tag,"lap %d end",k+1); status(tag,fr);
    printf("   visible state: %d of %zu bytes differ; internal struct: %d of %d bytes differ; save state: %d of %zu bytes differ\n   lines cleared in this lap %d (in %d clears); instructions with state!=0: %d; paused: %d; frames without 999999/9999/20: %d\n",d,na,di,endo-off,ds,sn,clears,seen3,badst,pause,bads);
    if(haveS){ size_t z=gb_canon(&s,cb_,3); printf("   lock step held (%llu instructions so far); gb-sim's own state %s\n",U(steps),z==cn&&!memcmp(ca,cb_,cn)?"identical":"DIFFERENT"); }
    if(d||clears==0||badst||pause||bads) allok=0; fflush(stdout); }
  if(period){ int q1=0,q2=0; int fo=offsetof(GB_gameboy_t,frame_parity_ticks); for(int k=laps;k<laps+period;k++){ for(uint32_t i=0;i<L;i++,fr++){ SETJOY(fr); uint64_t end=(fr+1)*2ull*CLK_FRAME; while(t<end) t+=GB_run(&g); } GB_display_sync(&g); vis(B); if(memcmp(A,B,na)){ printf("lap %d: visible state differs\n",k+1); allok=0; break; }
      int di=0,fp=0; for(int o=off;o<endo;o++) if(((uint8_t*)&G0)[o]!=((uint8_t*)&g)[o]){ if(o>=fo&&o<fo+4)fp++; else di++; } if(!di&&!q1){ q1=k+1; printf("lap %d: internal state equals the start of the loop except frame_parity_ticks (%s)\n",k+1,fp?"differs":"equal too"); fflush(stdout);} if(!di&&!fp){ q2=k+1; printf("lap %d: complete internal state equals the start of the loop\n",k+1); break; } }
    printf("%d further laps run, visible state identical after each; internal recurrence %d, complete %d\n",period,q1,q2); }
  printf("%s\n",allok?"PASS: every lap ends in the same CPU-visible state, with lines cleared, no pause, no game over":"FAIL"); return !allok; }
