// Tables of the Lean theorem, as printed by Lean itself (IfaceDump.lean): which values each cell may have, and which cells are owned.
#ifndef IFACE_H
#define IFACE_H
#include <string.h>
typedef struct { char nm[8]; u8 cl[0x1801],lo[0x1801],hi[0x1801],has[0x1801]; } Tab;
#define NTABS 64
static Tab tabs[NTABS]; static int ntab; static u8 owned_c[0x1801],move_c[0x1801],timer_c[0x1801];
static Tab*tab_get(const char*n){ for(int i=0;i<ntab;i++) if(!strcmp(tabs[i].nm,n)) return &tabs[i]; return 0; }
static void iface_load(const char*fn){ FILE*f=fopen(fn,"r"); if(!f){ perror(fn); exit(2);} char l[200],n[8]; while(fgets(l,sizeof l,f)){ int a,c,lo,hi; if(sscanf(l,"T %7s %d %d %d %d",n,&a,&c,&lo,&hi)==5){ Tab*t=tab_get(n); if(!t){ if(ntab==NTABS){ fprintf(stderr,"too many tables\n"); exit(2); } t=&tabs[ntab++]; strcpy(t->nm,n); } a-=0x6000; t->cl[a]=c; t->lo[a]=lo; t->hi[a]=hi; t->has[a]=1; }
    else if(sscanf(l,"C %d %d %d %d",&a,&c,&lo,&hi)==4){ a-=0x6000; owned_c[a]=c; move_c[a]=lo; timer_c[a]=hi; } } fclose(f); }
// `Fits` for one cell (Main.lean): range unless class 4 or 6, and the extra condition of the class (Abs.lean, ExtraV)
static int fits(const Tab*t,int a,int x){ a-=0x6000; int c=t->cl[a],lo=t->lo[a],hi=t->hi[a]; if(c==4) return x==255||(x<16&&((lo|hi<<8)>>x&1)); if(c==6) return x==0||(lo<=x&&x<=hi); if(x<lo||x>hi) return 0; return c<4||!(x&1); }
static int cellval(M*m,int a){ return a==0x6C00?m->nmi_mask:a<0x6C00?m->ram[a-0x6000]:m->vid[a-0x7400]; }
static int fits_all(const Tab*t,M*m,int show){ int bad=0; for(int a=0x6000;a<0x7800;a++) if(t->has[a-0x6000]&&!fits(t,a,cellval(m,a))){ if(bad++<show) printf("  %s: cell %04x = %02x not allowed (class %d, %02x..%02x)\n",t->nm,a,cellval(m,a),t->cl[a-0x6000],t->lo[a-0x6000],t->hi[a-0x6000]); } return bad; }
// one of the tables PRE0, PRE1, .. (a piece with one certificate per case) allows the state; no such table at all is an error, not a pass
static int fits_one(const char*pre,int cnt,M*m){ int ok=0; for(int i=0;i<cnt;i++){ char nm[8]; snprintf(nm,8,"%s%d",pre,i); Tab*t=tab_get(nm); if(!t){ fprintf(stderr,"table %s is missing\n",nm); exit(2); } if(!fits_all(t,m,0)) ok=1; } return ok; }
static Tab*tab_need(const char*n){ Tab*t=tab_get(n); if(!t){ fprintf(stderr,"table %s is missing\n",n); exit(2); } return t; }
#endif
