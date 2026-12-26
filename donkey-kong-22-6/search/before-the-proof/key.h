#ifndef KEY_H
#define KEY_H
// 64-bit hash of a canonical model state, and an open-addressing set
static inline u64 mix(u64 h){ h^=h>>32; h*=0xd6e8feb86659fd93ull; h^=h>>32; h*=0xd6e8feb86659fd93ull; h^=h>>32; return h; }
static inline u64 key(const S*s){ u64 a,b; u32 c=0; u16 d; memcpy(&a,s,8); memcpy(&b,(u8*)s+8,8); memcpy(&c,(u8*)s+16,4); memcpy(&d,(u8*)s+20,2); u64 h=mix(a+0x9E3779B97F4A7C15ull); h=mix(h^b)+0x9E3779B97F4A7C15ull; h=mix(h^c^((u64)d<<32)); return h?h:1; }
static u64*hs_t,hs_m,hs_n; static void hs_init(int lg){ hs_t=calloc(1ull<<lg,8); hs_m=(1ull<<lg)-1; hs_n=0; } static void hs_free(void){ free(hs_t); }
static void hs_clear(void){ memset(hs_t,0,(hs_m+1)*8); hs_n=0; }
static int hs_insert(u64 k){ u64 i=k&hs_m; while(hs_t[i]){ if(hs_t[i]==k) return 0; i=(i+1)&hs_m; } hs_t[i]=k; if(++hs_n>hs_m*0.93){ puts("TABLE FULL"); exit(3);} return 1; }
static int hs_has(u64 k){ u64 i=k&hs_m; while(hs_t[i]){ if(hs_t[i]==k) return 1; i=(i+1)&hs_m; } return 0; }
#endif
