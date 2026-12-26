// Shared-library shim for tests/sm83.py: run one instruction on a flat 64 KB bus.
#include "gb.h"
static GB g; static uint8_t mem[65536];
uint8_t *sm83_mem(void){ return mem; }
// st: a b c d e f h l ime ei | sp pc (as int32). Returns M-cycles used.
int sm83_run(int32_t *st, uint8_t *log, int nlog){
  memset(&g, 0, sizeof g); g.flat = mem; g.buslog = log; g.buslogn = nlog; memset(log, 0, 4*(size_t)nlog);
  g.ppu_ev = g.apu_ev = g.next_ev = T_NEVER;
  g.r[rA]=st[0]; g.r[rB]=st[1]; g.r[rC]=st[2]; g.r[rD]=st[3]; g.r[rE]=st[4]; g.r[rF]=st[5]; g.r[rH]=st[6]; g.r[rL]=st[7];
  g.ime=st[8]; g.ie=0; g.sp=st[10]; g.pc=st[11];
  gb_step(&g);
  st[0]=g.r[rA]; st[1]=g.r[rB]; st[2]=g.r[rC]; st[3]=g.r[rD]; st[4]=g.r[rE]; st[5]=g.r[rF]; st[6]=g.r[rH]; st[7]=g.r[rL];
  st[8]=g.ime; st[9]=g.ei_delay; st[10]=g.sp; st[11]=g.pc;
  return (int)(g.t/4);
}
