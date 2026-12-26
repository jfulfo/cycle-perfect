// Run mooneye ROMs: stop at LD B,B and check the Fibonacci register signature.
#include "gb.h"
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv){
  int fail = 0, skip = 0; static uint8_t rom[1<<21];
  for (int i = 1; i < argc; i++) {
    FILE *f = fopen(argv[i], "rb"); if (!f) { perror(argv[i]); return 2; }
    size_t n = fread(rom, 1, sizeof rom, f); fclose(f);
    if (n != 32768 || rom[0x147] != 0) { printf("SKIP  %s (needs a mapper: %zu bytes, type %02x)\n", argv[i], n, rom[0x147]); skip++; continue; }
    static GB g; gb_reset(&g, rom); uint64_t end = 120ull * 4194304;
    while (!g.brk && !g.locked && g.t < end) gb_step(&g);
    int ok = g.brk && g.r[rB]==3 && g.r[rC]==5 && g.r[rD]==8 && g.r[rE]==13 && g.r[rH]==21 && g.r[rL]==34;
    printf("%s  %s", ok ? "ok  " : "FAIL", argv[i]);
    if (!ok) { fail++; printf("  brk=%d B=%02x C=%02x D=%02x E=%02x H=%02x L=%02x", g.brk, g.r[rB], g.r[rC], g.r[rD], g.r[rE], g.r[rH], g.r[rL]); }
    printf("\n");
  }
  printf("mooneye: %d run, %d failed, %d skipped\n", argc-1-skip, fail, skip); return fail != 0;
}
