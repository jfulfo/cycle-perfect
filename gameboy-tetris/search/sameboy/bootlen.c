// prints the M-cycle numbers (1-based) of the write that turns the LCD on and of the cartridge's first fetch
#include "Core/gb.h"
#include <stdio.h>
static uint32_t px[65536]; static uint32_t rgb(GB_gameboy_t *g, uint8_t r, uint8_t gg, uint8_t b){ return 0; } static void vb(GB_gameboy_t *g, GB_vblank_type_t t){}
int main(int c, char **v){ static GB_gameboy_t g; GB_init(&g, GB_MODEL_DMG_B); GB_set_pixels_output(&g,px); GB_set_rgb_encode_callback(&g,rgb); GB_set_vblank_callback(&g,vb);
  GB_load_boot_rom(&g,v[2]); GB_load_rom(&g,v[1]); uint64_t t=0,on=0;
  while (!(g.boot_rom_finished && g.pc==0x100)) { t+=GB_run(&g); if (!on && g.io_registers[0x40]&0x80) on=t; if (t>8ull*20000000) { puts("hang"); return 1; } }
  printf("%llu %llu\n",(unsigned long long)on/8,(unsigned long long)t/8); }
