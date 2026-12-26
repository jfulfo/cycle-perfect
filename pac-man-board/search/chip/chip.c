#include "perfectz80.c"
void chip_clk(void*s,int v){ setNode(s,clk,v); } void*chip_new(void){ return cpu_initAndResetChip(); } void chip_free(void*s){ cpu_destroyChip(s); }
