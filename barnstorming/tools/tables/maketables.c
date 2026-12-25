/* Makes the contact tables from the ROM, by drawing one picture in the emulator for every entry.  usage: maketables ROM OUTPUT */
#include "model.h"
uint8_t ROM[4096],TW[106][160][3][3],TB[106][184][3],TG[3][106][162][2][3][3];
int main(int c,char**v){ if(c!=3)return 2; loadrom(v[1]); remove(v[2]); tables(v[2]); return 0; }
