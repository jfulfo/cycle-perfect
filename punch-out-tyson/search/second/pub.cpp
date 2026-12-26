#include "ft.hpp"
int main(){ loadrom("../roms/punchout.nes"); static Starts S; loadstarts(S); Fight f; f.start=1; f.kind=1; for(u8 b:S.mv)f.p.push_back({b,0}); FILE*o=fopen("local/f_pub.bin","wb"); savefight(o,f); fclose(o); printf("%zu pictures after the bell\n",f.p.size()); }
