// Build a level start state by poking level/screen while the game is in "how high" mode (exploration setup;
// everything after the poke is done by the game's own code).
static void mk_start(M*m,int level,int listpos,int warm,u32 seed,u8 dsw){
  dk_reset(m,dsw); int i=0;
  #define FR(a,b) do{ m->in0=(a); m->in2=(b); dk_frame(m); i++; }while(0)
  for(;i<600+warm;) FR(0,0);
  for(int k=0;k<6;k++) FR(0,0x80); for(int k=0;k<30;k++) FR(0,0); for(int k=0;k<6;k++) FR(0,4);
  while(!(RAMB(m,0x6005)==3&&RAMB(m,0x600A)==8)) FR(0,0);
  // screen list for level 5+ : 3A73 = 1,2,1,3,1,4
  if(level) { RAMB(m,0x6229)=level; RAMB(m,0x622A)=(0x3A73+listpos)&255; RAMB(m,0x622B)=0x3A; RAMB(m,0x6227)=ROM[0x3A73+listpos]; } // level 0 = leave the game untouched (level 1, first screen)
  if(seed){ RAMB(m,0x6018)=seed; RAMB(m,0x6019)=seed>>8; RAMB(m,0x601A)=seed>>16; }
  while(RAMB(m,0x600A)!=0x0C) FR(0,0);
}
