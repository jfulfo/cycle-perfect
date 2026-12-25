/* reads BizHawk "Input Log" lines into per-frame input ints (difficulty toggles are edge triggered) */
static int readmovie(const char*fn,int*out,int max){
  FILE*f=fopen(fn,"r");char b[256];int n=0,hl=0,hr=0,la=0,ra=0;if(!f){perror(fn);exit(1);}
  while(fgets(b,sizeof b,f)&&n<max){ if(b[0]!='|')continue; int v=0;
    if(b[1]!='.')v|=IRES; if(b[2]!='.')v|=ISEL; if(b[3]!='.'){fprintf(stderr,"power key\n");exit(1);}
    int l=b[4]!='.',r=b[5]!='.'; if(l&&!hl)la^=1; if(r&&!hr)ra^=1; hl=l;hr=r;
    if(b[7]!='.')v|=IU; if(b[8]!='.')v|=ID; if(b[9]!='.')v|=IL; if(b[10]!='.')v|=IR; if(b[11]!='.')v|=IB;
    if(la)v|=ILA; if(ra)v|=IRA; out[n++]=v; }
  fclose(f);return n;}
