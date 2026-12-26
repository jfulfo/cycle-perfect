#pragma once
#include <sys/file.h>
#include <fcntl.h>
#include <unistd.h>
#include <string>
// the lock of the card: at most 45 s at a time, then 185 s for the others
#include <sys/stat.h>
#include <time.h>
#include <signal.h>
// hard stop: 58 seconds after taking the lock the program ends, whatever it does (the locks go with it)
static void toolong(int){ const char*m="\nSTOPPED: more than 58 seconds on the card\n"; if(write(1,m,strlen(m))<0){} int f=open("local/last",O_WRONLY|O_CREAT|O_TRUNC,0644); if(write(f,"x",1)<0){} _exit(9); }
static long pause_(){ FILE*f=fopen("local/pause","r"); long t=185; if(!f) return t; if(fscanf(f,"%ld",&t)!=1) t=185; fclose(f); return t; }
static bool notyet(){ if(!access("local/STOP",F_OK)) return true; /* the common stop file: no turn while it is there */ FILE*f=fopen("local/notbefore","r"); long t=0; if(!f) return false; if(fscanf(f,"%ld",&t)!=1) t=0; fclose(f); return time(0)<t; } // see tools/turn.sh
static int LFD=-1,MFD=-1; static double LT; static void lock_(){ if(LFD<0){ LFD=open("local/card.lock",O_RDWR|O_CREAT,0644); MFD=open("local/my.lock",O_RDWR|O_CREAT,0644); } flock(MFD,LOCK_EX); struct stat b; while(!stat("local/last",&b)&&time(0)-b.st_mtime<pause_()) sleep(3); flock(LFD,LOCK_EX); while(notyet()){ flock(LFD,LOCK_UN); sleep(5); flock(LFD,LOCK_EX); } signal(SIGALRM,toolong); alarm(atoi(getenv("HARD")?getenv("HARD"):"58")); LT=Gpu::now(); } static void unlock_(){ alarm(0); flock(LFD,LOCK_UN); FILE*f=fopen("local/last","w"); fputc('x',f); fclose(f); flock(MFD,LOCK_UN); } static void breath(){ if(Gpu::now()-LT>45){ unlock_(); sleep(1); lock_(); } }
