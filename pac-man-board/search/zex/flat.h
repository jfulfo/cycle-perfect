#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
typedef uint8_t u8; typedef uint16_t u16; typedef uint32_t u32; typedef uint64_t u64; typedef int64_t i64;
enum Net { RFSHN,M1N,MREQN,RDN,WRN,IORQN,IRQN,WAITN,WREQN,A14,A12,NNET };
struct Board { u8 mem[65536]; u8 n[NNET]={1,1,1,1,1,1,1,1,1,0,0}; i64 now=0,last[NNET]={0}; u8 vec=0,D=0; u16 A=0; long wrN=0; void rise(){} void fall(){} void sched(int,int){} };
