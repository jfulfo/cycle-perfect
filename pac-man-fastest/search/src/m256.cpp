// m256: tiles that Pac-Man can reach on level 256, the dots, and the shortest walks between the nine dots of the right half
#include <cstdio>
#include <cstdint>
#include <cstring>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include "m3cpp.h"
using namespace std;
static int nh(int h){ return ((h-0x1e)&31)+0x1e; }
int main(int c,char**v){ static M m; rom_load(); FILE*f=fopen(v[1],"rb"); fread(&m,sizeof m,1,f); fclose(f); m3_init(&m); static G g; g_load(&g,&m);
 auto op=[&](int l,int h){ if(h<0x21||h>=0x3b) return l==0x2f||1; return (tl(0,l,h)&0xC0)!=0xC0; };
 static int d0[64][64]; memset(d0,-1,sizeof d0); vector<pair<int,int>> q{{0x38,0x2e}}; d0[0x38][0x2e]=0; static const int dl[4]={0,1,0,-1},dh[4]={-1,0,1,0}; int nd=0; vector<pair<int,int>> R;
 for(size_t i=0;i<q.size();i++){ auto [l,h]=q[i]; if(h>=0x20&&h<0x3c){ int a=taddr(l,h); if(a<0x400&&DOTI[a]>=0){ nd++; if(h<0x2e) R.push_back({l,h}); } } for(int k=0;k<4;k++){ int a=l+dl[k],b=h+dh[k]; if(a<0x20||a>0x3f||b<0x1e||b>0x3d) continue; if((h<0x21||h>=0x3b)&&(k&1)) continue; if(!op(a,b)||d0[a][b]>=0) continue; d0[a][b]=d0[l][h]+1; q.push_back({a,b}); } }
 printf("%zu tiles reached, %d dots, %zu right\n",q.size(),nd,R.size()); for(int l=0x20;l<0x40;l++){ printf("%02X ",l); for(int h=0x3d;h>=0x1e;h--){ int a=h>=0x20&&h<0x3c?taddr(l,h):-1; putchar(d0[l][h]<0?'#':a>=0&&a<0x400&&DOTI[a]>=0?(KIND[a]==0x14?'O':'.'):a>=0&&(COL[a]==0x1a||COL[a]==0x1b)?(COL[a]==0x1a?'a':'t'):' '); } puts(""); }
 for(auto&p:R) printf("%02X,%02X dist %d; ",p.first,p.second,d0[p.first][p.second]); puts("");
 int n=R.size(); vector<vector<int>> D(n+1,vector<int>(n+1)); for(int s=0;s<=n;s++){ pair<int,int> st=s<n?R[s]:make_pair(0x38,0x2e); static int d[64][64]; memset(d,-1,sizeof d); d[st.first][st.second]=0; q.assign(1,st); for(size_t i=0;i<q.size();i++){ auto [l,h]=q[i]; for(int k=0;k<4;k++){ int a=l+dl[k],b=h+dh[k]; if(a<0x20||a>0x3f||b<0x1e||b>0x3d||d0[a][b]<0||d[a][b]>=0) continue; if((h<0x21||h>=0x3b)&&(k&1)) continue; d[a][b]=d[l][h]+1; q.push_back({a,b}); } } for(int t=0;t<n;t++) D[s][t]=d[R[t].first][R[t].second]; }
 vector<int> p(n); for(int i=0;i<n;i++) p[i]=i; int best=1e9; vector<int> bp; do{ int t=D[n][p[0]]; for(int i=1;i<n;i++) t+=D[p[i-1]][p[i]]; if(t<best) best=t,bp=p; }while(next_permutation(p.begin(),p.end())); printf("shortest walk over the right dots: %d tiles:",best); for(int i:bp) printf(" %02X,%02X",R[i].first,R[i].second); puts(""); }
