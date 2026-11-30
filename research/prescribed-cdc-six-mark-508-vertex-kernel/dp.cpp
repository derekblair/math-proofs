#include <algorithm>
#include <array>
#include <bit>
#include <cstdio>
#include <vector>
using namespace std;
int main(int argc,char**){
 vector<pair<int,int>> edges;
 for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)edges.emplace_back(a,b);
 array<int,11> ct{}, largest{}, caps{};
 for(unsigned H=0;H<32768;H++){
  int m=popcount(H);if(m<2||m>10)continue;
  array<int,64> score{},f{};
  array<int,6> d{};
  for(int k=0;k<15;k++)if(H&(1u<<k)){auto [a,b]=edges[k];++d[a];++d[b];}
  for(int R=1;R<64;R++){
   int cuts=0;
   for(int k=0;k<15;k++)if(H&(1u<<k)){
    auto [a,b]=edges[k];
    cuts+=((R>>a)^(R>>b))&1;
   }
   score[R]=max(0,3-cuts);
   // Maximize independently by subset dynamic programming. Repeated
   // counting of an unordered partition is harmless for a maximum.
   for(int P=R;P;P=(P-1)&R) f[R]=max(f[R],score[P]+f[R^P]);
  }
  int B=0;
  for(int t=0;t<6;t++)B+=max(4-d[t],f[63^(1<<t)]);
  B=min(70,B);
  int s=2*m-3;
  int n=2*(2*m-2+9*s+6*(B/4)+2*B)+2;
  if(argc>1)printf("%u %d %d %d\n",H,m,B,n);
  ++ct[m];
  if(n>largest[m]){largest[m]=n;caps[m]=B;}
 }
 for(int m=2;m<=10;m++)printf("%d %d %d %d\n",m,ct[m],caps[m],largest[m]);
}
