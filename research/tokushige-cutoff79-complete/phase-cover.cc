#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using H=array<int,3>;
using K=array<H,3>;
constexpr array<H,4> margins{{H{9,10,10},H{11,9,9},H{10,11,8},H{10,8,11}}};
constexpr array<int,4> neg{0,1,3,2};
int main(int argc,char**argv){
 assert(argc==3);
 ifstream ki(argv[1]),fi(argv[2]);assert(ki&&fi);
 vector<K> Q;
 K k{};while(ki>>k[0][0]){
  for(int i=0;i<9;i++)if(i)assert(ki>>k[i/3][i%3]);
  Q.push_back(k);
 }
 assert(Q.size()==35&&set<K>(Q.begin(),Q.end()).size()==35);
 set<int> keys;
 int x;while(fi>>x){assert(x>=0&&x<35);assert(keys.insert(x).second);}
 array<array<H,4>,4> D{};
 for(int g=0;g<4;g++)for(int j=0;j<4;j++){
  // Brute force the sum-zero transfer equation, rather than solving it algebraically.
  bool f=false;
  for(int u=-4;u<=4;u++)for(int v=-4;v<=4;v++){
   H h{u,v,-u-v};bool yes=true;
   for(int z=0;z<3;z++)yes&=h[(z+2)%3]-h[z]==margins[g][z]-margins[j][z];
   if(yes){assert(!f);f=true;
    D[g][j]=min(h,min(H{h[1],h[2],h[0]},H{h[2],h[0],h[1]}));
   }
  }
  assert(f);
 }
 int id[5][5]{},m=0;
 for(int e=0;e<5;e++)for(int a=e+1;a<5;a++)id[e][a]=id[a][e]=m++;
 array<uint64_t,11> all{},valid{};
 array<uint64_t,35> need{};
 for(unsigned w=0;w<(1U<<20);w++){
  int M[5][5]{},l=0;
  for(int e=0;e<5;e++)for(int a=e+1;a<5;a++){int c=(w>>(2*id[e][a]))&3;M[e][a]=c;M[a][e]=neg[c];l+=c==0;}
  all[l]++;
  if(l==0)continue;
  bool closed=false;
  for(int e=0;e<5&&!closed;e++)for(int a=0;a<5&&!closed;a++)if(e!=a&&M[e][a]==0){
   for(int s=0;s<2&&!closed;s++){
    K kk{};int r=0;
    for(int z=0;z<5;z++)if(z!=e&&z!=a)kk[r++]=s?D[neg[M[a][z]]][neg[M[e][z]]]:D[M[a][z]][M[e][z]];
    sort(kk.begin(),kk.end());
    auto f=find(Q.begin(),Q.end(),kk);assert(f!=Q.end());
    int i=int(f-Q.begin());
    if(keys.count(i)){closed=true;need[i]++;}
   }
  }
  if(closed)valid[l]++;
 }
 std::uint64_t n=0;
 for(int l=0;l<=10;l++){cout<<l<<" raw "<<all[l]<<" covered "<<valid[l]<<"\n";if(l)n+=valid[l];}
 cout<<"phase coverage by selected keys (terminal results separate) "<<n<<"\n";
 for(size_t i=0;i<need.size();i++)if(need[i])cout<<"key "<<i<<" first assigned "<<need[i]<<"\n";
 assert(all[0]==59049);
 return n==989527?0:2;
}
