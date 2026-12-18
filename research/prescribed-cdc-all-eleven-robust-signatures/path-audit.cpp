// Independent path verifier: matrix matching for each observed tag tuple,
// dual annihilation for rank, and orbit removal for ordered label coverage.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using Seq=array<int,9>;
constexpr int D=16384;
constexpr array<int,10> P3{1,3,9,27,81,243,729,2187,6561,19683};
array<array<uint16_t,128>,6561> freq;
vector<pair<int,int>> g;
struct Bad{int mask;int code;};
int width(int x){return popcount(unsigned(x));}
array<int,9> hue(int w,int n){
 array<int,9>x{};
 for(int i=0;i<n;i++){x[i]=w%3+1;w/=3;}
 return x;
}
vector<Seq> orbits(){
 set<Seq> seen;Seq p{0,1,2,3,4,5,6,7,8};
 do {if(p[7]<p[8])seen.insert(p);} while(next_permutation(p.begin(),p.end()));
 assert(seen.size()==181440);
 vector<Seq> G;
 array<int,3>T{2,3,4};
 do{
  for(int flip=0;flip<2;flip++){
   array<int,5>K{flip,1^flip,T[0],T[1],T[2]};
   Seq A{};
   for(int i=0;i<9;i++){
    auto [x,y]=g[i];pair<int,int> e=minmax(K[x],K[y]);
    A[i]=find(g.begin(),g.end(),e)-g.begin();
   }
   G.push_back(A);
  }
 }while(next_permutation(T.begin(),T.end()));
 vector<Seq> orders;
 while(!seen.empty()){
  Seq x=*seen.begin();
  orders.push_back(x);
  for(auto A:G){
   Seq y=x;for(int&z:y)z=A[z];if(y[7]>y[8])swap(y[7],y[8]);
   assert(seen.erase(y)==1);
  }
 }
 return orders;
}
int main(int argc,char**argv){
 assert(argc==2);
 for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)if(a||b!=1)g.emplace_back(a,b);
 array<bool,19683> rank{};
 vector<Seq> dual;
 for(int d=1;d<256;d++){
  int z[5]={};for(int i=1;i<5;i++)z[i]=(d>>(2*i-2))&3;
  Seq req{};
  for(int i=0;i<9;i++){
   auto [a,b]=g[i];req[i]=(array<int,4>{0,2,1,3})[z[a]^z[b]];
  }
  dual.push_back(req);
 }
 for(int v=0;v<19683;v++){
  auto h=hue(v,9);
  rank[v]=none_of(dual.begin(),dual.end(),[&](auto const&r){
   for(int j=0;j<9;j++)if(r[j]&&r[j]!=h[j])return false;
   return true;
  });
 }
 array<array<int,9>,6561> word{};
 for(int j=0;j<6561;j++){
  auto h=hue(j,8);word[j]=h;
  for(int m=0;m<128;m++){
   int c[4]={0,1,0,0};
   for(int i=0;i<7;i++){
    int q[4]={};
    for(int a=1;a<=3;a++)if(c[a]&&a!=h[i]){
     int b=a^h[i];
     if(m>>i&1)for(int x=1;x<=3;x++)q[x]+=(x!=b)*c[a];
     else q[b]+=c[a];
    }
    copy(q,q+4,c);
   }
   freq[j][m]=c[h[7]]*(D>>(7+width(m)));
  }
 }
 for(int m=0;m<128;m++){
  unsigned n=0;for(auto const&t:freq)n+=t[m];assert(n==D);
 }
 ofstream f(argv[1],ios::binary);
 auto L=orbits();assert(L.size()==15120);
 int maxv=0;
 for(auto x:L){
  array<uint16_t,128> B{};
  for(int j=0;j<6561;j++){
   auto &h=word[j];if(h[0]==1)continue;
   int w=0;
   for(int i=0;i<7;i++)w+=(h[i]-1)*P3[x[i]];
   array<int,2> tail{};int i=0;
   for(int a=1;a<=3;a++)if(a!=h[7])tail[i++]=a-1;
   bool good1=rank[w+tail[0]*P3[x[7]]+tail[1]*P3[x[8]]];
   bool good2=rank[w+tail[1]*P3[x[7]]+tail[0]*P3[x[8]]];
   if(!(good1||good2))for(int m=0;m<128;m++)B[m]+=freq[j][m];
  }
  for(auto n:B){maxv=max(maxv,int(n));f.put(n&255);f.put(n>>8);}
 }
 assert(maxv==10240);
 cout<<"independent "<<L.size()<<" x 128 complete probability scores, exact max "<<maxv<<"/"<<D<<endl;
}
