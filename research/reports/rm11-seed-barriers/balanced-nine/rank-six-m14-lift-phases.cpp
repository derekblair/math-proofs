#include <array>
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
template<size_t N> void fw(array<int,N>& v){for(size_t b=1;b<N;b*=2)for(size_t i=0;i<N;i++)if(!(i&b)){
 int p=v[i],q=v[i^b];v[i]=p+q;v[i^b]=p-q;
}}
int main(){
 long long input=0,quad=0,plane=0,signok=0,energy=0,rootok=0;
 map<int,int> periods,energyhist;
 while(true){
  std::array<int,5>C{};int signs;
  if(!(cin>>C[0]))break;
  for(int i=1;i<5;i++)assert(cin>>C[i]);
  assert(cin>>signs);
  ++input;
  array<int,256> h{},Q{};
  h[0]=1;for(int i=0;i<8;i++)h[1<<i]=1;
  for(int i=0;i<5;i++)h[C[i]]=1-2*((signs>>i)&1);
  fw(h);int k=0;
  for(int& a:h){a=(a+64)%3-1;k+=a!=0;}
  assert(k==128);fw(h);
  map<int,int> counts;array<int,256> F{};
  for(int a=0;a<256;a++){counts[abs(h[a])]++;F[a]=(h[a]%8==0);}
  assert(counts[0]==98&&counts[4]==8&&counts[12]==120&&counts[16]==6&&counts[24]==24&&counts.size()==5);
  Q=F;
  for(int i=0;i<8;i++)for(int a=0;a<256;a++)if(a>>i&1)Q[a]^=Q[a^(1<<i)];
  bool ok=true;for(int a=0;a<256;a++)if(popcount(unsigned(a))>2&&Q[a]){ok=false;break;}
  assert(ok);++quad;
  vector<int> P;
  for(int d=1;d<256;d++){
   bool p=true;for(int a=0;a<256;a++)if(F[a]!=F[a^d]){p=false;break;}
   if(p)P.push_back(d);
  }
  periods[P.size()+1]++;
  for(int u:P)for(int v:P)if(u<v&&v<(u^v)){
   ++plane;array<int,64>C0{};int p=0;
   for(int a=0;a<256;a++)if(a==min({a,a^u,a^v,a^u^v}))C0[p++]=a;
   assert(p==64);
   for(int f:{-1,1})for(int g:{-1,1}){
    bool good=true;int e=0;
    array<int,256> mean{};
    for(int a:C0){
     int A=h[a],B=f*h[a^u],C=g*h[a^v],D=f*g*h[a^u^v];
     if(F[a]&&min({A,B,C,D})<0&&max({A,B,C,D})>0){good=false;break;}
     int M=A+B+C+D;
     if(M%4){good=false;break;}
     e+=M*M;
     mean[a]=mean[a^u]=mean[a^v]=mean[a^u^v]=M;
    }
    if(!good)continue;++signok;
    energyhist[e/16]++;
    if(e!=16*64*26)continue;
    ++energy;
    array<int,256> H0{};
    for(int a=0;a<256;a++)H0[a]=mean[a];
    fw(H0);bool ok=true;int k=0;
    // Replicated M contains four copies of each 4*mean, so
    // the inverse equals its nonzero Walsh entries divided by 1024.
    for(int b=0;b<256;b++){
      if(H0[b]%1024||abs(H0[b])>1024){ok=false;break;}
      k+=H0[b]!=0;
    }
    if(ok&&k==26){
       ++rootok;cout<<"root "<<input<<' '<<u<<' '<<v<<' '<<f<<' '<<g<<'\n';
    }
   }
  }
 }
 assert(input==257&&quad==257&&plane==685419&&signok==199432&&energy==0&&rootok==0);
 assert((energyhist==map<int,int>{{2048,49344},{2176,98688},{2304,49344},{2432,2056}}));
 cout<<input<<' '<<quad<<' '<<plane<<' '<<signok<<' '<<energy<<' '<<rootok<<"\n";
 for(auto [a,b]:periods)cout<<"period "<<a<<' '<<b<<'\n';
 for(auto [a,b]:energyhist)cout<<"energy "<<a<<' '<<b<<'\n';
}
