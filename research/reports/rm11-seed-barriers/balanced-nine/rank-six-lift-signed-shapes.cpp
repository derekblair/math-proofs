#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;
using U=uint32_t;
using V=uint64_t;
struct Bits{U p,n;};
Bits upd(Bits a,U m){U z=~(a.p|a.n);return {(z&~m)|(a.n&m),(a.p&~m)|(z&m)};}
struct Shape{U support,neg;};
using Bank=unordered_map<U,vector<Shape>>;
array<U,32>M{};
array<Bank,33>C;
array<vector<pair<U,unsigned>>,33> small;
int main(int argc,char**argv){
 assert(argc==3);
 const int t=atoi(argv[1]),w=atoi(argv[2]),n=t-w;
 assert(t>=16&&t<=20&&w>=0&&w<=8);
 using Row=array<int,64>;
 struct Form{V q,phase;};
 array<V,64> C6{};
 array<unsigned,64> pm{};
 for(int x=0;x<64;x++){
  int k=0;
  for(int i=0;i<6;i++)for(int j=i+1;j<6;j++,k++)if((x>>i&1)&&(x>>j&1))pm[x]|=1u<<k;
  for(int y=0;y<64;y++)if(popcount(unsigned(x&y))&1)C6[x]|=1ull<<y;
 }
 vector<Form> forms;
 for(unsigned u=0;u<(1u<<15);u++){
  array<int,6> g{};int k=0;
  for(int i=0;i<6;i++)for(int j=i+1;j<6;j++,k++)if(u>>k&1){g[i]|=1u<<j;g[j]|=1u<<i;}
  V seen=0,q=0,z=0;
  for(int x=0;x<64;x++){
   int y=0;for(int i=0;i<6;i++)y|=(popcount(unsigned(x&g[i]))&1)<<i;
   seen|=1ull<<y;
   if(popcount(pm[x]&u)&1){q|=1ull<<x;z|=1ull<<y;}
  }
  if(seen!=~0ull)continue;
  if(popcount(q)>32)z=~z;
  forms.push_back({q,z});
 }
 assert(forms.size()==13888);
 vector<V> phases;
 const V basic=1ull|(1ull<<1)|(1ull<<2)|(1ull<<4)|(1ull<<8)|(1ull<<16)|(1ull<<32);
 for(int a=0;a<128;a++){
  V H=C6[a%64]^(a>=64?~0ull:0ull);
  if(popcount(H&basic)<=w)phases.push_back(H);
 }
 set<Row> roots;
 V lifted=0,real=0;
 for(V T,D;cin>>T>>D;){
  assert(popcount(T)==n&&(T&basic)==basic&&!(D&basic));
  for(auto [q,phase]:forms)for(V h:phases){
   V marks=(D^q^h)&T;
   if(popcount(marks)!=w)continue;
   lifted++;
   Row means{};bool ok=true;
   for(int j=0;j<64;j++){
    V y=q^C6[j];int z=t-2*(popcount(y&T)+popcount(y&marks));
    means[j]=-8+((phase>>j&1)?-z:z);
    if(means[j]<-14){ok=false;break;}
   }
   if(ok){real++;roots.insert(means);}
  }
  }
 cerr<<lifted<<" Gram lifts, "<<real<<" real, "<<roots.size()<<" distinct profiles"<<endl;
 for(auto y:roots){for(int a:y)cout<<a<<' ';cout<<'\n';}
}
