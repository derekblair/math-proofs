#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;
using Z=__uint128_t;using W=uint64_t;
struct Hash{size_t operator()(Z m)const{return hash<W>{}((W)m)^(hash<W>{}(m>>64)*0x9e3779b97f4a7c15ull);}};
enum{N=2480,H=3840};
int E0[66],E1[66],ID[12][12];
int act(int u){return u<10?(u^1):u;}
vector<array<int,6>> rows(N);
vector<uint16_t> p((size_t)N*H);
int get(int s,int i){return p[(size_t)s*N+i];}
array<uint32_t,N> masks;
array<int,N> mini;
vector<int> bins[30],sel;
vector<vector<int>> into;
int lead=0;
long long raw=0,canonical=0;
map<int,int> hist;
void cover(uint32_t todo){
 if(!todo){
   assert(++raw<=25000000);
   array<int,5> a;
   assert(sel.size()==a.size());copy(sel.begin(),sel.end(),a.begin());sort(a.begin(),a.end());
   assert(a[0]==lead);
   int stab=0;
   for(int i:a)for(int h:into[i]){
      array<int,5> b;
      for(int j=0;j<5;++j)b[j]=get(h,a[j]);
      sort(b.begin(),b.end());
      if(b<a)return;
      stab+=(b==a);
   }
   assert(stab>=1&&H%stab==0);
   ++canonical;++hist[stab];
   if(stab==1){for(int i=0;i<5;++i)cout<<(i?" ":"")<<a[i];cout<<'\n';}
   return;
 }
 int e=-1,k=100000;
 for(auto z=todo;z;z&=z-1){
     int v=__builtin_ctz(z),n=0;
     for(int i:bins[v])if(i>lead&&mini[i]>=lead&&(todo&masks[i])==masks[i])++n;
     if(!n)return;
     if(n<k){e=v;k=n;}
 }
 assert(e>=0);
 for(int i:bins[e])if(i>lead&&mini[i]>=lead&&(todo&masks[i])==masks[i]){
   sel.push_back(i);cover(todo^masks[i]);sel.pop_back();
 }
}
int main(){
 int n,h;cin>>n>>h;assert(n==N&&h==H);
 int b=0;for(int u=0;u<12;++u)for(int v=u+1;v<12;++v){ID[u][v]=ID[v][u]=b;E0[b]=u;E1[b++]=v;}
 int orb[66];fill(orb,orb+66,-1);int q=0,other[66];
 for(int i=0;i<66;++i){
  int j=ID[act(E0[i])][act(E1[i])];other[i]=j;
  if(j>i)orb[i]=orb[j]=q++;
 }
 assert(q==30);
 unordered_map<Z,int,Hash> ids;
 for(int j=0;j<N;++j){
  Z m=0,r=0;uint32_t k=0;
  for(int &i:rows[j]){
    cin>>i;assert(cin&&0<=i&&i<66&&orb[i]>=0);
    m|=(Z)1<<i;r|=(Z)1<<other[i];k|=1u<<orb[i];
  }
  assert((m&r)==0&&__builtin_popcount(k)==6);
  assert(ids.emplace(m,j).second&&ids.emplace(r,j).second);
  masks[j]=k;
  for(int i=0;i<30;++i)if(k>>i&1)bins[i].push_back(j);
  mini[j]=j;
 }
 int eq=0;
 for(int k=0;k<H;++k){
    int map[12],t[66];for(int &a:map)cin>>a;
    for(int e=0;e<66;++e)t[e]=ID[map[E0[e]]][map[E1[e]]];
    bool same=true;
    for(int i=0;i<N;++i){
       Z z=0;for(int e:rows[i])z|=(Z)1<<t[e];
       int j=ids.at(z);p[(size_t)k*N+i]=j;
       mini[i]=min(mini[i],j);same&=(i==j);
    }
    eq+=same;
 }
 assert(eq==1);
 int leads=0;
 for(lead=0;lead<N;++lead)if(mini[lead]==lead){
   ++leads;
   into.assign(N,{});
   for(int h=0;h<H;++h){
     for(int i=lead;i<N;++i)if(get(h,i)==lead){into[i].push_back(h);break;}
   }
   sel={lead};cover(((1u<<30)-1)^masks[lead]);
 }
 cerr<<"lead types "<<leads<<" visited "<<raw<<" normalizer orbits "<<canonical<<'\n';
 W r=0;for(auto [s,k]:hist){cerr<<"stabilizer "<<s<<": "<<k<<'\n';r+=(W)k*(H/s);}
 cerr<<"labeled "<<r<<'\n';
 assert(canonical==5676);
}
