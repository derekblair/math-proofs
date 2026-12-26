#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
int pc(int x){return popcount(unsigned(x))&1;}
int q(int a){return ((a&1)&&(a&2))^((a&4)&&(a&8))^((a>>2)&1)^((a>>3)&1);}
template<size_t N>void W(array<int,N>&v){
 for(size_t b=1;b<N;b*=2)for(size_t x=0;x<N;x++)if(!(x&b)){
  int a=v[x],c=v[x|b];v[x]=a+c;v[x|b]=a-c;
 }
}
int main(){
 // For each spatial V support and parity, list supersets of possible
 // singleton frequencies only if they contain at least 12 points.
 int mode;cin>>mode;assert(mode==0||mode==1);
 array<int,16>T{};
 size_t count=0,masked=0,tables=0;
 for(unsigned m=0;m<65536;m++){
  const int w=popcount(m); if(w%2)continue; int sz=0,P[16];
  for(int x=0;x<16;x++)if(m>>x&1)P[sz++]=x;
  assert(sz==w);
  set<unsigned long long> ok;
  for(unsigned s=0;s<(1u<<max(0,w-1));s++){
   auto t=T;
   for(int i=0;i<w;i++)t[P[i]]=i==0?1:1-2*((s>>(i-1))&1);
   W(t);unsigned b=0,d=0,e=0; unsigned long long all=0;
   for(int a=0;a<16;a++){
    int v=abs(t[a]); all|=1ULL*(v/2)<<(4*a);
    bool fit=mode==0?(v==2||v==4):(v==0||v==6||v==12);
    if(mode==0?v==4:v==12)d|=1u<<a;
    if(mode==1&&v==6)e|=1u<<a;
    if(fit)b|=1u<<a;
   }
   if(popcount(b)>=(mode==0?14:8))ok.insert(all);++tables;
  }
  if(!ok.empty()){++count;masked+=ok.size();cout<<(65535^m);for(auto b:ok)cout<<' '<<b;cout<<'\n';}
 }
 cerr<<"mode "<<mode<<" supports "<<count<<" templates "<<masked<<" global-sign tables "<<tables<<'\n';
}
