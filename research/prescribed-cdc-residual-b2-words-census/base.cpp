#include <array>
#include <algorithm>
#include <iostream>
#include <cstdint>
#include <string>
using namespace std;
using U=uint64_t;
using Row=array<U,16>;
using T=array<Row,4>;
U sw(U x,int d) {
 if(d&1)x=((x&0x5555555555555555ull)<<1)|((x&0xaaaaaaaaaaaaaaaaull)>>1);
 if(d&2)x=((x&0x3333333333333333ull)<<2)|((x&0xccccccccccccccccull)>>2);
 if(d&4)x=((x&0x0f0f0f0f0f0f0f0full)<<4)|((x&0xf0f0f0f0f0f0f0f0ull)>>4);
 if(d&8)x=((x&0x00ff00ff00ff00ffull)<<8)|((x&0xff00ff00ff00ff00ull)>>8);
 if(d&16)x=((x&0x0000ffff0000ffffull)<<16)|((x&0xffff0000ffff0000ull)>>16);
 if(d&32)x=(x<<32)|(x>>32);
 return x;
}
T nxt(const T& cur,int x) {
 T z{};
 for(int c=1;c<=3;c++)for(int d=1;d<=3;d++)if(c!=d){
  int b=x<5?((c^d)<<(2*x)):0;
  for(int i=0;i<16;i++)z[d][i^(b>>6)]|=sw(cur[c][i],b&63);
 }
 return z;
}
bool full(const T &t,int k) {
 // A pair with an absent mark cannot have a complete split.
 for(int i=0;i<k;i++)for(int j=i+1;j<k;j++){
  int a=(1<<(2*i))^(j==5?0:(1<<(2*j)));
  int b=2*a;
  for(int c=1;c<=3;c++)for(int w=0;w<16;w++){
   U h=t[c][w];if(!h)continue;
   h&=sw(t[c][w^(a>>6)],a&63);if(!h)continue;
   h&=sw(t[c][w^(b>>6)],b&63);if(!h)continue;
   h&=sw(t[c][w^((a^b)>>6)],(a^b)&63);
   if(h)return true;
  }
 }
 return false;
}
array<int,6> first,last;
array<long long,25> live{},pruned{},total{};
string w,best;
array<int,7> maxBySupport{};
bool stopFiber;
void rec(const T &t,int k) {
 int n=w.size();++total[n];
 if(stopFiber&&full(t,k)){++pruned[n];return;}
 ++live[n];if(w.size()>best.size())best=w;maxBySupport[k]=max(maxBySupport[k],n);
 for(int x=0;x<min(k+1,6);x++){
  if(n>=2&&w[n-1]==char('0'+x)&&w[n-2]==char('0'+x))continue;
  if(x<k){
   bool bad=false;
   for(int y=0;y<k;y++)if(x!=y&&last[y]>=max(first[x],first[y])+2)bad=true;
   if(bad)continue;
  }
  int old=last[x];last[x]=n;
  if(x==k)first[x]=n;
  w+=char('0'+x);rec(nxt(t,x),k+(x==k));w.pop_back();last[x]=old;
 }
}
int main(int argc,char**) {
 stopFiber=argc>1;T t{};t[1][0]=1;rec(t,0);
 cout<<"max "<<best.size()<<" first example "<<best<<"\n";
 cout<<"max by support:";for(int k=1;k<=6;k++)cout<<" "<<maxBySupport[k];cout<<"\n";
 // End of standalone diagnostic.
 for(int i=0;i<25;i++)if(total[i])cout<<i<<" "<<total[i]<<" "<<pruned[i]<<" "<<live[i]<<"\n";
 return 0;
}
