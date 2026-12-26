#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <set>
using namespace std;
using U=uint64_t;
using Y=array<int,64>;
using V=array<unsigned char,64>;
constexpr int inf=100;
int main(int argc,char**argv){
 assert(argc==3);
 int b=atoi(argv[1]),cap=atoi(argv[2]);
 assert(0<=cap&&cap<=6);
 array<array<int,65>,13> cost;
 for(auto &v:cost)v.fill(inf);
 for(int m=0;m<256;m++){
  array<int,4> x;
  int k=0;
  for(int j=0;j<4;j++){const int d=(m>>(2*j))&3;x[j]=-14+8*d;k+=d==1||d==2;}
  int y=(x[0]+x[1]+x[2]+x[3])/4;
  bool active=(y+8)%3;
  for(int mask=1;mask<4;mask++){
   int f=0;for(int j=0;j<4;j++)f+=(popcount(unsigned(mask&j))%2?-1:1)*x[j];
   int d=abs(f)/4;
   int &v=cost[(y+14)/2][d];v=min(v,k-int(active));
  }
 }
 array<U,64> chi{};
 for(int a=0;a<64;a++)for(int x=0;x<64;x++)
  if(popcount(unsigned(a&x))%2)chi[a]|=1ull<<x;
 Y x;
 for(int roots=1;cin>>x[0];roots++){
  for(int j=1;j<64;j++)cin>>x[j];
  U possible=0,forced=0,outside=0;
  for(int i=0;i<64;i++){
   if((x[i]+8)%3){possible|=1ull<<i;bool canzero=false;for(int j=0;j<=64;j+=3)canzero|=cost[(x[i]+14)/2][j]!=inf;if(!canzero)forced|=1ull<<i;}
   else if(x[i]==-8||x[i]==-2||x[i]==4)outside|=1ull<<i;
  }
  assert(popcount(possible)<=8);
  U tries=0,passed=0;
  set<V> profiles;
  auto scan=[&](U s){
   array<unsigned,7> basis{};
   U free=0;
   for(U S=s;S;S&=S-1){
    int j=countr_zero(S);
    unsigned v=64|j;
    for(int i=6;i>=0;i--)if(v>>i&1){
     if(basis[i])v^=basis[i];
     else{basis[i]=v;break;}
    }
    if(!v)free|=1ull<<j;
   }
   const int n=popcount(s);
   for(U f=free;;f=(f-1)&free){
    ++tries;
    Y h{};
    for(int a=0;a<64;a++)h[a]=(n-2*popcount(s&(f^chi[a]))+130)%3-1;
    if(count_if(h.begin(),h.end(),[](int v){return v!=0;})%2==0){
     for(int bit=1;bit<64;bit*=2)for(int a=0;a<64;a++)if(!(a&bit)){
      int l=h[a],r=h[a|bit];h[a]=l+r;h[a|bit]=l-r;
     }
     int k=0;V p{};
     for(int a=0;a<64&&k<=b;a++){
      p[a]=abs(h[a]);k+=cost[(x[a]+14)/2][p[a]];
     }
     if(k<=b){++passed;profiles.insert(p);}
    }
    if(!f)break;
   }
  };
  function<void(U,U,int)> walk=[&](U E,U t,int d){
   const U opt=possible^forced;
   for(U s=opt;;s=(s-1)&opt){
    scan(s|forced|t);if(!s)break;
   }
   if(!d)return;
   for(;E;E&=E-1)walk(E&(E-1),t|(E&-E),d-1);
  };
  walk(outside,0,cap);
  for(const auto &p:profiles){
   int e=0,wt=0,k=0;
   for(int a=0;a<64;a++){if((x[a]+8)%3==0&&p[a]%3)e++;wt+=p[a]*p[a];k+=cost[(x[a]+14)/2][p[a]];}
   cout<<"row "<<e<<' '<<wt/64<<' '<<k;
   for(int i:p)cout<<' '<<i;
   cout<<endl;
  }
  cout<<roots<<" normalized sign tests "<<tries<<" accepted "<<passed<<" distinct "<<profiles.size()<<endl;
 }
}
