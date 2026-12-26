#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>

using U=std::uint64_t;
using V=std::array<int,64>;
int S(int a){for(int b:{6,-2,-10,-18}){if(a==b)return 1;if(a==-b)return -1;}return 0;}
int C(int x,int y){return 1-2*(std::popcount(unsigned(x&y))&1);}
void H(V& a){for(int b=1;b<64;b*=2)for(int x=0;x<64;x++)if(!(x&b)){
 int g=a[x],h=a[x|b];a[x]=g+h;a[x|b]=g-h;}}
int main(int ac,char**av){
 assert(ac==8||ac==9);
 const int K=std::atoi(av[1]),Q=std::atoi(av[2]),p=std::atoi(av[3]),a0=std::atoi(av[4]),side=std::atoi(av[5]);
 const int n=K-p,b0=Q-a0;
 assert(K%2==0&&8<=K&&K<=18&&0<=a0&&a0<=p&&0<=b0&&b0<=n&&(side==0||side==1));
 assert((p-n-2)%2==0);
 const int fixed=side?p:n, fz=side?a0:b0, var=K-fixed, a=Q-fz;
 std::ifstream base(av[6]),bank(av[7]);std::string label,line;
 assert(bool(base>>label)&&label=="rep"&&bank);
 V F{},A{};U used=0;std::array<U,64> pos{};
 for(int x=0;x<64;x++){
  assert(bool(base>>F[x])&&std::abs(F[x])<=1);
  if(!F[x])continue;
  used|=U(1)<<x;
  for(int y=0;y<64;y++)if(F[x]*C(x,y)==1)pos[y]|=U(1)<<x;
 }
 for(int& x:A)assert(bool(base>>x));
 unsigned long long nodes=0,bankn=0,joins=0,mass=0,pins=0,parityReject=0,momentReject=0;
 while(std::getline(bank,line)){
  V iv{},extra{},d{};unsigned j=0,b=0;
  std::istringstream is(line);int x,t;char delim;
  while(is>>x>>delim>>t){
   assert(0<=x&&x<64&&delim==':'&&std::abs(t)==1&&iv[x]==0&&(!F[x]||F[x]==t));
   iv[x]=t;j++;b+=!F[x];
  }
  assert(is.eof()&&j==unsigned(fixed)&&b==unsigned(fz));++bankn;d=iv;H(d);
  // A compatible palette makes c(y)-d(y) congruent to 2 modulo 4.
  // Hence the support XORs coincide, and the relative negative parity
  // is (p-(14-p)-2)/2 modulo 2.
  int goal=(((p-n-2)/2)&1)<<6;
  for(int x=0;x<64;x++)if(iv[x])goal^=x|((iv[x]<0)<<6);
  auto key=[&](int x){return x|((F[x]<0)<<6);};
  auto code=[&](U mask){
   int sig=0;for(;mask;mask&=mask-1)sig^=key(std::countr_zero(mask));
   return sig;
  };
  auto pickzero=[&](auto zero,U rem,int zleft)->void{
   if(zleft){
    while(std::popcount(rem)>=zleft){
     unsigned x=std::countr_zero(rem);rem&=rem-1;
     for(int s:{-1,1}){extra[x]=s;zero(zero,rem,zleft-1);}
     extra[x]=0;
    }
    return;
   }
   V q=extra;H(q);const int m=var-a;
   int signedGoal=goal;for(int x=0;x<64;x++)if(extra[x])signedGoal^=x|((extra[x]<0)<<6);
   std::array<unsigned,64> ok{};
   struct Limits{std::array<int,7> low,high;};
   static std::array<std::array<std::array<Limits,19>,19>,64> T;
   const std::array<int,7> target{8*p,64*p,64*n,32*p,
                                   128*(p-a0),128*(n-b0),32*p-128*(p-a0)};
   for(int y=0;y<64;y++)for(int j=0;j<=m;j++){
    int v=2*j-m+q[y],ac=side?d[y]:v,dc=side?v:d[y],s=S(A[y]-3*(ac+dc));
    if(s&&S(-3*(ac-dc))==s)ok[y]|=1u<<j;
   }
   for(int y=0;y<64;y++)for(int l=0;l<=m;l++){
    Limits z{};z.low.fill(1000000);z.high.fill(-1000000);
    for(int h=l;h<=m;h++){
     if(ok[y]>>h&1){
      int v0=2*h-m+q[y],ac=side?d[y]:v0,dc=side?v0:d[y],sg=S(A[y]-3*(ac+dc));
      std::array<int,7> v{sg*ac,ac*ac,dc*dc,ac*ac-4*sg*ac,A[y]*ac,A[y]*dc,ac*ac-4*sg*ac-A[y]*ac};
      for(int j=0;j<7;j++){z.low[j]=std::min(z.low[j],v[j]);z.high[j]=std::max(z.high[j],v[j]);}
     }
     T[y][l][h]=z;
    }
   }
   auto dfs=[&](auto rec,U yes,U left)->void{
    ++nodes;U pick=0;
    for(;;){
     const int u=std::popcount(left),need=m-std::popcount(yes);
     if(need<0||need>u)return;
     if(!need||need==u){if(need)yes|=left;left=0;break;}
     U add=0,del=0;int score=-1;
     std::array<int,7> low{},high{};
     for(int y=0;y<64;y++){
      U plus=left&pos[y],minus=left^plus;
      int v=std::popcount(plus),w=u-v,j=std::popcount(yes&pos[y]);
      int lo=std::max(0,need-w),hi=std::min(need,v);
      unsigned f=ok[y]&(((1u<<(j+hi+1))-1)^((1u<<(j+lo))-1));
      if(!f)return;
      const auto& t=T[y][j+lo][j+hi];
      for(int i=0;i<7;i++){low[i]+=t.low[i];high[i]+=t.high[i];}
      int mn=std::countr_zero(f)-j,mx=31-std::countl_zero(f)-j;
      if(!mx)del|=plus;
      if(mn==v)add|=plus;
      if(mn==need)del|=minus;
      if(mx==need-w)add|=minus;
      int mark=100*(hi-lo+1-std::popcount(f))/(hi-lo+1);
      if(mark>score&&(plus||minus)){score=mark;pick=plus?plus:minus;}
     }
     for(int i=0;i<7;i++)if(target[i]<low[i]||high[i]<target[i]){++momentReject;return;}
     if(add&del)return;
     if(!(add|del))break;
     yes|=add;left&=~(add|del);
    }
    if(left){
     const int u=std::popcount(left),need=m-std::popcount(yes);
     const int req=signedGoal^code(yes);
     if(need<=2||u-need<=2){
      const bool flip=u-need<need;
      const int k=flip?u-need:need, exact=flip?(req^code(left)):req;
      if(!k){if(!exact)rec(rec,flip?yes|left:yes,0);return;}
      for(U xs=left;xs;xs&=xs-1){
       int x=std::countr_zero(xs);U take=U(1)<<x;
       if(k==1){if(key(x)==exact)rec(rec,flip?yes|(left^take):yes|take,0);continue;}
       int y=(exact^key(x))&63;
       if(y<=x||!((left>>y)&1)||(key(x)^key(y))!=exact)continue;
       take|=U(1)<<y;
       rec(rec,flip?yes|(left^take):yes|take,0);
      }
      return;
     }
     std::array<int,8> bas{};
     for(U xs=left;xs;xs&=xs-1){
      int v=key(std::countr_zero(xs))|128;
      while(v){int b=std::countr_zero(unsigned(v));if(!bas[b]){bas[b]=v;break;}v^=bas[b];}
     }
     for(int v=req|((need&1)<<7);v;){
      int b=std::countr_zero(unsigned(v));if(!bas[b]){++parityReject;return;}v^=bas[b];
     }
     U bit=(pick?pick:left);bit&=-bit;
     rec(rec,yes,left^bit);rec(rec,yes|bit,left^bit);return;
    }
    if(code(yes)!=signedGoal){++parityReject;return;}
    V w{},anf{};int align=0;
    for(int y=0;y<64;y++){
     int j=std::popcount(yes&pos[y]);if(!(ok[y]>>j&1))return;
     int v=2*j-m+q[y],ac=side?d[y]:v,dc=side?v:d[y];
     w[y]=S(A[y]-3*(ac+dc));assert(w[y]);
     align+=w[y]*ac;anf[y]=w[y]<0;
    }
    ++joins;if(align!=8*p)return;++mass;
    for(int b=1;b<64;b*=2)for(int x=0;x<64;x++)if(x&b)anf[x]^=anf[x^b];
    for(int x=0;x<64;x++)if(std::popcount(unsigned(x))>2&&anf[x])return;
    H(w);
    V av=extra;
    for(U s=yes;s;s&=s-1){unsigned x=std::countr_zero(s);av[x]=F[x];}
    const V& active=side?iv:av;const V& inactive=side?av:iv;
    for(int x=0;x<64;x++)if(std::abs(w[x])!=8||(active[x]&&w[x]!=8*active[x]))return;
    ++pins;std::cout<<"pin "<<K<<" 64 0";
    for(int x=0;x<64;x++)if(active[x])std::cout<<' '<<x<<':'<<active[x];
    for(int x=0;x<64;x++)if(inactive[x])std::cout<<' '<<(x+64)<<':'<<inactive[x];
    std::cout<<'\n';
   };
   dfs(dfs,0,used);
  };
  if(ac==8)pickzero(pickzero,~used,a);
  else{
   assert(!side&&n==1&&p==13&&iv[60]==1&&(a==1||a==2));
   std::ifstream zs(av[8]);assert(zs);
   int count=0;std::string line;
   while(std::getline(zs,line)){
    std::istringstream is(line);int last=-1,cnt=0,x,t;char sep;
    while(is>>x>>sep>>t){
     assert(last<x&&x<64&&sep==':'&&std::abs(t)==1&&!F[x]);
     extra[x]=t;last=x;++cnt;
    }
    assert(is.eof()&&cnt==a);
    pickzero(pickzero,0,0);extra={};++count;
   }
   assert(count==(a==1?8:46));
   std::cerr<<"active-zero orbit representatives "<<count<<'\n';
  }
 }
 std::cerr<<"p "<<p<<" a "<<a0<<" eligible fixed banks "<<bankn<<" active nodes "<<nodes
          <<" moment-reject "<<momentReject<<" parity-reject "<<parityReject<<" joins "<<joins<<" mass "<<mass<<" signed pins "<<pins<<'\n';
}
