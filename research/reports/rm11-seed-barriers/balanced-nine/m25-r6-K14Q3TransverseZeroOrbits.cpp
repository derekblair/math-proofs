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
 assert(ac==6);int p=std::atoi(av[1]),a=std::atoi(av[2]);
 assert((p==11&&(a==0||a==1))||(p==13&&a==2));
 std::ifstream base(av[3]),bank(av[4]);std::string label,line;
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
  assert(is.eof()&&j==unsigned(14-p)&&b==unsigned(3-a));++bankn;d=iv;H(d);
  // A compatible palette makes c(y)-d(y) congruent to 2 modulo 4.
  // Hence the support XORs coincide, and the relative negative parity
  // is (p-(14-p)-2)/2 modulo 2.
  int goal=(((p-(14-p)-2)/2)&1)<<6;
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
   V q=extra;H(q);const int m=p-a;
   int signedGoal=goal;for(int x=0;x<64;x++)if(extra[x])signedGoal^=x|((extra[x]<0)<<6);
   std::array<unsigned,64> ok{};
   struct Limits{std::array<int,5> low,high;};
   static std::array<std::array<std::array<Limits,14>,14>,64> T;
   const std::array<int,5> target{8*p,64*p,64*p-32*p,128*m,32*p-128*m};
   for(int y=0;y<64;y++)for(int j=0;j<=m;j++){
    int c=2*j-m+q[y],s=S(A[y]-3*(c+d[y]));
    if(s&&S(-3*(c-d[y]))==s)ok[y]|=1u<<j;
   }
   for(int y=0;y<64;y++)for(int l=0;l<=m;l++){
    Limits z{};z.low.fill(1000000);z.high.fill(-1000000);
    for(int h=l;h<=m;h++){
     if(ok[y]>>h&1){
      int c=2*h-m+q[y],sg=S(A[y]-3*(c+d[y]));
      std::array<int,5> v{sg*c,c*c,c*c-4*sg*c,A[y]*c,c*c-4*sg*c-A[y]*c};
      for(int j=0;j<5;j++){z.low[j]=std::min(z.low[j],v[j]);z.high[j]=std::max(z.high[j],v[j]);}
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
     std::array<int,5> low{},high{};
     for(int y=0;y<64;y++){
      U plus=left&pos[y],minus=left^plus;
      int v=std::popcount(plus),w=u-v,j=std::popcount(yes&pos[y]);
      int lo=std::max(0,need-w),hi=std::min(need,v);
      unsigned f=ok[y]&(((1u<<(j+hi+1))-1)^((1u<<(j+lo))-1));
      if(!f)return;
      const auto& t=T[y][j+lo][j+hi];
      for(int i=0;i<5;i++){low[i]+=t.low[i];high[i]+=t.high[i];}
      int mn=std::countr_zero(f)-j,mx=31-std::countl_zero(f)-j;
      if(!mx)del|=plus;
      if(mn==v)add|=plus;
      if(mn==need)del|=minus;
      if(mx==need-w)add|=minus;
      int mark=100*(hi-lo+1-std::popcount(f))/(hi-lo+1);
      if(mark>score&&(plus||minus)){score=mark;pick=plus?plus:minus;}
     }
     for(int i=0;i<5;i++)if(target[i]<low[i]||high[i]<target[i]){++momentReject;return;}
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
     int c=2*j-m+q[y];w[y]=S(A[y]-3*(c+d[y]));assert(w[y]);
     align+=w[y]*c;anf[y]=w[y]<0;
    }
    ++joins;if(align!=8*p)return;++mass;
    for(int b=1;b<64;b*=2)for(int x=0;x<64;x++)if(x&b)anf[x]^=anf[x^b];
    for(int x=0;x<64;x++)if(std::popcount(unsigned(x))>2&&anf[x])return;
    H(w);
    V av=extra;
    for(U s=yes;s;s&=s-1){unsigned x=std::countr_zero(s);av[x]=F[x];}
    for(int x=0;x<64;x++)if(std::abs(w[x])!=8||(av[x]&&w[x]!=8*av[x]))return;
    ++pins;std::cout<<"pin 14 64 0";
    for(int x=0;x<64;x++)if(av[x])std::cout<<' '<<x<<':'<<av[x];
    for(int x=0;x<64;x++)if(iv[x])std::cout<<' '<<(x+64)<<':'<<iv[x];
    std::cout<<'\n';
   };
   dfs(dfs,0,used);
  };
  assert(p==13&&a==2&&iv[60]==1);
  std::ifstream zeros(av[5]);assert(zeros);
  unsigned count=0;std::string ln;
  while(std::getline(zeros,ln)){
   std::istringstream is(ln);unsigned x,y;int s,t;char c,d;std::string end;
   assert(bool(is>>x>>c>>s>>y>>d>>t)&&!(is>>end));
   assert(x<y&&y<64&&!F[x]&&!F[y]&&std::abs(s)==1&&std::abs(t)==1&&c==':'&&d==':');
   extra[x]=s;extra[y]=t;pickzero(pickzero,0,0);extra[x]=extra[y]=0;++count;
  }
  std::cerr<<"active-zero orbit representatives "<<count<<'\n';
 }
 std::cerr<<"p "<<p<<" a "<<a<<" eligible fixed banks "<<bankn<<" active nodes "<<nodes
          <<" moment-reject "<<momentReject<<" parity-reject "<<parityReject<<" joins "<<joins<<" mass "<<mass<<" signed pins "<<pins<<'\n';
}
