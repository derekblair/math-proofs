#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <vector>
using U=uint32_t;
U bit(int x){return U(1)<<x;}
int pc(U x){return std::popcount(x);}
struct Plane{U p,n;};
struct Join{U p,m;};
static std::array<U,32> chars(){
 std::array<U,32> out{};for(int y=0;y<32;y++)for(int x=0;x<32;x++)if(pc(unsigned(x&y))&1)out[y]|=bit(x);
 return out;
}
static auto C=chars();
int ws(U s,U n,int y){return pc(s)-2*pc(s&(n^C[y]));}
Plane plane(U s,U n){
 Plane p{};
 for(int y=0;y<32;y++){
  int w=(ws(s,n,y)%3+3)%3;
  if(w==1)p.p|=bit(y);
  if(w==2)p.n|=bit(y);
 }
 return p;
}
U supp(Plane p){return p.p|p.n;}
Join join(Plane A,Plane B){
 U S=supp(A)|supp(B);
 return {S&~((A.p&B.n)|(A.n&B.p)),S&~((A.p&B.p)|(A.n&B.n))};
}
int zcost(U s,Join a,Join b){
 auto one=[&](U l,U r){
  U z=~s;
  return 4*pc(z)-4*(pc(z&l)+pc(z&r))+6*pc(z&l&r)+2*(pc(s&l)+pc(s&r))-3*pc(s&l&r);
 };
 return one(a.p,b.p)+one(a.m,b.m);
}
int scalar(U S,U N,U A,U to,U tm,U ts,U D,U dn){
 int z=0;
 for(int y=0;y<32;y++)for(int q=0;q<4;q++){
  int v[4]={ws(A,to,y),ws(A,tm,y),ws(A,ts,y),ws(D,dn,y)};
  int d=0;
  for(int i=0;i<4;i++)d+=(1-2*(pc(unsigned(q&i))&1))*v[i];
  int u=ws(S,N,y);z+=(u+d)%3==0;z+=(u-d)%3==0;
 }
 return z;
}
int main(int argc,char**argv){
 assert(argc>=3);
 U S=std::strtoul(argv[1],nullptr,16),N=std::strtoul(argv[2],nullptr,16),s=supp(plane(S,N));
 std::set<U> roots;
 for(int i=3;i<argc;i++)roots.insert(std::strtoul(argv[i],nullptr,16));
 uint64_t uAll=0,tAll=0,checksAll=0,hitsAll=0,scalarChecks=0;
 int overall=256;
 for(U A:roots){
  assert(pc(A)==5);U x=0;for(U b=A;b;b&=b-1)x^=std::countr_zero(b);assert(x==0);
  std::vector<std::pair<int,U>> guards;
  bool geom=true;
  for(int y=1;y<32;y++){
   int a=ws(A,0,y),l=11-std::abs(ws(S,0,y)),m=0;
   for(int h=0;h<=6;h++){
    int d=6-2*h,peak=std::max(std::abs(3*a+d),std::abs(a-d));
    int direct=0;
    for(int q=0;q<4;q++){
     int k=0;
     for(int i=0;i<4;i++)k+=(1-2*(pc(unsigned(q&i))&1))*(i==3?d:a);
     direct=std::max(direct,std::abs(k));
    }
    assert(direct==peak);
    if(peak<=l)m|=1<<h;
   }
   if(!m){geom=false;break;}
   if(m!=127)guards.emplace_back(m,C[y]);
  }
  if(!geom)continue;
  std::sort(guards.begin(),guards.end(),[](auto a,auto b){return pc(a.first)<pc(b.first);});
  std::vector<U> ors;
  for(U n=A;;n=(n-1)&A){
   if(pc(n)<=2)ors.push_back(n);
   if(!n)break;
  }
  assert(ors.size()==16);
  std::vector<Plane> os;for(U n:ors)os.push_back(plane(A,n));
  struct Triple{int i,j,k;Join p;};
  std::vector<Triple> live;
  for(int i=0;i<16;i++)for(int j=i;j<16;j++)for(int k=j;k<16;k++){
   U a=supp(os[i]),b=supp(os[j]),c=supp(os[k]),th=a&b&c;
   U tw=((a&b)|(a&c)|(b&c))^th,one=(a^b^c)^th;
   int floor=2*pc(tw)+2*pc(one&s)+pc(th&s);
   int slow=0;
   for(int y=0;y<32;y++){
    int best=8;
    for(int d=0;d<3;d++){
     int z=0,U=ws(S,N,y);
     int V[4]={ws(A,ors[i],y),ws(A,ors[j],y),ws(A,ors[k],y),d};
     for(int q=0;q<4;q++){
      int w=0;for(int j=0;j<4;j++)w+=(1-2*(pc(unsigned(q&j))&1))*V[j];
      z+=(U+w)%3==0;z+=(U-w)%3==0;
     }
     best=std::min(best,z);
    }
    slow+=best;
   }
   assert(slow==floor);
   if(floor<=12){assert(i==j&&j==k);live.push_back({i,j,k,join(os[i],os[j])});}
  }
  // Account even geometries independently, also when all odd triples fail.
  uint64_t u=0,checks=0,hits=0;int best=256;
  for(int a=0;a<32;a++)for(int b=a+1;b<32;b++)for(int c=b+1;c<32;c++)
  for(int d=c+1;d<32;d++)for(int e=d+1;e<32;e++)for(int f=e+1;f<32;f++){
   U D=bit(a)|bit(b)|bit(c)|bit(d)|bit(e)|bit(f);
   bool ok=true;for(auto [m,c]:guards)if(!(m&(1<<pc(c&D)))){ok=false;break;}
   if(!ok)continue;
   u++;
   if(live.empty())continue;
   for(U n=D;;n=(n-1)&D){
    Plane E=plane(D,n);
    std::array<Join,16> q;
    for(int k=0;k<16;k++)q[k]=join(os[k],E);
    for(auto t:live){
     int z=zcost(s,t.p,q[t.k]);
     best=std::min(best,z);checks++;
     if(checks%65521==1||z<=12){
      assert(z==scalar(S,N,A,ors[t.i],ors[t.j],ors[t.k],D,n));scalarChecks++;
     }
     if(z<=12){
      hits++;
      printf("LIVE %08x %08x %08x %08x %08x %08x %d\n",A,ors[t.i],ors[t.j],ors[t.k],D,n,z);
     }
    }
    if(!n)break;
   }
  }
  assert(checks==u*64*live.size());
  if(u)printf("%08x unsigned %llu triples %zu checks %llu min %d hits %llu\n",A,(unsigned long long)u,live.size(),
        (unsigned long long)checks,best,(unsigned long long)hits);
  uAll+=u;tAll+=live.size();checksAll+=checks;hitsAll+=hits;overall=std::min(overall,best);
 }
 assert(hitsAll==0);
 printf("TOTAL %08x/%08x roots %zu unsigned %llu triples %llu checks %llu scalar %llu best %d hits %llu\n",
 S,N,roots.size(),(unsigned long long)uAll,(unsigned long long)tAll,(unsigned long long)checksAll,
 (unsigned long long)scalarChecks,overall,(unsigned long long)hitsAll);
}
