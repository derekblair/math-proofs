#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <map>
#include <cstring>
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
 assert(argc==3||argc==5);
 int from=argc==5?std::atoi(argv[3]):0;
 int upto=argc==5?std::atoi(argv[4]):2147483647;
 assert(0<=from&&from<upto);
 U S=std::strtoul(argv[1],nullptr,16),N=std::strtoul(argv[2],nullptr,16),US=supp(plane(S,N));
 using M=std::array<U,3>;
 std::map<M,std::set<M>> entries;
 U a,an,b,bn,c,cn;uint64_t raw=0;
 while(std::scanf("%x %x %x %x %x %x",&a,&an,&b,&bn,&c,&cn)==6){
  assert(pc(a)==5&&pc(b)==5&&pc(c)==5&&a!=b&&a!=c&&b!=c);
  assert(!(an&~a)&&!(bn&~b)&&!(cn&~c)&&pc(an)<=2&&pc(bn)<=2&&pc(cn)<=2);
  std::array<std::pair<U,U>,3> t={{{a,an},{b,bn},{c,cn}}};std::sort(t.begin(),t.end());
  entries[{t[0].first,t[1].first,t[2].first}].insert({t[0].second,t[1].second,t[2].second});
  raw++;
 }
 assert(std::feof(stdin));
 std::vector<U> all6;
 for(int a=0;a<32;a++)for(int b=a+1;b<32;b++)for(int c=b+1;c<32;c++)
 for(int d=c+1;d<32;d++)for(int e=d+1;e<32;e++)for(int f=e+1;f<32;f++)
  all6.push_back(bit(a)|bit(b)|bit(c)|bit(d)|bit(e)|bit(f));
 assert(all6.size()==906192);
 struct Signed{Join p;Plane c;M n;};
 uint64_t unique=0,geom=0,checks=0,hits=0,scalarChecks=0,terminal=0,liveGeom=0;
 int best=256;
 unsigned index=0;
 for(const auto &[k,v]:entries){
  unsigned i=index++;if(i<unsigned(from)||i>=unsigned(upto))continue;
  std::vector<std::pair<int,U>> guards;
  for(int y=1;y<32;y++){
   int a=ws(k[0],0,y),b=ws(k[1],0,y),c=ws(k[2],0,y),L=11-std::abs(ws(S,0,y)),yes=0;
   for(int h=0;h<=6;h++){
    int d=6-2*h,limit=std::max(std::abs(a+b)+std::abs(c+d),std::abs(a-b)+std::abs(c-d));
    if(limit<=L)yes|=1<<h;
   }
   assert(yes);
   if(yes!=127)guards.emplace_back(yes,C[y]);
  }
  std::sort(guards.begin(),guards.end(),[](auto l,auto r){return pc(l.first)<pc(r.first);});
  std::vector<Signed> ts;
  for(auto n:v)ts.push_back({join(plane(k[0],n[0]),plane(k[1],n[1])),plane(k[2],n[2]),n});
  unique+=ts.size();
  uint64_t geometry=0,start=checks;
  for(U D:all6){
   bool ok=true;for(auto [m,c]:guards)if(!(m&(1<<pc(c&D)))){ok=false;break;}
   if(!ok)continue;
   geometry++;
   std::array<int,6> bits{};
   unsigned m=0;for(U d=D;d;d&=d-1)bits[m++]=std::countr_zero(d);
   assert(m==6);
   Plane E=plane(D,0);U n=0;
   for(unsigned step=0;step<64;step++){
    if(step){
     int x=bits[std::countr_zero(step)];U xbit=bit(x);
     U minus=(n&xbit)?~C[x]:C[x],plus=~minus,zero=~(E.p|E.n);
     E={(zero&plus)|(E.n&minus),(zero&minus)|(E.p&plus)};n^=xbit;
    }
    if((geometry<3)||(geometry%997==0&&step%13==0)){
     auto scalar=plane(D,n);assert(E.p==scalar.p&&E.n==scalar.n);
    }
    for(auto t:ts){
     int z=zcost(US,t.p,join(t.c,E));checks++;best=std::min(best,z);
     if(checks%131071==1||z<=12){
      int count=0;
      for(int y=0;y<32;y++)for(int q=0;q<4;q++){
       int w=0;
       for(int i=0;i<4;i++)w+=(1-2*(pc(unsigned(i&q))&1))*ws(i==3?D:k[i],i==3?n:t.n[i],y);
       int U=ws(S,N,y);count+=(U+w)%3==0;count+=(U-w)%3==0;
      }
      assert(count==z);scalarChecks++;
     }
     if(z<=12){hits++;printf("LIVE %08x %08x %08x %08x %08x %08x %08x %08x %d\n",k[0],t.n[0],k[1],t.n[1],k[2],t.n[2],D,n,z);}
    }
   }
  }
  assert(checks-start==geometry*64*ts.size());geom+=geometry;liveGeom+=geometry!=0;terminal++;
  if(terminal%100==0){fprintf(stderr,"partial %llu/%zu checks %llu\n",(unsigned long long)terminal,entries.size(),(unsigned long long)checks);}
 }
 if(argc==5)printf("SHARD %d %u of %zu tested %llu\n",from,
  std::min(unsigned(upto),unsigned(entries.size())),entries.size(),(unsigned long long)terminal);
 printf("TOTAL %08x/%08x raw %llu distinct odd-sign triples %llu odd geometries %zu extensible unsigned %llu even geometries %llu full checks %llu scalar %llu best %d hits %llu\n",
 S,N,(unsigned long long)raw,(unsigned long long)unique,entries.size(),(unsigned long long)liveGeom,
 (unsigned long long)geom,(unsigned long long)checks,(unsigned long long)scalarChecks,best,(unsigned long long)hits);
 return hits?1:0;
}
