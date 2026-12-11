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
struct Signed{U n;Plane x;};
std::vector<Signed> gauge(U S){
 std::vector<Signed> a;for(U n=S;;n=(n-1)&S){if(pc(n)<=2)a.push_back({n,plane(S,n)});if(!n)break;}assert(a.size()==16);return a;
}
int main(int argc,char** argv){
 assert(argc>=4);
 U S=std::strtoul(argv[1],nullptr,16),N=std::strtoul(argv[2],nullptr,16);U U0=supp(plane(S,N));
 std::set<U> roots;
 for(int i=3;i<argc;i++)roots.insert(std::strtoul(argv[i],nullptr,16));
 struct Cell{U spatial;std::array<short,32> w;std::vector<Signed> signs;};
 std::vector<Cell> cells;
 std::array<int,32> lim{};
 for(int y=1;y<32;y++)lim[y]=11-std::abs(ws(S,0,y));
 for(int a=0;a<32;a++)for(int b=a+1;b<32;b++)for(int c=b+1;c<32;c++)for(int d=c+1;d<32;d++){
  int e=a^b^c^d;if(e<=d)continue;
  U B=bit(a)|bit(b)|bit(c)|bit(d)|bit(e);
  Cell z{};z.spatial=B;
  for(int y=0;y<32;y++)z.w[y]=ws(B,0,y);
  z.signs=gauge(B);cells.push_back(std::move(z));
 }
 assert(cells.size()==6293);
 uint64_t liveAll=0,tripAll=0,geomAll=0,checkAll=0,scalarAll=0,hitAll=0;
 int bestAll=256;
 std::vector<U> all6;
 for(int a=0;a<32;a++)for(int b=a+1;b<32;b++)for(int c=b+1;c<32;c++)
 for(int d=c+1;d<32;d++)for(int e=d+1;e<32;e++)for(int f=e+1;f<32;f++)
  all6.push_back(bit(a)|bit(b)|bit(c)|bit(d)|bit(e)|bit(f));
 assert(all6.size()==906192);
 for(U A:roots){
  assert(pc(A)==5);
  std::array<int,32> aa{};
  for(int y=0;y<32;y++)aa[y]=ws(A,0,y);
  unsigned allow[32][3]{};
  bool viable=true;
  for(int y=1;y<32;y++){
   for(int j=0;j<3;j++)for(int h=0;h<=6;h++){
    int b=j*4-3,d=6-2*h;
    if(std::max(2*std::abs(aa[y])+std::abs(b+d),std::abs(b-d))<=lim[y])allow[y][j]|=1<<h;
   }
   if(!(allow[y][0]||allow[y][1]||allow[y][2]))viable=false;
  }
  if(!viable)continue;
  auto as=gauge(A);uint64_t left=0,live=0,trips=0,unequal=0,offs=0,checks=0,hits=0,scalarTests=0;int best=256;
  for(const auto&B:cells){
   if(B.spatial==A)continue;
   bool allowed=true;
   for(int y=1;y<32;y++)if(!allow[y][(B.w[y]+3)/4]){allowed=false;break;}
   if(!allowed)continue;
   left++;
   struct Triple{int i,j,k;Join p;};std::vector<Triple>T;
   for(int i=0;i<16;i++)for(int j=i;j<16;j++)for(int t=0;t<16;t++){
    U a=supp(as[i].x),b=supp(as[j].x),c=supp(B.signs[t].x),th=a&b&c;
    U tw=((a&b)|(a&c)|(b&c))^th,one=(a^b^c)^th;
    int floor=2*pc(tw)+2*pc(one&U0)+pc(th&U0);
    if(floor<=12){T.push_back({i,j,t,join(as[i].x,as[j].x)});unequal+=i!=j;}
   }
   if(T.empty())continue;
   live++;trips+=T.size();
   std::vector<std::pair<int,U>> guards;
   for(int y=1;y<32;y++)if(allow[y][(B.w[y]+3)/4]!=127)
    guards.emplace_back(allow[y][(B.w[y]+3)/4],C[y]);
   std::sort(guards.begin(),guards.end(),[](auto a,auto b){return pc(a.first)<pc(b.first);});
   for(U D:all6){
    bool ok=true;for(auto [m,c]:guards)if(!(m&(1<<pc(c&D)))){ok=false;break;}
    if(!ok)continue;
    offs++;
    if(offs%45521==1){
     for(int y=1;y<32;y++)for(int q=0;q<4;q++){
      int v[4]={aa[y],aa[y],B.w[y],ws(D,0,y)},w=0;
      for(int t=0;t<4;t++)w+=(1-2*(pc(unsigned(q&t))&1))*v[t];
      assert(std::abs(w)<=lim[y]);
     }
    }
    for(U n=D;;n=(n-1)&D){
     Plane E=plane(D,n);
     std::array<Join,16> j;
     for(int k=0;k<16;k++)j[k]=join(B.signs[k].x,E);
     for(auto t:T){
      int z=zcost(U0,t.p,j[t.k]);
      best=std::min(best,z);checks++;
      if(checks%65521==1||z<=12){
       // The scalar check here allows the third odd support to differ.
       int zz=0;
       for(int y=0;y<32;y++)for(int q=0;q<4;q++){
        int vals[4]={ws(A,as[t.i].n,y),ws(A,as[t.j].n,y),ws(B.spatial,B.signs[t.k].n,y),ws(D,n,y)};
        int w=0;for(int v=0;v<4;v++)w+=(1-2*(pc(unsigned(q&v))&1))*vals[v];
        int U=ws(S,N,y);zz+=(U+w)%3==0;zz+=(U-w)%3==0;
       }
       assert(zz==z);scalarTests++;
      }
      if(z<=12){hits++;printf("LIVE %08x %08x %08x %08x %08x %08x %08x %d\n",A,as[t.i].n,as[t.j].n,B.spatial,B.signs[t.k].n,D,n,z);}
     }
     if(!n)break;
    }
   }
  }
  printf("ROOT %08x local %llu live %llu triples %llu unequal %llu geom %llu checks %llu scalar %llu best %d hits %llu\n",A,
   (unsigned long long)left,(unsigned long long)live,(unsigned long long)trips,(unsigned long long)unequal,
   (unsigned long long)offs,(unsigned long long)checks,(unsigned long long)scalarTests,best,(unsigned long long)hits);
  fflush(stdout);liveAll+=live;tripAll+=trips;geomAll+=offs;checkAll+=checks;scalarAll+=scalarTests;
  bestAll=std::min(bestAll,best);hitAll+=hits;
 }
 printf("TOTAL %08x/%08x roots %zu local-geometries %llu triples %llu even-geometries %llu checks %llu scalar %llu best %d hits %llu\n",
 S,N,roots.size(),(unsigned long long)liveAll,(unsigned long long)tripAll,(unsigned long long)geomAll,(unsigned long long)checkAll,
 (unsigned long long)scalarAll,bestAll,(unsigned long long)hitAll);
 return hitAll?1:0;
}
