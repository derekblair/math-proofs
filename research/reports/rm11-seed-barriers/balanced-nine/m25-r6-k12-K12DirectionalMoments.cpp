#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using Vec=std::array<int,6>;
int chi(int x,int y){return std::popcount(unsigned(x&y))&1?-1:1;}
int S(int v){for(int t:{6,-2,-10,-18}){if(v==t)return 1;if(v==-t)return -1;}return 0;}
struct Ray{int z,h,e,zeros;std::array<int,64> Y{},A0{},A1{},pos0{},neg0{},pos1{},neg1{};};
int main(int ac,char**av){
 assert(ac==6);int q=std::stoi(av[1]),m=12-q;
 int lo=std::stoi(av[4]),hi=std::stoi(av[5]);assert(2<=q&&q<=6&&0<=lo&&lo<=hi);
 std::ifstream base(av[2]),atlas(av[3]);assert(base&&atlas);
 std::string rep;assert(bool(base>>rep)&&rep=="rep");
 std::array<int,128> F{},A{};
 for(int i=0;i<64;i++)assert(bool(base>>F[i]));
 for(int i=64;i<128;i++)F[i]=F[i&63];
 for(int i=0;i<64;i++)assert(bool(base>>A[i]));
 std::vector<Ray> rays;
 const int threshold=6+4*q;
 for(int z=1;z<128;z++)for(int h=0;h<=1;h++){
  int e=1-2*h,zeros=0;for(int x=0;x<128;x++)zeros+=!F[x]&&chi(x,z)!=e;
  if(zeros<threshold)continue;
  Ray r{z,h,e,zeros};
  int n=0;for(int y=0;y<128;y++)if(y<(y^z)){
   r.Y[n]=y;r.A0[n]=(A[y]+e*A[y^z])/2;r.A1[n]=(A[y]-e*A[y^z])/2;
   assert(2*r.A0[n]==A[y]+e*A[y^z]&&2*r.A1[n]==A[y]-e*A[y^z]);
   for(int x=0;x<128;x++)if(F[x]){
    int f=F[x]*chi(x,y),a=chi(x,z)==e;
    if(a){if(f==1)r.pos0[n]++;else r.neg0[n]++;}
    else{if(f==1)r.pos1[n]++;else r.neg1[n]++;}
   }n++;
  }assert(n==64);rays.push_back(r);
 }
 std::array<std::array<int,128>,128> C;
 for(int x=0;x<128;x++)for(int y=0;y<128;y++)C[x][y]=chi(x,y);
 int id,done=0,live=0,closed=0;unsigned long long modes=0,feasible=0,localFail=0,momentFail=0;
 int last=-1;
 while(atlas>>id&&id<hi){
  assert(id==last+1);last=id;
  std::vector<std::pair<int,int>> fixed;
  for(int j=0;j<q;j++){int x,s;assert(bool(atlas>>x>>s)&&0<=x&&x<128&&!F[x]&&abs(s)==1);fixed.emplace_back(x,s);}
  int weight;assert(bool(atlas>>weight)&&weight>=0);
  if(id<lo)continue;
  done++;auto B=A;
  for(auto [x,s]:fixed)for(int y=0;y<128;y++)B[y]-=3*s*C[x][y];
  int good=0;
  for(const auto& r:rays){
   std::array<int,64> Za{};int qa=0;
   for(auto [x,s]:fixed)if(C[x][r.z]==r.e){qa++;for(int i=0;i<64;i++)Za[i]+=s*C[x][r.Y[i]];}
   for(int p=std::max(0,m+threshold-r.zeros);p<=m;p++){
    int dmax=m-p;modes++;
    if(p>r.pos0[0]+r.neg0[0]||dmax>r.pos1[0]+r.neg1[0]){localFail++;continue;}
    Vec target{64*p,64*dmax,8*p,8*qa,64*p,64*dmax};
    Vec sumLo{},sumHi{};
    bool legal=true;
    for(int i=0;i<64;i++){
     int y=r.Y[i];Vec mn{},mx{};mn.fill(100000);mx.fill(-100000);
     bool some=false;
     for(int a=std::max(0,p-r.neg0[i]);a<=std::min(p,r.pos0[i]);a++)for(int b=std::max(0,dmax-r.neg1[i]);b<=std::min(dmax,r.pos1[i]);b++){
      int c=2*a-p,d=2*b-dmax,s=S(B[y]-3*(c+d));
      if(!s||S(B[y^r.z]-3*r.e*(c-d))!=r.e*s)continue;
      some=true;
      Vec v{c*c,d*d,s*c,s*Za[i],r.A0[i]*c,r.A1[i]*d};
      for(int j=0;j<6;j++){mn[j]=std::min(mn[j],v[j]);mx[j]=std::max(mx[j],v[j]);}
     }
     if(!some){localFail++;legal=false;break;}
     for(int j=0;j<6;j++){sumLo[j]+=mn[j];sumHi[j]+=mx[j];}
    }
    if(!legal)continue;
    for(int j=0;j<6;j++)if(target[j]<sumLo[j]||target[j]>sumHi[j]){legal=false;break;}
    if(!legal){momentFail++;continue;}
    good++;feasible++;
    if(getenv("PRINT_MODES"))std::cout<<"mode "<<id<<' '<<r.z<<' '<<r.h<<' '<<p<<'\n';
   }
  }
  if(good){live++;std::cout<<"live "<<id<<' '<<good<<'\n';}
  else{closed++;std::cout<<"excluded "<<id<<'\n';}
 }
 assert(done==hi-lo&&done==closed+live&&modes==localFail+momentFail+feasible);
 std::cerr<<"quota "<<q<<" rays "<<rays.size()<<" charts "<<done<<" modes "<<modes<<" palette-no "<<localFail<<" moments-no "<<momentFail<<" kept "<<feasible<<" live "<<live<<" excluded "<<closed<<'\n';
}
