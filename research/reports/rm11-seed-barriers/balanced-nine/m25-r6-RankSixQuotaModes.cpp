#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using V=std::array<int,128>;
using Vec=std::array<int,5>;
int C(int x,int y){return std::popcount(unsigned(x&y))&1?-1:1;}
int S(int v){for(int t:{6,-2,-10,-18}){if(v==t)return 1;if(v==-t)return -1;}return 0;}
struct Ray{
 int z,h,e,Za,Zd;
 std::array<int,64>A0{},A1{},pos0{},neg0{},pos1{},neg1{},ay{},by{};
};
int main(int ac,char**av){
 assert(ac==4);
 const int K=std::stoi(av[1]),q=std::stoi(av[2]);assert(8<=K&&K<=18&&0<=q&&q<=18-K);
 std::ifstream f(av[3]);assert(f);std::string rep;assert(bool(f>>rep)&&rep=="rep");
 V F{},A{};
 for(int i=0;i<64;i++)assert(bool(f>>F[i]));
 for(int i=64;i<128;i++)F[i]=F[i&63];
 for(int i=0;i<64;i++)assert(bool(f>>A[i]));
 for(int y=0;y<128;y++){
  int s=0;for(int x=0;x<128;x++)s+=C(x,y)*F[x];
  assert(s==A[y]);
 }
 const int w=std::count_if(F.begin(),F.end(),[](int x){return x!=0;}),
  spectral=std::count_if(A.begin(),A.end(),[](int x){return x%3;});
 assert((25+20+4*18-w-spectral)%3==0);
 const int th=2*K-2*((25+20+4*18-w-spectral)/3)+4*q;
 std::vector<Ray> rays;
 for(int z=1;z<128;z++)for(int h=0;h<2;h++){
  int e=1-2*h,za=0,zd=0;
  for(int x=0;x<128;x++)if(!F[x]){if(C(x,z)==e)za++;else zd++;}
  if(zd<th)continue;
  Ray r{z,h,e,za,zd};int i=0;
  for(int y=0;y<128;y++)if(y<(y^z)){
   r.ay[i]=A[y];r.by[i]=A[y^z];r.A0[i]=(A[y]+e*A[y^z])/2;r.A1[i]=(A[y]-e*A[y^z])/2;
   assert(2*r.A0[i]==A[y]+e*A[y^z]&&2*r.A1[i]==A[y]-e*A[y^z]);
   for(int x=0;x<128;x++)if(F[x]){
    int s=F[x]*C(x,y);
    if(C(x,z)==e){if(s>0)r.pos0[i]++;else r.neg0[i]++;}
    else{if(s>0)r.pos1[i]++;else r.neg1[i]++;}
   }i++;
  }
  assert(i==64);rays.push_back(r);
 }
 unsigned long long modes=0,paletteNo=0,momNo=0,kept=0;
 for(const auto& r:rays)for(int p=0;p<=K;p++)for(int a=0;a<=q;a++){
  int b=q-a,n=K-p,c0=p-a,c1=n-b;
  if(a>r.Za||b>r.Zd||c0<0||c1<0||c0>64-r.Za||c1>64-r.Zd||r.Zd-c1<th)continue;
  modes++;
  Vec target{64*p,64*n,8*p,64*c0,64*c1},lo{},hi{};
  bool legal=true;
  for(int y=0;y<64;y++){
   Vec mi{},ma{};mi.fill(1000000);ma.fill(-1000000);
   bool any=false;
   for(int j=std::max(0,c0-r.neg0[y]);j<=a+std::min(c0,r.pos0[y]);j++)
    for(int k=std::max(0,c1-r.neg1[y]);k<=b+std::min(c1,r.pos1[y]);k++){
     int c=2*j-p,d=2*k-n,s=S(r.ay[y]-3*(c+d));
     if(!s||S(r.by[y]-3*r.e*(c-d))!=r.e*s)continue;
     Vec v{c*c,d*d,s*c,r.A0[y]*c,r.A1[y]*d};any=true;
     for(int k=0;k<5;k++){mi[k]=std::min(mi[k],v[k]);ma[k]=std::max(ma[k],v[k]);}
    }
   if(!any){legal=false;break;}
   for(int k=0;k<5;k++){lo[k]+=mi[k];hi[k]+=ma[k];}
  }
  if(!legal){paletteNo++;continue;}
  for(int k=0;k<5;k++)if(target[k]<lo[k]||target[k]>hi[k]){legal=false;break;}
  if(!legal){momNo++;continue;}
  kept++;std::cout<<"mode "<<q<<' '<<r.z<<' '<<r.h<<' '<<p<<' '<<a<<'\n';
 }
 assert(modes==paletteNo+momNo+kept);
 std::cerr<<"size "<<K<<" quota "<<q<<" centered-weight "<<w<<" spectral-sites "<<spectral<<" capacity "<<th
          <<" rays "<<rays.size()<<" modes "<<modes<<" palette-no "<<paletteNo<<" moments-no "<<momNo<<" kept "<<kept<<'\n';
}
