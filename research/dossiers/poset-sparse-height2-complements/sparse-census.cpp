#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <tuple>
#include <vector>
using I=std::int64_t;
struct R{int l,u;};
using V=std::array<R,4>;
using O=std::array<int,4>;
using M=std::array<std::array<bool,4>,4>;
std::array<std::array<I,5>,100> T;
bool le(R a,R b){return std::tie(a.l,a.u)<=std::tie(b.l,b.u);}
bool overlap(R a,R b){return a.l<=b.u&&b.l<=a.u;}
bool precedes(R a,R b){return a.l<=b.l&&a.u<=b.u;}
I C(int a,int b){return a<b?0:T.at(a)[b];}
I ordered(const V& a,const O& o){
  int l[4],u[4];for(int i=0;i<4;i++){l[i]=a[o[i]].l;u[i]=a[o[i]].u;}
  for(int i=1;i<4;i++)l[i]=std::max(l[i],l[i-1]);
  for(int i=2;i>=0;i--)u[i]=std::min(u[i],u[i+1]);
  for(int i=0;i<4;i++)if(l[i]>u[i])return 0;
  I w=l[0]<=u[0]?u[0]-l[0]+1:0,x=u[1]-l[1]+1,y=u[2]-l[2]+1,z=u[3]-l[3]+1;
  I ab=C(u[0]-l[1]+1,2),bc=C(u[1]-l[2]+1,2),cd=C(u[2]-l[3]+1,2);
  return w*x*y*z-ab*y*z-w*bc*z-w*x*cd+C(u[0]-l[2]+1,3)*z+ab*cd+w*C(u[1]-l[3]+1,3)-C(u[0]-l[3]+1,4);
}
I literal(const V& a,const O& o,int j=0,int last=-10000){
  if(j==4)return 1;
  I s=0;for(int g=std::max(a[o[j]].l,last);g<=a[o[j]].u;g++)s+=literal(a,o,j+1,g);
  return s;
}
bool bal(I f,I e){return e<=3*f&&3*f<=2*e;}
I count(const V& v,const std::vector<O>& orders){I z=0;for(const auto& o:orders)z+=ordered(v,o);return z;}
int classify(const V& a,const std::vector<O>& orders,const M& m){
  I e=0,p[4][4]={};
  for(const auto& o:orders){I z=ordered(a,o);e+=z;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)p[o[i]][o[j]]+=z;}
  assert(e>0);
  for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)if(!m[i][j]&&!m[j][i]&&bal(p[i][j],e))return 1;
  for(int i=0;i<4;i++){
    int l=a[i].l,u=a[i].u;if(l==u)continue;
    auto f=[&](int x){auto b=a;b[i].u=x;return count(b,orders);};
    while(l<u){int g=l+(u-l)/2;if(3*f(g)<e)l=g+1;else u=g;}
    if(bal(f(l),e))return 2;
  }
  return 0;
}
std::vector<R> anchored(int span,int w){std::vector<R> z;for(int l=-w;l<=span;l++)for(int u=std::max(l,0);u<=l+w;u++)z.push_back({l,u});return z;}
int main(int argc,char**argv){
  assert(argc==2);
  const bool vee=std::string_view(argv[1])=="vee";
  assert(vee||std::string_view(argv[1])=="edge");
  for(int i=0;i<100;i++){T[i][0]=1;for(int j=1;j<=4;j++)if(j<=i)T[i][j]=T[i-1][j]+T[i-1][j-1];}
  M m{};m[0][1]=true;if(vee)m[0][2]=true;
  O p{0,1,2,3};std::vector<O> orders;
  do{bool ok=true;for(int j=0;j<4;j++)for(int k=j+1;k<4;k++)ok&=!m[p[k]][p[j]];if(ok)orders.push_back(p);}while(std::next_permutation(p.begin(),p.end()));
  std::vector<R> small;
  for(int l=-2;l<=2;l++)for(int u=l;u<=2;u++)small.push_back({l,u});
  I controls=0;
  for(R a:small)for(R b:small)for(R c:small)for(R d:small)for(auto o:orders){V v{a,b,c,d};assert(ordered(v,o)==literal(v,o));controls++;}
  std::cout<<"CONTROL "<<controls<<" literal ordered rectangles\n";
  I tot=0,outs=0,chain=0,fail=0;
  for(int a=0;a<=7;a++){
    R anchor{0,a};
    auto L=anchored(a,vee?20:17), H=anchored(a,vee?15:17), J=anchored(a,vee?15:7);
    I t=0,o=0,c=0,f=0;
    for(R x:L)for(R y:H)if(precedes(x,y))for(R z:J){
      if(vee){if(!precedes(x,z)||!overlap(y,z)||!le(y,z))continue;}
      else if(!overlap(x,z)||!overlap(y,z)||!le(anchor,z))continue;
      V v{x,y,z,anchor};int val=classify(v,orders,m);t++;o+=val==1;c+=val==2;f+=val==0;
      if(!val){std::cerr<<"UNRESOLVED";for(auto r:v)std::cerr<<" "<<r.l<<" "<<r.u;std::cerr<<"\n";}
    }
    std::cout<<"SHARD "<<a<<" "<<t<<" "<<o<<" "<<c<<" "<<f<<"\n";tot+=t;outs+=o;chain+=c;fail+=f;
  }
  std::cout<<"TOTAL "<<tot<<" "<<outs<<" "<<chain<<" "<<fail<<"\n";
  return fail?2:0;
}
