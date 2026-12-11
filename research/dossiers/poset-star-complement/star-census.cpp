#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <tuple>
#include <vector>
using I=std::int64_t;
struct Range {int l,u;};
using Leaves=std::array<Range,3>;
struct Counts {I E; std::array<I,3> D;};
constexpr std::array<std::pair<int,int>,3> pairs={{{0,1},{0,2},{1,2}}};
int len(Range a) {return std::max(0,a.u-a.l+1);}
Range meet(Range a, Range b) {return {std::max(a.l,b.l),std::min(a.u,b.u)};}
I tri(I t) {return t>0?t*(t+1)/2:0;}
I lt(Range a, Range b) {
  if(!len(a)||!len(b)) return 0;
  auto F=[&](int y){return tri(y-a.l)-tri(y-a.u-1);};
  return F(b.u)-F(b.l-1);
}
I diff(Range a,Range b) {return 2*lt(a,b)-I(len(a))*len(b)+len(meet(a,b));}
Counts count(int u0, Leaves a, bool margins) {
  Counts out{};
  for(int g=0;g<=u0;g++){
    Leaves v=a;
    for(Range& x:v)x.l=std::max(x.l,g);
    I x=len(v[0]),y=len(v[1]),z=len(v[2]);
    if(!x||!y||!z)continue;
    Range xy=meet(v[0],v[1]),xz=meet(v[0],v[2]),yz=meet(v[1],v[2]);
    out.E+=x*y*z+I(len(xy))*z+I(len(xz))*y+I(len(yz))*x+2*len(meet(xy,v[2]));
    if(!margins)continue;
    for(int i=0;i<3;i++){
      auto [b,c]=pairs[i];
      auto B=v[b],C=v[c],K=v[3-b-c];
      out.D[i]+=I(len(K))*diff(B,C)+diff(meet(B,K),C)+diff(B,meet(C,K));
    }
  }
  return out;
}
Counts literal(int u0,Leaves a){
  Counts out{};
  for(int g=0;g<=u0;g++)
  for(int x=std::max(g,a[0].l);x<=a[0].u;x++)
  for(int y=std::max(g,a[1].l);y<=a[1].u;y++)
  for(int z=std::max(g,a[2].l);z<=a[2].u;z++){
    std::array<int,3> w{x,y,z},p{0,1,2};
    do{
      if(w[p[0]]>w[p[1]]||w[p[1]]>w[p[2]])continue;
      out.E++;
      std::array<int,3> rank{};
      for(int j=0;j<3;j++)rank[p[j]]=j;
      for(int j=0;j<3;j++)out.D[j]+=rank[pairs[j].first]<rank[pairs[j].second]?1:-1;
    }while(std::next_permutation(p.begin(),p.end()));
  }
  return out;
}
bool balanced(I f,I E){return E<=3*f&&3*f<=2*E;}
I control(){
  I checks=0;
  std::vector<Range> r;
  for(int l=0;l<=5;l++)for(int u=l;u<=5;u++)r.push_back({l,u});
  for(int u0=0;u0<=5;u0++)for(auto a:r)for(auto b:r)for(auto c:r){
    auto x=count(u0,{a,b,c},true),y=literal(u0,{a,b,c});
    assert(x.E==y.E&&x.D==y.D);
    checks++;
  }
  return checks;
}
int classify(int u0,Leaves a){
  auto base=count(u0,a,true);
  assert(base.E>0);
  for(I d:base.D)if(-base.E<=3*d&&3*d<=base.E)return 1;
  for(int i=-1;i<3;i++){
    auto lo=i<0?0:a[i].l,hi=i<0?u0:a[i].u;
    if(lo==hi)continue;
    auto F=[&](int g){
      auto b=a;
      if(i<0)return count(g,b,false).E;
      b[i].u=g;return count(u0,b,false).E;
    };
    while(lo<hi){int mid=(lo+hi)/2;if(3*F(mid)<base.E)lo=mid+1;else hi=mid;}
    if(balanced(F(lo),base.E))return 2;
  }
  return 0;
}
int main(){
  std::cout<<"CONTROL "<<control()<<" literal profiles\n";
  I all=0,pair=0,chain=0,unresolved=0;
  for(int u0=0;u0<=14;u0++){
    std::vector<Range> R;
    for(int l=0;l<=u0+13;l++)for(int u=std::max(l,u0);u<=l+13;u++)R.push_back({l,u});
    I total=0,p=0,a=0,no=0;
    for(size_t i=0;i<R.size()&&R[i].l<=u0;i++)
    for(size_t j=i;j<R.size()&&R[j].l<=R[i].u;j++)
    for(size_t k=j;k<R.size()&&R[k].l<=std::min(R[i].u,R[j].u);k++){
      Leaves out{R[i],R[j],R[k]};
      int cls=classify(u0,out);total++;p+=cls==1;a+=cls==2;no+=cls==0;
      if(!cls){std::cerr<<"UNRESOLVED "<<u0;for(auto q:out)std::cerr<<" "<<q.l<<" "<<q.u;std::cerr<<"\n";}
    }
    std::cout<<"SHARD "<<u0<<" "<<total<<" "<<p<<" "<<a<<" "<<no<<"\n";
    all+=total;pair+=p;chain+=a;unresolved+=no;
  }
  std::cout<<"TOTAL "<<all<<" "<<pair<<" "<<chain<<" "<<unresolved<<"\n";
  return unresolved?2:0;
}
