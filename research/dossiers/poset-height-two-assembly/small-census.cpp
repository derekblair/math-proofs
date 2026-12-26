#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <tuple>
#include <vector>
using I=std::int64_t;
struct R{int l,u;};
struct Model{int r;std::array<int,4> pre;};
using V=std::array<R,4>;
struct C{I e=0;I pair[4][4]={};I atom[4][33]={};};
bool le(R a,R b){return std::tie(a.l,a.u)<=std::tie(b.l,b.u);}
bool meets(R a,R b){return a.l<=b.u&&b.l<=a.u;}
bool inc(R a,R b){return a.l<=b.l&&a.u<=b.u;}
C run(V v,Model m,int n){
  assert(0<=n&&n<=32);
  const int s=1<<m.r,all=s-1;
  I F[33][16]={},B[33][16]={};
  int needed[33]={},avail[33]={};
  for(int a=0;a<=n;a++)for(int j=0;j<m.r;j++){
    if(v[j].u<=a)needed[a]|=1<<j;
    if(v[j].l<=a&&a<=v[j].u)avail[a]|=1<<j;
  }
  F[0][0]=1;B[n][all]=1;
  for(int a=0;a<=n;a++)for(int k=0;k<s;k++){
    if(a<n&&(k&needed[a])==needed[a])F[a+1][k]+=F[a][k];
    for(int j=0;j<m.r;j++)if((avail[a]&(1<<j))&&!(k&(1<<j))&&(k&m.pre[j])==m.pre[j])F[a][k|(1<<j)]+=F[a][k];
  }
  for(int a=n;a>=0;a--)for(int k=s-1;k>=0;k--){
    if(a<n&&(k&needed[a])==needed[a])B[a][k]+=B[a+1][k];
    for(int j=0;j<m.r;j++)if((avail[a]&(1<<j))&&!(k&(1<<j))&&(k&m.pre[j])==m.pre[j])B[a][k]+=B[a][k|(1<<j)];
  }
  assert(F[n][all]==B[0][0]);
  C out;out.e=F[n][all];
  for(int a=0;a<=n;a++)for(int k=0;k<s;k++)if(F[a][k])
    for(int j=0;j<m.r;j++)if((avail[a]&(1<<j))&&!(k&(1<<j))&&(k&m.pre[j])==m.pre[j]){
      I w=F[a][k]*B[a][k|(1<<j)];out.atom[j][a]+=w;
      for(int z=0;z<m.r;z++)if(z!=j&&!(k&(1<<z)))out.pair[j][z]+=w;
    }
  return out;
}
C literal(V v,Model m,int n){
  std::array<int,4> p{0,1,2,3};
  C out;
  do{
    int seen=0;bool ok=true;
    for(int i=0;i<m.r;i++){ok&=(seen&m.pre[p[i]])==m.pre[p[i]];seen|=1<<p[i];}
    if(!ok)continue;
    int g[4]={};
    std::function<void(int,int)> rec=[&](int i,int t){
      if(i==m.r){
        out.e++;
        for(int j=0;j<i;j++){out.atom[p[j]][g[j]]++;for(int k=j+1;k<i;k++)out.pair[p[j]][p[k]]++;}
        return;
      }
      for(int a=std::max(t,v[p[i]].l);a<=std::min(n,v[p[i]].u);a++){g[i]=a;rec(i+1,a);}
    };
    rec(0,0);
  }while(std::next_permutation(p.begin(),p.begin()+m.r));
  return out;
}
bool balanced(I f,I e){return e<=3*f&&3*f<=2*e;}
struct Tot{I profiles=0,outs=0,chain=0,fail=0;};
void classify(V v,Model m,Tot& t){
  int a=v[0].l,b=v[0].u;
  for(int j=1;j<m.r;j++){a=std::min(a,v[j].l);b=std::max(b,v[j].u);}
  for(int i=0;i<m.r;i++){v[i].l-=a;v[i].u-=a;}
  auto z=run(v,m,b-a);assert(z.e>0);
  t.profiles++;
  for(int i=0;i<m.r;i++)for(int j=i+1;j<m.r;j++)if(balanced(z.pair[i][j],z.e)){t.outs++;return;}
  for(int i=0;i<m.r;i++){I f=0;for(int g=0;g<b-a;g++){f+=z.atom[i][g];if(balanced(f,z.e)){t.chain++;return;}}}
  t.fail++;std::cerr<<"UNRESOLVED";for(int j=0;j<m.r;j++)std::cerr<<" "<<v[j].l<<":"<<v[j].u;std::cerr<<"\n";
}
std::vector<R> around(int h,int w){
  std::vector<R> a;
  for(int l=-w;l<=h;l++)for(int u=std::max(l,0);u<=l+w;u++)a.push_back({l,u});
  return a;
}
void antichain(int r,Tot& t){
  Model m{r,{}};
  int w=2*r-1;
  V v{};
  for(int h=0;h<=w;h++){
    v[0]={0,h};
    auto s=around(h,w);
    std::function<void(int,size_t)> go=[&](int at,size_t start){
      if(at==r){classify(v,m,t);return;}
      for(size_t i=start;i<s.size();i++){
        R x=s[i];bool ok=le(v[0],x);
        for(int k=0;k<at;k++)ok&=meets(v[k],x);
        if(ok){v[at]=x;go(at+1,i);}
      }
    };
    go(1,0);
  }
}
void edge(Tot& t){
  for(int h=0;h<=5;h++){auto s=around(h,10);for(auto a:s)for(auto b:s)if(inc(a,b))
    classify({a,b,R{0,h},R{}},{3,{0,1,0,0}},t);}
}
void vee(Tot& t){
  for(int h=0;h<=9;h++){
    std::vector<R> s;
    for(int l=0;l<=h+8;l++)for(int u=std::max(l,h);u<=l+8;u++)s.push_back({l,u});
    for(size_t i=0;i<s.size()&&s[i].l<=h;i++)for(size_t j=i;j<s.size()&&s[j].l<=s[i].u;j++)
      classify({R{0,h},s[i],s[j],R{}},{3,{0,1,1,0}},t);
  }
}
int main(){
  std::uint32_t seed=20261208;
  auto u=[&](int n){seed=1664525u*seed+1013904223u;return int((seed>>8)%n);};
  I tests=0,entries=0;
  for(Model m:std::vector<Model>{{2,{}},{3,{}},{4,{}},{3,{0,1,0,0}},{3,{0,1,1,0}}})
    for(int t=0;t<1000;t++){
      V v{};int n=u(8);
      for(int j=0;j<m.r;j++){int a=u(n+1),b=u(n+1);v[j]={std::min(a,b),std::max(a,b)};}
      auto x=run(v,m,n),y=literal(v,m,n);assert(x.e==y.e);entries++;
      for(int i=0;i<m.r;i++){
        for(int j=0;j<m.r;j++){assert(x.pair[i][j]==y.pair[i][j]);entries++;}
        for(int a=0;a<=n;a++){assert(x.atom[i][a]==y.atom[i][a]);entries++;}
      }
      tests++;
    }
  std::cout<<"CONTROL "<<tests<<" literal profiles "<<entries<<" exact counts\n";
  I fail=0;
  auto show=[&](const char* label,Tot t){std::cout<<label<<" "<<t.profiles<<" "<<t.outs<<" "<<t.chain<<" "<<t.fail<<"\n";fail+=t.fail;};
  for(int r=2;r<=4;r++){Tot t;antichain(r,t);std::string label="anti"+std::to_string(r);show(label.c_str(),t);}
  Tot e,v;edge(e);vee(v);show("edge3",e);show("vee3",v);
  return fail?2:0;
}
