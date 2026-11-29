#include <array>
#include <vector>
#include <utility>
#include <iostream>
#include <cstdint>
#include <cassert>
#include <fstream>
#include <algorithm>
#include <cmath>
using namespace std;
using U=__uint128_t;
constexpr int D=21,P=D*D*D;
using A=array<int,2>;
struct Option {A g; int shift,coef;};
struct Type {int id,j,size; vector<Option> opts;};
struct Poly {vector<pair<int,uint64_t>> terms;};
array<array<U,P>,21> moment;
array<uint64_t,P> tmp{};
array<int,4> unit={1,D,D*D,0};
vector<Type> possible[10];
vector<const Type*> chosen;
int total=0,high=0,hit=0,miss=0,maxn=0,extraHit=0; uint64_t probes=0;
ofstream residue("ordered-anchors-remaining.log");
Poly multi(const Poly&Q,const Type&T){
 vector<int> used;used.reserve(1200);
 for(auto o:T.opts)for(auto [k,v]:Q.terms){
  int t=k+o.shift;if(!tmp[t])used.push_back(t);tmp[t]+=v*o.coef;
 }
 Poly out;out.terms.reserve(used.size());
 for(int k:used){out.terms.push_back({k,tmp[k]});tmp[k]=0;}
 return out;
}
bool balanced(U x,U n){return n<=3*x&&3*x<=2*n;}
bool withAnchors(const Poly&Q,const Type&T,int outside){
 array<array<U,3>,2> p={};U total=0;
 for(auto o:T.opts){
  U v=0;
  for(auto [k,x]:Q.terms)v+=x*moment[outside][k+o.shift];
  v*=o.coef;total+=v;
  for(int a=0;a<T.size;a++)for(int b=o.g[a];b<3;b++)p[a][b]+=v;
 }
 assert(total>0);
 for(int a=0;a<T.size;a++)for(int b=0;b<3;b++)if(balanced(p[a][b],total))return true;
 return false;
}
struct Cand {int x,xi,y,yi; double d;};
Poly sorted(Poly p){sort(p.terms.rbegin(),p.terms.rend());return p;}
Poly divide(const Poly&P0,const Type&T){
 int lead=-1,cl=0;for(auto o:T.opts)if(o.shift>lead){lead=o.shift;cl=o.coef;}
 assert(lead>=0);
 for(auto [k,v]:P0.terms)tmp[k]=v;
 Poly D0;
 for(auto [k,v]:P0.terms){
  if(!tmp[k])continue;
  assert(k>=lead&&tmp[k]%cl==0);
  auto q=tmp[k]/cl;int j=k-lead;
  D0.terms.push_back({j,q});
  for(auto o:T.opts){assert(tmp[j+o.shift]>=q*o.coef);tmp[j+o.shift]-=q*o.coef;}
 }
 for(auto [k,v]:P0.terms)assert(!tmp[k]);
 return D0;
}
int slope(const Type&T,const Option&o,int a){
 return T.size==2&&o.g[0]==o.g[1]?(a?1:-1):0;
}
int before6(const Type&A,const Option&a,int i,const Type&B,const Option&b,int j){
 if(a.g[i]!=b.g[j])return a.g[i]<b.g[j]?6:0;
 int l=slope(A,a,i),r=slope(B,b,j);
 if(l==r)return 3;
 if(l<r)return l==-1&&r==1?5:4;
 return l==1&&r==-1?1:2;
}
bool extra(const Poly&Q,int s){
 U Z=0;long double m[4]={};
 for(auto [k,x]:Q.terms){
  U w=x*moment[s][k];Z+=w;
  int a=k%D,b=k/D%D,c=k/D/D,d=s-a-b-c;
  m[0]+=(long double)w*(a+1);m[1]+=(long double)w*(b+1);
  m[2]+=(long double)w*(c+1);m[3]+=(long double)w*(d+1);
 }
 double g[4],prefix[5]={};
 for(int i=0;i<4;i++){g[i]=m[i]/((long double)Z*(s+4));prefix[i+1]=prefix[i]+g[i];}
 double mean[10][2]={};
 for(int i=0;i<(int)chosen.size();i++){
  const Type&T=*chosen[i];double norm=0;
  for(auto a:T.opts){
   double p=a.coef*g[a.g[0]]*(T.size==2?g[a.g[1]]:1.0);norm+=p;
   for(int j=0;j<T.size;j++)mean[i][j]+=p*(prefix[a.g[j]]+g[a.g[j]]*(.5+slope(T,a,j)/6.0));
  }
  for(int j=0;j<T.size;j++)mean[i][j]/=norm;
 }
 vector<Cand> cands;
 for(int x=0;x<(int)chosen.size();x++)for(int i=0;i<chosen[x]->size;i++){
  for(int a=0;a<3;a++)cands.push_back({x,i,-1,a,abs(mean[x][i]-prefix[a+1])});
  for(int y=x+1;y<(int)chosen.size();y++)for(int j=0;j<chosen[y]->size;j++)
   cands.push_back({x,i,y,j,abs(mean[x][i]-mean[y][j])});
 }
 sort(cands.begin(),cands.end(),[](const Cand&x,const Cand&y){return x.d<y.d;});
 auto Q0=sorted(Q);array<Poly,10> quot;bool have[10]={};
 for(auto [x,i,y,j,d]:cands){
  probes++;
  const Type&A=*chosen[x];
  if(!have[x]){quot[x]=divide(Q0,A);have[x]=true;}
  U value=0;
  if(y<0){
   for(auto a:A.opts)if(a.g[i]<=j){
    U S=0;for(auto [k,p]:quot[x].terms)S+=p*moment[s][k+a.shift];
    value+=S*a.coef;
   }
   if(balanced(value,Z))return true;
  }else{
   const Type&B=*chosen[y];auto R=divide(quot[x],B);
   for(auto a:A.opts)for(auto b:B.opts){
    int u=before6(A,a,i,B,b,j);if(!u)continue;
    U S=0;for(auto [k,p]:R.terms)S+=p*moment[s][k+a.shift+b.shift];
    value+=S*a.coef*b.coef*u;
   }
   if(balanced(value,6*Z))return true;
  }
 }
 return false;
}
void scan(int i,int upper,int outside,const Poly&Q){
 for(;i<10;i++)for(const Type&T:possible[i]){
   if(upper>>T.j&1)continue;
   chosen.push_back(&T);total++;
   int s=outside+T.size;
   auto R=multi(Q,T);
   if(s>=12){
    high++;maxn=max(maxn,s+3);
    bool ok=withAnchors(Q,T,s);
    if(ok)hit++;else if(extra(R,s))extraHit++;else{
      miss++;
      for(auto x:chosen)residue<<x->id<<":"<<x->j<<":"<<x->size<<" ";
      residue<<"\n";
    }
   }
   scan(i+1,upper|1<<T.j,s,R);
   chosen.pop_back();
 }
}
int main(){
 U f[21]={1};for(int i=1;i<=20;i++)f[i]=f[i-1]*i;
 for(int n=0;n<=20;n++)for(int a=0;a<=n;a++)for(int b=0;a+b<=n;b++)for(int c=0;a+b+c<=n;c++)
  moment[n][a+D*b+D*D*c]=f[a]*f[b]*f[c]*f[n-a-b-c];
 vector<A>I;for(int a=0;a<4;a++)for(int b=a+1;b<=4;b++)I.push_back({a,b});
 for(int i=0;i<10;i++){
  auto [l,h]=I[i];
  Type S{i,i,1,{}};
  for(int x=l;x<h;x++)S.opts.push_back({{x,0},unit[x],1});
  possible[i].push_back(S);
  for(int j=0;j<10;j++){
   auto [r,t]=I[j];
   if(!(l<=r&&r<h&&h<=t))continue;
   assert(i<=j);
   Type T{i,j,2,{}};
   for(int x=l;x<h;x++)for(int y=max(x,r);y<t;y++)T.opts.push_back({{x,y},unit[x]+unit[y],x==y?1:2});
   possible[i].push_back(T);
  }
 }
 scan(0,0,0,Poly{{{0,1}}});
 cout<<"total incl empty "<<total+1<<", high "<<high<<", last-anchor hit "<<hit<<", extraHit "<<extraHit<<", probes "<<probes<<", miss "<<miss<<", max "<<maxn<<endl;
}
