#include <cstdlib>
#include <utility>
#include <vector>
#include <array>
#include <algorithm>
#include <stdexcept>
#include <iostream>
#include <gmpxx.h>
#include <map>
using M=mpz_class;
using V=std::vector<M>;
using G=std::vector<std::pair<int,int>>;
using E=std::vector<std::pair<int,int>>;
static V mono(int a,int d){
 V c(d+1); c[0]=1;
 for(int j=1;j<=d;j++){c[j]=c[j-1]*(j+a);mpz_divexact_ui(c[j].get_mpz_t(),c[j].get_mpz_t(),j);}
 return c;
}
// Vertices 0..k-1 are distinguished. Other vertices each have just one
// defining inequality (below or above their distinguished vertex).
// Return labeled extensions / product of factorials of the leaf groups.
static M count(G gs,E es){
 int k=gs.size(),all=(1<<k)-1;
 std::vector<int> req(k),deg(all+1);
 std::vector<V> dp(all);
 for(auto [u,v]:es)req[v]|=1<<u;
 dp[0]={1};
 for(int s=0;s<all;s++)for(int i=0;i<k;i++)if(s>>i&1)deg[s]+=gs[i].first+gs[i].second+1;
 M res=0;
 std::map<std::pair<int,int>,V> memo;
 for(int s=0;s<all;s++)if(!dp[s].empty()){
  for(int v=0;v<k;v++)if(!(s>>v&1)&&((s&req[v])==req[v])){
   auto [a,b]=gs[v];int d=deg[s], t=s|(1<<v);
   for(int h:{a,b})if(!memo.count({h,d}))memo.emplace(std::pair(h,d),mono(h,d));
   const V &f=memo.at({a,d}), &g=memo.at({b,d});
   M run=0;
   if(t==all){
    for(int j=0;j<=d;j++)run+=dp[s][j]*f[j]*g[d-j];
    res+=run;
   }else{
    V &out=dp[t];if(out.empty())out.resize(d+a+b+2);
    for(int j=0;j<=d;j++){
     run+=dp[s][j]*f[j]*g[d-j];
     out[a+j+1]+=run;
    }
    for(int j=d+a+2;j<(int)out.size();j++)out[j]+=run;
   }
  }
  V().swap(dp[s]);
 }
 return res;
}
static double prob(const M &c,const M &t){mpq_class q(c,t); return q.get_d();}
int main(int argc,char**argv){
 if(argc<5) return 2;
 int n=atoi(argv[1]),r=atoi(argv[2]),a=atoi(argv[3]),m=atoi(argv[4]);
 if(a<2||r<1||n<=a+r+2||m<2) throw std::runtime_error("bad params");
 G gs={{a-1,n-a-r-1},{0,r-1},{m-1,m-1},{r-1,0},{n-a-r-1,a-1}};
 E es={{0,1},{3,4}};
 // Distinguished vertices L,x,z,y,R.  The leaf types are lower/upper of
 // each vertex with nonzero multiplicity.
 const M total=count(gs,es);
 auto cmp=[&](int u,int v,G g,E e){
  e.push_back({u,v});return count(g,e);
 };
 auto p=cmp(1,2,gs,es),q=cmp(1,3,gs,es);
 std::cout<<"size="<<2*n+2*m-3<<" bits="<<mpz_sizeinbase(total.get_mpz_t(),2)<<" short="<<prob(p,total)<<" outer="<<prob(q,total)<<std::endl;
 if(!(1000000000*(3*p-2*total)>3*total && 1000000000*(2*q-total)>2*total && 1000000000*(2*total-3*q)>3*total))return 3;
 if(argc>5){std::cout<<total<<'\n'<<p<<'\n'<<q<<std::endl;}
 // Show isolation of the triple from every outsider by verifying
 // all outsider/core comparisons. Reflection gives the rest exactly.
 for(int z:{0,4})for(int v:{1,2,3}){
  M w=cmp(z,v,gs,es);
  if((2*w>total)!=(z==0)||2*w==total)throw std::runtime_error("core outsider");
  std::cout<<"core "<<z<<" < "<<v<<" = "<<prob(w,total)<<std::endl;
 }
 for(int z=0;z<=2;z++)for(int upper:{0,1}){
  G g=gs; E e=es; int &f=upper?g[z].second:g[z].first;
  if(!f) continue;
  int group=f--; g.push_back({0,0});
  if(upper)e.push_back({z,5}); else e.push_back({5,z});
  M t=total*group; // pulling one labeled leaf out of its group changes scale.
  for(int v:{1,2,3}){
   M w=cmp(5,v,g,e);
   if((2*w>t)!=(upper==0)||2*w==t)throw std::runtime_error("leaf outsider");
   std::cout<<(upper?"upper ":"lower ")<<z<<" < "<<v<<" = "<<prob(w,t)<<std::endl;
  }
 }
 // Full weak tournament on orbit types; within a leaf type symmetry is a tie.
 struct Type{int core; int side;};
 std::vector<Type> types;
 for(int u=0;u<5;u++)types.push_back({u,0});
 for(int u=0;u<5;u++){
  if(gs[u].first)types.push_back({u,-1});
  if(gs[u].second)types.push_back({u,+1});
 }
 auto extract=[](G& g,E& e,Type t,M& w){
  if(!t.side)return t.core;
  int &f=(t.side<0?g[t.core].first:g[t.core].second);
  w*=f--;
  int i=g.size();g.push_back({0,0});
  if(t.side<0)e.push_back({i,t.core});else e.push_back({t.core,i});
  return i;
 };
 int nt=types.size();
 std::vector<int> out(nt);
 std::vector<std::vector<int>> rel(nt,std::vector<int>(nt));
 for(int i=0;i<nt;i++)for(int j=i+1;j<nt;j++){
  G g=gs; E e=es; M t=total;
  int u=extract(g,e,types[i],t),v=extract(g,e,types[j],t);
  M w=cmp(u,v,g,e);
  M d=2*w-t; if(1000000000*abs(d)<=2*t)throw std::runtime_error("insufficient strict margin"); int sg=sgn(d);rel[i][j]=sg;rel[j][i]=-sg;
  if(sg>0)out[i]++;else if(sg<0)out[j]++;
  if(sg==0)std::cout<<"extra tie "<<i<<' '<<j<<std::endl;
 }
 std::vector<int> order;
 for(int i=0;i<nt;i++)order.push_back(i);
 std::sort(order.begin(),order.end(),[&](int i,int j){return out[i]>out[j];});
 std::cout<<"type order:";
 for(int i:order)std::cout<<" ("<<types[i].core<<","<<types[i].side<<")";
 std::cout<<std::endl;
 for(int i=0;i<nt;i++)for(int j=i+1;j<nt;j++){
  if(rel[order[i]][order[j]]!=1)throw std::runtime_error("weak majority not strictly ordered between clusters");
 }

}
