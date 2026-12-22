#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using G=array<unsigned,20>;
using Sig=vector<pair<int,int>>;
bool adj(const G& g,int u,int v){return (g[u]>>v)&1u;}
int deg(const G& g,int u){return __builtin_popcount(g[u]);}
void link(G& g,int u,int v){g[u]|=1u<<v;g[v]|=1u<<u;}
bool longpath(const G&g,int n,int u,int v){
 // Split the required nine-edge path at its central edge.
 auto masks=[&](int start,int stop){
  array<vector<unsigned>,20> M;
  auto go=[&](auto&& self,int x,unsigned trail,int depth)->void{
   if(depth==4){M[x].push_back(trail);return;}
   for(int y=0;y<n;y++)if((trail>>y&1)==0&&adj(g,x,y))
    self(self,y,trail|(1u<<y),depth+1);
  };
  go(go,start,(1u<<start)|(1u<<stop),0);
  for(auto&z:M){for(unsigned& m:z)m&=~(1u<<stop);sort(z.begin(),z.end());z.erase(unique(z.begin(),z.end()),z.end());}
  return M;
 };
 auto A=masks(u,v), B=masks(v,u);
 for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(adj(g,x,y))
  for(unsigned a:A[x])for(unsigned b:B[y])if(!(a&b))return true;
 return false;
}
Sig sig(const G& g,int k){
 Sig s;
 for(int i=0;i<k;i++)s.push_back(minmax(deg(g,2*i),deg(g,2*i+1)));
 sort(s.begin(),s.end());return s;
}
bool iso(const G& a,const G& b,int k){
 array<int,20> f;
 auto next=[&](auto&&self,int i,unsigned chosen)->bool{
  if(i==k)return true;
  for(int j=0;j<k;j++)if(!(chosen>>j&1))for(int d=0;d<2;d++){
   int u=2*j+d,v=u^1;
   if(deg(a,2*i)!=deg(b,u)||deg(a,2*i+1)!=deg(b,v))continue;
   bool same=true;
   for(int z=0;z<2*i;z++)same&=adj(a,z,2*i)==adj(b,f[z],u)&&adj(a,z,2*i+1)==adj(b,f[z],v);
   if(same){f[2*i]=u;f[2*i+1]=v;if(self(self,i+1,chosen|(1u<<j)))return true;}
  }
  return false;
 };
 return next(next,0,0);
}
int main(){
 vector<G> L(1);link(L[0],0,1);
 for(int k=2;k<=10;k++){
  map<Sig,vector<G>> D;long long raw=0;
  for(G g:L){
   const int a=2*k-2,b=a+1;
   link(g,a,b);
   auto go=[&](auto&&self,const G&h,int i)->void{
    if(i==k-1){
     raw++;auto& g=D[sig(h,k)];
     if(none_of(g.begin(),g.end(),[&](auto const& q){return iso(h,q,k);}))g.push_back(h);
     return;
    }
    for(int u:{2*i,2*i+1})for(int v:{a,b})if(!longpath(h,2*k,u,v)){
     G q=h;link(q,u,v);self(self,q,i+1);
    }
   };
   go(go,g,0);
  }
  L.clear(); for(auto& [s,g]:D)L.insert(L.end(),g.begin(),g.end());
  cout<<"stage "<<k<<" "<<raw<<" "<<L.size()<<endl;
  if(k==9){
   G hairy{};
   for(int i=0;i<9;i++){
    link(hairy,2*i,2*i+1);
    for(int j=0;j<i;j++)link(hairy,2*i,2*j);
   }
   assert(L.size()==1&&iso(L[0],hairy,9));
  }
 }
 assert(L.empty());
}
