#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cassert>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using U=unsigned long long;
U P[17],X[32],D[17];
int porder[17],map[17];
size_t visited=0;
constexpr U All=(U(1)<<32)-1;
std::vector<U> graph6(std::string const&s,int n){
 assert(s[0]-63==n);
 std::vector<U> p(n);
 size_t i=1;int bit=5;
 for(int u=0;u<n;u++)for(int v=0;v<u;v++){
  if((s[i]-63)>>bit&1){p[u]|=U(1)<<v;p[v]|=U(1)<<u;}
  if(!bit){bit=5;++i;}else --bit;
 }
 return p;
}
bool rec(int lev,U used){
 ++visited;
 if(lev==17)return true;
 int v=porder[lev];
 U C=D[v]&~used;
 for(int j=0;j<lev;j++){
  int t=porder[j],a=map[t];
  if(P[v]>>t&1)C&=X[a];else C&=~X[a];
 }
 for(U S=C;S;S&=S-1){
  int x=std::countr_zero(S); bool test=true;
  for(int j=0;j<lev;j++){
   int u=porder[j],y=map[u];
   if(std::popcount(X[x]&X[y])<std::popcount(P[v]&P[u])){test=false;break;}
  }
  if(!test)continue;
  map[v]=x;
  if(rec(lev+1,used|(U(1)<<x)))return true;
 }
 return false;
}
void ordering(){
 unsigned present=0;
 for(int i=0;i<17;i++){
  int v=-1,q=-1;
  for(int j=0;j<17;j++)if(!(present>>j&1)){
   int s=20*std::popcount(P[j]&present)+std::popcount(P[j]);
   if(s>q){q=s;v=j;}
  }
  porder[i]=v;present|=1u<<v;
 }
}
int main(){
 std::ifstream f("r39-32-e104.g6"),h("r36-17.g6");std::string s;
 std::vector<std::vector<U>> F;
 while(h>>s)F.push_back(graph6(s,17));
 assert(F.size()==7);
 int checked=0,n=0;
 while(f>>s){
  ++n;
  auto Y=graph6(s,32);std::copy(Y.begin(),Y.end(),X);
  for(auto const& pat:F){
   std::copy(pat.begin(),pat.end(),P);ordering();
   for(int i=0;i<17;i++){D[i]=0;for(int j=0;j<32;j++)if(std::popcount(X[j])>=std::popcount(P[i]))D[i]|=U(1)<<j;}
   ++checked;
   if(rec(0,0)){std::cout<<"induced copy found; seed "<<n<<"\n";return 1;}
  }
 }
 assert(n==39&&checked==273);
 std::cout<<"No induced copy after "<<checked<<" catalog pairs and "<<visited<<" nodes\n";
}
