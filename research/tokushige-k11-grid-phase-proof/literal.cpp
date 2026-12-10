#include <array>
#include <vector>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
using U=std::uint64_t;
using H=std::array<int,3>;
constexpr int STRIDE=35, M=STRIDE*STRIDE;
using P=std::vector<std::pair<int,U>>;
using Q=std::map<int,U>;
P compress(Q const &Q0){
 P r;
 for(auto [x,w]:Q0)if(w)r.emplace_back(x,w);
 return r;
}
std::vector<H> centers(int n){
 std::vector<H> r;
 for(int a=0;a<=n;a++)for(int b=0;b+a<=n;b++)r.push_back({a,b,n-a-b});
 return r;
}
P block(H C,int n,int c){
 std::vector<int> center;
 for(int j=0;j<3;j++)center.insert(center.end(),C[j],j);
 Q P0;
 int max=1;
 for(int i=0;i<n;i++)max*=3;
 H wanted{1,1,1};wanted[c]+=(n==2?-1:1);
 for(int j=0;j<max;j++){
  int k=j;H F{},G{};
  for(int i=0;i<n;i++){
   int a=k%3;k/=3;
   F[a]++;
   G[(a-center[i]+3)%3]++;
  }
  if(F==wanted)P0[G[0]*STRIDE+G[1]]++;
 }
 return compress(P0);
}
auto block_tables(int n){
 std::vector<std::array<P,3>> out;
 for(auto H0:centers(n)){
  std::array<P,3> T;
  for(int c=0;c<3;c++)T[c]=block(H0,n,c);
  out.push_back(std::move(T));
 }
 return out;
}
auto bank(bool special){
 auto A=block_tables(special?2:4),R=block_tables(4);
 std::set<P> result;
 U mass=special?1728:5184;
 for(auto &x:A)for(auto &y:R)for(auto &z:R){
  Q q;
  for(int p=0;p<3;p++)for(int e=0;e<3;e++){
   if(special?(e==p):(e!=p))continue;
   for(auto [i,m]:x[e])for(auto [j,n]:y[(p+2)%3])for(auto [k,t]:z[(p+1)%3])q[i+j+k]+=m*n*t;
  }
  U sum=0;
  for(auto [i,w]:q)sum+=w;
  assert(sum==mass);
  result.insert(compress(q));
 }
 return std::vector<P>(result.begin(),result.end());
}
int main(){
 auto X=bank(true),Y=bank(false);
 assert(X.size()==238&&Y.size()==215);
 std::array<int,M> rank{};
 for(int a=0;a<=34;a++)for(int b=0;b+a<=34;b++){
  int c=34-a-b;
  rank[a*STRIDE+b]=std::max({1,12-a,12-b,12-c,a-11,b-11,c-11});
 }
 std::array<U,23> max{};
 U leaves=0;
 for(unsigned i=0;i<Y.size();i++)for(unsigned j=i;j<Y.size();j++){
  std::array<U,M> b{};
  for(auto [p,m]:Y[i])for(auto [q,n]:Y[j])b[p+q]+=m*n;
  P Z;
  for(int s=0;s<M;s++)if(b[s])Z.emplace_back(s,b[s]);
  for(auto const &x:X){
   std::array<U,24> count{};
   for(auto [p,m]:x)for(auto [q,n]:Z){int r=rank[p+q];assert(r>=1&&r<=23);count[r]+=m*n;}
   U sum=count[23];
   for(int k=22;k>=4;k--){if(sum>max[k])max[k]=sum;sum+=count[k];}
   leaves++;
  }
 }
 U mass=1728ULL*5184*5184,sum=std::accumulate(max.begin(),max.end(),U(0));
 std::cout<<(sum<mass?"passes":"fails")<<" leaves "<<leaves<<" mass "<<mass<<" combined bound "<<sum<<'\n';
 for(int k=4;k<=22;k++)std::cout<<k<<' '<<max[k]<<'\n';
}
