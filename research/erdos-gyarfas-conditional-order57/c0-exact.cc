#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
#include <algorithm>
#include <stdexcept>
using namespace std;
using M=uint64_t;
constexpr M bt(int x){return M(1)<<x;}
constexpr M bits(int n){return (M(1)<<n)-1;}
constexpr int N=11, T=21;
array<M,N> A{};
array<int,N> d{};
array<M,48> H{};
array<int,T> slots{};
array<M,T> fixedOK{};
long long CAP=5000000, nodes=0, leaves=0, pairNodes=0, zeroBase=0;
int masks=0;
bool capped=false,found=false;
vector<pair<int,int>> pairs,edges;
int maxPaired=0;
int target(int a){return a<3?2:3;}
M spread(const auto&G,M row){
 M a=0;for(;row;row&=row-1)a|=G[countr_zero(row)];return a;
}
M ball(const auto&G,int a,int k){
 M T=bt(a),S=T;for(int z=0;z<k;z++){S=spread(G,S)&~T;T|=S;if(!S)break;}return T;
}
void edge(int a,int b){A[a]|=bt(b);A[b]|=bt(a);++d[a];++d[b];}
void popedge(int a,int b){A[a]^=bt(b);A[b]^=bt(a);--d[a];--d[b];}
void he(int a,int b){H[a]|=bt(b);H[b]|=bt(a);}
void hx(int a,int b){H[a]^=bt(b);H[b]^=bt(a);}
int line(int a){return a<18?14+a:33+a-18;}
bool pairing(int dep){
 if(++pairNodes>CAP){capped=true;return true;}
 maxPaired=max(maxPaired,dep);
 if(dep==12){found=true;return true;}
 M U=0;
 for(int j=0;j<T;++j)if(slots[j])U|=bt(j);
 int a=-1,minP=30;M P=0;
 for(M q=U;q;q&=q-1){
  const int i=countr_zero(q);const M ban=ball(H,line(i),6);
  M ok=U&fixedOK[i]&~bt(i);
  for(M r=ok;r;r&=r-1){int y=countr_zero(r);if(ban&bt(line(y)))ok^=bt(y);}
  const int k=popcount(ok);
  if(!k)return false;
  if(k<minP){a=i;minP=k;P=ok;}
  if(k==1)break;
 }
 for(;P;P&=P-1){
  const int b=countr_zero(P),u=line(a),v=line(b),w=36+dep;
  --slots[a];--slots[b];he(u,w);he(v,w);pairs.emplace_back(a,b);
  if(pairing(dep+1))return true;
  pairs.pop_back();hx(u,w);hx(v,w);++slots[a];++slots[b];
 }
 return false;
}
bool leaf(){
 ++leaves;H.fill(0);edges.clear();
 for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)if(A[a]&bt(b))edges.emplace_back(a,b);
 if(edges.size()!=15)throw logic_error("J size");
 for(int i=0;i<3;++i)edges.emplace_back(i,11+i);
 for(int j=0;j<18;++j){auto [a,b]=edges[j];he(a,14+j);he(b,14+j);}
 // The c0 line through the three leaves of H and the three c2 pendant lines.
 for(int i=0;i<3;++i){he(32,11+i);he(33+i,11+i);}
 for(int i=0;i<T;++i){
  slots[i]=1+(i>=18);
  M ban=ball(H,line(i),6),v=0;
  for(int j=0;j<T;++j)if(!(ban&bt(line(j))))v|=bt(j);
  fixedOK[i]=v;
  if(!v){++zeroBase;return false;}
 }
 return pairing(0);
}
bool search();
bool fill(int u,M P,int k){
 if(!k)return search();
 while(popcount(P)>=k){
  const int v=countr_zero(P);P&=P-1;
  bool earlier=false;
  if(!d[v])for(int w=0;w<v;++w)if(w!=u&&!d[w]&&target(w)==target(v)){earlier=true;break;}
  if(earlier||d[v]>=target(v)||(u<3&&v<3)||(ball(A,u,3)&bt(v)))continue;
  edge(u,v);if(fill(u,P,k-1))return true;popedge(u,v);
 }
 return false;
}
bool search(){
 if(++nodes>CAP){capped=true;return true;}
 M U=0;for(int i=0;i<N;++i)if(d[i]<target(i))U|=bt(i);
 if(!U)return leaf();
 M P=0;int u=-1,minP=100;
 for(M q=U;q;q&=q-1){
  const int a=countr_zero(q),k=target(a)-d[a];
  const M A=U&~ball(::A,a,3)&(a<3?~bits(3):~M(0));
  const int n=popcount(A),s=k==1?n:k==2?n*(n-1)/2:n*(n-1)*(n-2)/6;
  if(n<k)return false;
  if(s<minP){minP=s;u=a;P=A;}
 }
 return fill(u,P,target(u)-d[u]);
}
int main(int argc,char**argv){
 if(argc>1)CAP=stoll(argv[1]);
 for(int w=0;w<16;++w){
  if(popcount(unsigned(w))>2)continue;
  A.fill(0);d.fill(0);++masks;
  edge(0,3);edge(0,4);
  int b=1,c=5;
  for(int i=0;i<4;++i)edge(3+i/2,((w>>i)&1)?b++:c++);
  if(search())break;
 }
 cout<<"rootMasks "<<masks<<" searchNodes "<<nodes<<" JLeaves "<<leaves<<" noPartnerBase "<<zeroBase
     <<" completionNodes "<<pairNodes<<" maxPairs "<<maxPaired<<" cap "<<capped<<" witness "<<found<<'\n';
 if(found){
  for(auto [a,b]:edges)cout<<a<<','<<b<<' ';cout<<'\n';
  for(auto [a,b]:pairs)cout<<a<<','<<b<<' ';cout<<'\n';
 }
 return capped?2:0;
}
