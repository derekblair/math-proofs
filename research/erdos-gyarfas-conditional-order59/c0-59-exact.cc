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
constexpr int N=14, T=22;
int form=0,np=0,special=0;
array<M,N> A{};
array<int,N> d{};
array<M,50> H{};
array<int,T> slots{};
array<M,T> fixedOK{};
long long CAP=5000000, nodes=0, leaves=0, pairNodes=0, zeroBase=0;
int masks=0;
bool capped=false,found=false;
vector<pair<int,int>> pairs,edges;
int maxPaired=0;
int target(int a){return a<special?2:3;}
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
int line(int a){return a<20?15+a:36+a-20;}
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
  const int b=countr_zero(P),u=line(a),v=line(b),w=38+dep;
  --slots[a];--slots[b];he(u,w);he(v,w);pairs.emplace_back(a,b);
  if(pairing(dep+1))return true;
  pairs.pop_back();hx(u,w);hx(v,w);++slots[a];++slots[b];
 }
 return false;
}
bool leaf(){
 ++leaves;H.fill(0);edges.clear();
 for(int a=0;a<np;a++)for(int b=a+1;b<np;b++)if(A[a]&bt(b))edges.emplace_back(a,b);
 if(form==0){
  if(edges.size()!=20)throw logic_error("J size same");
  for(int a:{0,1,14})he(a,35);
  he(14,36);he(14,37);
 }else{
  if(edges.size()!=18)throw logic_error("J size distinct");
  edges.emplace_back(1,13);edges.emplace_back(2,14);
  for(int a:{0,13,14})he(a,35);
  he(13,36);he(14,37);
 }
 for(int j=0;j<20;++j){auto [a,b]=edges[j];he(a,15+j);he(b,15+j);}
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
  if(earlier||d[v]>=target(v)||(ball(A,u,3)&bt(v)))continue;
  edge(u,v);if(fill(u,P,k-1))return true;popedge(u,v);
 }
 return false;
}
bool search(){
 if(++nodes>CAP){capped=true;return true;}
 if(form==0){if(ball(::A,0,3)&bt(1))return false;}
 else if((ball(::A,0,2)&(bt(1)|bt(2)))||(::A[1]&bt(2)))return false;
 M U=0;for(int i=0;i<np;++i)if(d[i]<target(i))U|=bt(i);
 if(!U)return leaf();
 M P=0;int u=-1,minP=100;
 for(M q=U;q;q&=q-1){
  const int a=countr_zero(q),k=target(a)-d[a];
  const M A=U&~ball(::A,a,3);
  const int n=popcount(A),s=k==1?n:k==2?n*(n-1)/2:n*(n-1)*(n-2)/6;
  if(n<k)return false;
  if(s<minP){minP=s;u=a;P=A;}
 }
 return fill(u,P,target(u)-d[u]);
}
int main(int argc,char**argv){
 if(argc<2)return 2;
 form=stoi(argv[1]);if(form<0||form>1)return 2;
 if(argc>2)CAP=stoll(argv[2]);
 np=form?13:14;special=form?3:2;
 A.fill(0);d.fill(0);masks=1;
 edge(0,special);edge(0,special+1);
 for(int i=0;i<4;++i)edge(special+i/2,special+2+i);
 search();
 cout<<"rootMasks "<<masks<<" searchNodes "<<nodes<<" JLeaves "<<leaves<<" noPartnerBase "<<zeroBase
     <<" completionNodes "<<pairNodes<<" maxPairs "<<maxPaired<<" cap "<<capped<<" witness "<<found<<'\n';
 if(found){
  for(auto [a,b]:edges)cout<<a<<','<<b<<' ';cout<<'\n';
  for(auto [a,b]:pairs)cout<<a<<','<<b<<' ';cout<<'\n';
 }
 return capped?2:0;
}
