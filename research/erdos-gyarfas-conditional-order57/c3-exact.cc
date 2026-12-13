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
constexpr int N=14, ECOUNT=21;
array<M,N> A{};
array<int,N> deg{};
long long cntNodes=0, leaves=0, localSlots=0, farNodes=0, terminal=0;
long long cap=5000000;
int maxSpread=0;
bool capped=false,found=false;
vector<pair<int,int>> base;
vector<pair<int,int>> pairWitness;
vector<int> hubWitness;
array<M,48> H{};
array<M,ECOUNT> farM{};
M spread(const auto &G,M row){
 M a=0;
 for(;row;row&=row-1)a|=G[countr_zero(row)];
 return a;
}
M ball(const auto &G,int a,int d){
 M R=bt(a),S=R;
 for(int j=0;j<d;++j){S=spread(G,S)&~R;R|=S;if(!S)break;}
 return R;
}
void edge(int a,int b){A[a]|=bt(b);A[b]|=bt(a);++deg[a];++deg[b];}
void unedge(int a,int b){A[a]^=bt(b);A[b]^=bt(a);--deg[a];--deg[b];}
void resedge(int a,int b){H[a]|=bt(b);H[b]|=bt(a);}
void resun(int a,int b){H[a]^=bt(b);H[b]^=bt(a);}
bool paired(M mask,M hubs,int depth){
 if(++farNodes>cap){capped=true;return true;}
 if(depth==9){
  M tail=mask|hubs;
  if(popcount(tail)!=3)throw logic_error("hub card");
  for(M q=tail;q;q&=q-1){int a=countr_zero(q);M after=q&(q-1);
   if((ball(H,14+a,4)>>14)&after)return false;
  }
  terminal++;
  for(;tail;tail&=tail-1)hubWitness.push_back(countr_zero(tail));
  found=true;return true;
 }
 if(!mask)return false;
 int a=-1,val=99;M partners=0;
 for(M t=mask;t;t&=t-1){
  int j=countr_zero(t);
  M ys=farM[j]&mask&~(ball(H,14+j,6)>>14);
  int cs=popcount(ys);
  if(cs<val){val=cs;a=j;partners=ys;}
  if(!cs)break;
 }
 M rest=mask&~bt(a);
 for(M q=partners;q;q&=q-1){
  int b=countr_zero(q),v=35+depth;resedge(v,14+a);resedge(v,14+b);pairWitness.emplace_back(a,b);
  if(paired(rest&~bt(b),hubs,depth+1))return true;
  pairWitness.pop_back();resun(v,14+a);resun(v,14+b);
 }
 if(popcount(hubs)<3&&paired(rest,hubs|bt(a),depth))return true;
 return false;
}
bool leaf(){
 ++leaves;base.clear();
 for(int a=0;a<N;++a)for(int b=a+1;b<N;++b)if(A[a]&bt(b))base.emplace_back(a,b);
 if(base.size()!=ECOUNT)throw logic_error("base");
 H.fill(0);farM.fill(0);
 for(int j=0;j<ECOUNT;++j){auto [a,b]=base[j];resedge(a,14+j);resedge(b,14+j);}
 int matchable=0;
 for(int j=0;j<ECOUNT;++j){
  M x=((M(1)<<ECOUNT)-1)&~(ball(H,14+j,6)>>14);
  farM[j]=x;if(x)++matchable;
 }
 maxSpread=max(maxSpread,matchable);
 if(matchable<18)return false;
 ++localSlots;
 return paired((M(1)<<ECOUNT)-1,0,0);
}
bool search();
bool fill(int u,M elig,int k){
 if(!k)return search();
 while(popcount(elig)>=k){
  int v=countr_zero(elig);elig&=elig-1;
  bool unused=v>=10&&!deg[v],earlier=false;
  if(unused)for(int w=10;w<v;++w)if(w!=u&&!deg[w]){earlier=true;break;}
  if(earlier||deg[v]>=3||(ball(A,u,3)&bt(v)))continue;
  edge(u,v);
  if(fill(u,elig,k-1))return true;
  unedge(u,v);
 }
 return false;
}
bool search(){
 if(++cntNodes>cap){capped=true;return true;}
 M free=0;
 for(int i=0;i<N;++i)if(deg[i]<3)free|=bt(i);
 if(!free)return leaf();
 int best=10000,u=-1;M choices=0;
 for(M t=free;t;t&=t-1){
  int v=countr_zero(t);M av=free&~ball(A,v,3);
  int n=popcount(av),k=3-deg[v];
  if(n<k)return false;
  int s=k==1?n:k==2?n*(n-1)/2:n*(n-1)*(n-2)/6;
  if(s<best){best=s;choices=av;u=v;}
 }
 return fill(u,choices,3-deg[u]);
}
int main(int argc,char**argv){
 if(argc>1)cap=stoll(argv[1]);
 for(int i=1;i<=3;++i){edge(0,i);edge(i,2*i+2);edge(i,2*i+3);}
 search();
 cout<<"nodes "<<cntNodes<<" leaves "<<leaves<<" maxMatchable "<<maxSpread<<" possibleBase "<<localSlots<<" completionNodes "<<farNodes<<" terminals "<<terminal<<" cap "<<capped<<" witness "<<found<<'\n';
 if(found){
  for(auto [a,b]:base)cout<<a<<','<<b<<' ';cout<<'\n';
  for(auto [a,b]:pairWitness)cout<<a<<','<<b<<' ';cout<<'\n';
  for(int a:hubWitness)cout<<a<<' ';cout<<'\n';
 }
 return capped?2:0;
}
