#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <cstdint>
#include <vector>
#include <set>
#include <unordered_map>
using namespace std;
using W=__uint128_t;
using D=array<int,3>;using K=array<int,36>;
struct Packet {W w;D missing;};
struct Chart {array<Packet,9>P;vector<array<D,4>> color;int oi;array<D,3> fourth;};
map<pair<K,int>,int> connected_cache;
uint64_t split_chart=0;
int low(W t){return (uint64_t)t?__builtin_ctzll((uint64_t)t):64+__builtin_ctzll((uint64_t)(t>>64));}
W b(int i){return W(1)<<i;}
array<D,81>T;vector<Packet> V;vector<int>L[81],path;
map<K,map<int,vector<Chart>>> charts;
array<int,6> on;int omit;uint64_t steps,leaves,chartsCount;bool found=false;int trial=0;
uint64_t budget=0;bool allMasks=false;
void scout(int depth, D used, W w){
 if(depth==6){
   D x;for(int h=0;h<3;h++)x[h]=511^used[h];V.push_back({w,x});return;
 }
 for(int j=0;j<9;j++){
   int v=9*on[depth]+j;D A=T[v], U=used;bool ok=true;
   for(int f=0;f<3;f++)if(used[f]>>A[f]&1){ok=false;break;}else U[f]|=1<<A[f];
   if(ok)scout(depth+1,U,w|b(v));
 }
}
bool local(const Packet& x){
 for(int f=0;f<3;f++){
  int groups=0;
  for(int j:path){
   auto y=V[j].missing[f];int a=x.missing[f]&y;
   if(popcount((uint32_t)a)>1)return false;
   if(!a){
     if(++groups>2)return false;
     int n=0;
     for(int z:path){
      if(!(V[z].missing[f]&y)){
       if(x.missing[f]&V[z].missing[f])return false;
       ++n;
      }
     }
     if(n>=2)return false;
   }
  }
 }
 return true;
}
bool packcomp(const Chart& A,const Chart& B){
 for(auto &p:A.P)for(auto &q:B.P){
   auto s=p.w&q.w;
   if(s&&(s&(s-1)))return false;
   for(int f=0;f<3;f++)if(p.missing[f]==q.missing[f]){
    if(s)return false;s=1;
   }
 }
 return true;
}
bool commonColor(const Chart&a,const Chart&b,const Chart&c){
 for(const auto &A:a.color)for(const auto&B:b.color)for(const auto&C:c.color)if(A==B&&B==C)return true;
 return false;
}
struct XP {int i,j,k;W edges;};
bool nogap(const Packet&a,const Packet&b){
 if(a.w&b.w)return false;
 for(int h=0;h<3;h++)if(a.missing[h]==b.missing[h])return false;
 return true;
}
bool eqgap(W rem,const vector<XP>& ps,const array<vector<int>,81>& at){
 if(!rem)return true;
 size_t n=10000; vector<int> best;
 for(W z=rem;z;z&=z-1){
  vector<int> pos;for(int i:at[low(z)])if((ps[i].edges&rem)==ps[i].edges)pos.push_back(i);
  if(pos.size()<n){n=pos.size();best=move(pos);if(n<=1)break;}
 }
 for(int i:best)if(eqgap(rem^ps[i].edges,ps,at))return true;
 return false;
}
array<int,3> gap(const Chart&A,const Chart&B,const Chart&C){
 int ab[9][9],ac[9][9],bc[9][9];int e=0;
 for(int i=0;i<9;i++)for(int j=0;j<9;j++){
  ab[i][j]=nogap(A.P[i],B.P[j])?e++:-1;
  ac[i][j]=nogap(A.P[i],C.P[j])?e++:-1;
  bc[i][j]=nogap(B.P[i],C.P[j])?e++:-1;
 }
 assert(e==81);
 vector<XP> ts;array<vector<int>,81> at;
 for(int i=0;i<9;i++)for(int j=0;j<9;j++)if(ab[i][j]>=0)for(int k=0;k<9;k++)if(ac[i][k]>=0&&bc[j][k]>=0){
  int n=ts.size();W m=b(ab[i][j])|b(ac[i][k])|b(bc[j][k]);ts.push_back({i,j,k,m});
  at[ab[i][j]].push_back(n);at[ac[i][k]].push_back(n);at[bc[j][k]].push_back(n);
 }
 int isolated=count_if(at.begin(),at.end(),[](auto& x){return x.empty();});
 return {(int)ts.size(),isolated,(!isolated&&eqgap((W(1)<<81)-1,ts,at))};
}
int cc(const Chart& C,int om){
 uint32_t adj[27]={};
 auto add=[&](D t){for(int i:t)for(int j:t)adj[i]|=1u<<j;};
 for(int k=0;k<81;k++)if(om>>(k/9)&1)add({T[k][0],9+T[k][1],18+T[k][2]});
 for(int f=0;f<3;f++)for(int m:C.fourth[f]){
  D q;int u=0;for(int r=m;r;r&=r-1)q[u++]=9*f+countr_zero((uint32_t)r);
  add(q);
 }
 int large=0;
 for(uint32_t left=(1u<<27)-1;left;){
  uint32_t S=left&-left,old=0;
  while(old!=S){old=S;for(uint32_t z=S;z;z&=z-1)S|=adj[countr_zero(z)];}
  left^=S;large=max(large,popcount(S));
 }
 return large;
}
void dump(const Chart& C,int mask){
 cout<<"mask "<<mask<<" colorways "<<C.color.size()<<endl;
 for(auto x:C.P){
  for(W q=x.w;q;q&=q-1)cout<<low(q)<<",";
  cout<<": ";for(int m:x.missing)cout<<m<<" ";cout<<endl;
 }
}
bool eval(){
 ++leaves;
 K k;Chart C;array<D,9> colors;
 D om_internal;
 for(int f=0;f<3;f++){
  array<D,4> groups={};int gn=0;
  array<int,9> missing;int pts[9]={};
  for(int j=0;j<9;j++){
   int x=V[path[j]].missing[f];missing[j]=x;
   for(int t=x;t;t&=t-1)pts[countr_zero((uint32_t)t)]|=x;
  }
  int found=0;
  for(int j=0;j<9;j++)if(!(found>>j&1)){
   if(gn>=3)return false;
   int u=0,nn=0;
   for(int t=0;t<9;t++)if(t==j||!(missing[j]&missing[t])){
    if((u&missing[t])||nn>=3||found>>t&1)return false;
    u|=missing[t];groups[gn][nn++]=missing[t];found|=1<<t;
   }
   if(nn!=3||u!=511)return false;
   sort(groups[gn].begin(),groups[gn].end());++gn;
  }
  if(gn!=3)return false;
  int left=511; int nn=0;
  while(left){
   int p=countr_zero((uint32_t)left),z=(511^pts[p])|(1<<p);
   if(popcount((uint32_t)z)!=3||(z&left)!=z||nn>=3)return false;
   for(int t=z;t;t&=t-1){int v=countr_zero((uint32_t)t);if(((511^pts[v])|(1<<v))!=z)return false;}
   groups[3][nn++]=z;left^=z;
  }
  if(nn!=3)return false;
  sort(groups[3].begin(),groups[3].end());C.fourth[f]=groups[3];
  sort(groups.begin(),groups.end());
  om_internal[f]=find(groups.begin(),groups.end(),C.fourth[f])-groups.begin();
  for(int j=0;j<9;j++)for(int c=0;c<4;c++)
   if(find(groups[c].begin(),groups[c].end(),missing[j])!=groups[c].end())colors[j][f]=c;
  for(int c=0;c<4;c++)for(int t=0;t<3;t++)k[12*f+3*c+t]=groups[c][t];
 }
 C.oi=om_internal[0];
 for(int j=0;j<9;j++)C.P[j]=V[path[j]];
 array<int,4> p{0,1,2,3},q{0,1,2,3};
 do{
 if(p[om_internal[1]]!=C.oi)continue;
 do{
   if(q[om_internal[2]]!=C.oi)continue;
   bool ok=true;
   for(auto a:colors)
    if(a[0]==p[a[1]]||a[0]==q[a[2]]||p[a[1]]==q[a[2]]){ok=false;break;}
   if(ok){
    array<D,4> col;
    for(int r=0;r<4;r++)col[r]={r,p[r],q[r]};
    C.color.push_back(col);
   }
 }while(next_permutation(q.begin(),q.end()));
 }while(next_permutation(p.begin(),p.end()));
 if(C.color.empty()){
  if(omit==11||allMasks){
   sort(colors.begin(),colors.end());
   cout<<"NOALIGN ";for(auto r:colors)for(int a:r)cout<<a<<" ";
   for(int a:om_internal)cout<<a<<" ";cout<<"\n";
  }
  return false;
 }
 int m=omit|(1<<(9+C.oi));
 auto [pt,unused]=connected_cache.emplace(make_pair(k,m),0);
 if(unused){
  pt->second=cc(C,m);
  cout<<"FIBRE-OMITS "<<m<<" "<<pt->second;
  for(auto r:C.fourth)for(int a:r)cout<<" "<<a;
  cout<<"\n";
 }
 if(pt->second<=9){++split_chart;return false;}
 ++chartsCount;
 auto& X=charts[k];
 for(auto&[a,A]:X)if(popcount((uint32_t)(a&m))==1)
  for(auto&[b,B]:X)if(b>a&&(a&b)==(a&m)&&(b&m)==(a&m))
   for(auto& U:A)if(packcomp(U,C))for(const auto&W:B)
    if(packcomp(U,W)&&packcomp(W,C)&&commonColor(U,W,C)){
      int aa=cc(U,a),bb=cc(W,b),dd=cc(C,m);
      cout<<"COMPATIBLE "<<a<<" "<<b<<" "<<m<<" "<<aa<<" "<<bb<<" "<<dd<<"\n";
      auto g=gap(U,W,C);cout<<"GAP "<<g[0]<<" "<<g[1]<<" "<<g[2]<<"\n";
      if(min({aa,bb,dd})<=9)continue;
      cout<<"POTENTIAL THREE: "<<a<<" "<<b<<" "<<m<<"\n";
      for(int f=0;f<3;f++){for(int j=0;j<12;j++)cout<<k[12*f+j]<<" ";cout<<endl;}
      for(const auto& L:U.color)if(find(W.color.begin(),W.color.end(),L)!=W.color.end()&&find(C.color.begin(),C.color.end(),L)!=C.color.end()){cout<<"ALIGN ";for(auto r:L)for(int x:r)cout<<x<<" ";cout<<endl;break;}
      dump(U,a);dump(W,b);dump(C,m);
      return true;
    }
 X[m].push_back(move(C));
 return false;
}
using Net=array<uint64_t,53>;
using Ways=array<Net,3>;
array<Net,512> haveNet;
bool viable(const Ways& A, const D& B){
 for(int f=0;f<3;f++){
   const auto& K=haveNet[B[f]];int w=0;
   while(w<53 && !(K[w]&A[f][w]))++w;
   if(w==53)return false;
 }
 return true;
}
bool cover(W left, const Ways& ways){
 ++steps;
 if(budget&&steps>=budget)return true;
 if(!left)return found=eval();
 int n=100000;vector<int> best;
 vector<int8_t> memo(V.size(),-1);
 auto permit=[&](int j){
   if(memo[j]<0){auto &a=V[j];memo[j]=((left&a.w)==a.w&&
#ifndef SCALAR_INDEPENDENT
 local(a)&&
#else
 ([&](){ for(int f=0;f<3;f++)for(int r:path)if(V[r].missing[f]==a.missing[f])return false;return true;})()&&
#endif
 viable(ways,a.missing));}
   return memo[j]!=0;
 };
 for(W t=left;t;t&=t-1){
   vector<int>P;int v=low(t);
   for(int j:L[v])if(permit(j)){
    P.push_back(j);if(int(P.size())==n)break;
   }
   if(P.empty())return false;
   if(int(P.size())<n){n=P.size();best=move(P);if(n==1)break;}
 }
 for(int j:best){
  path.push_back(j);Ways N;
  for(int f=0;f<3;f++)for(int w=0;w<53;w++)N[f][w]=ways[f][w]&haveNet[V[j].missing[f]][w];
  if(cover(left^V[j].w,N))return true;
  path.pop_back();
 }
 return false;
}
int main(int argc,char**argv){
 ifstream nets("netfilter.txt");
 for(auto& r:haveNet)for(auto& x:r)nets>>x;
 assert(bool(nets));
 Ways blank;for(auto&r:blank)r.fill(~uint64_t(0));
 ifstream in(argv[1]);
 for(int i=0;i<81;i++)for(int j=0;j<3;j++)in>>T[i][j];
 if(argc>=3)budget=stoull(argv[2]);
 if(argc>=4)allMasks=true;
 for(omit=0;omit<512;omit++)if(popcount((uint32_t)omit)==3&&(allMasks||omit==7||omit==11)){
  W A=0;int c=0;
  for(int j=0;j<9;j++)if(!(omit>>j&1)){
    for(int w=0;w<9;w++)A|=b(9*j+w);
    on[c++]=j;
  }
  V.clear();for(auto&r:L)r.clear();path.clear();steps=leaves=chartsCount=split_chart=0;scout(0,{0,0,0},0);
  for(int j=0;j<(int)V.size();j++)for(W t=V[j].w;t;t&=t-1)L[low(t)].push_back(j);
  cover(A,blank);
  cout<<"case "<<omit<<" packets "<<V.size()<<" steps "<<steps<<" covers "<<leaves<<" charts "<<chartsCount<<" split "<<split_chart<<" signatures "<<charts.size()<<" capped "<<(budget&&steps==budget)<<endl;
  if(found)break;
 }
}
