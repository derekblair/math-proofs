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
int low(W t){return (uint64_t)t?__builtin_ctzll((uint64_t)t):64+__builtin_ctzll((uint64_t)(t>>64));}
W b(int i){return W(1)<<i;}
array<D,81>T;vector<Packet> V;vector<int>L[81],path;
map<K,map<int,vector<Chart>>> charts;
array<int,6> on;int omit;uint64_t steps,leaves,chartsCount;bool found=false;int trial=0;
uint64_t budget=0;
array<int,81> tags;
vector<W> held(9);
void scout(int depth, D used, W w, int tag){
 if(depth==6){
   D x;for(int h=0;h<3;h++)x[h]=511^used[h];V.push_back({w,x});return;
 }
 for(int j=0;j<9;j++){
   int v=9*on[depth]+j;if(tag>>tags[v]&1)continue;D A=T[v], U=used;bool ok=true;
   for(int f=0;f<3;f++)if(used[f]>>A[f]&1){ok=false;break;}else U[f]|=1<<A[f];
   if(ok)scout(depth+1,U,w|b(v),tag|(1<<tags[v]));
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

vector<W> XC;
set<pair<K,int>> outputDone;
uint64_t ntr=0,nconc=0,ncross=0,ncrossConc=0, nquartet=0;
map<pair<int,int>,int> profiles;
void cross_scout(int c,D P,W R){
 if(c==9){XC.push_back(R);return;}
 for(int j=9*c;j<9*c+9;j++){
  D Q=T[j], U=P;bool ok=true;
  for(int f=0;f<3;f++)if(P[f]>>Q[f]&1){ok=false;break;}else U[f]|=1<<Q[f];
  if(ok)cross_scout(c+1,U,R|b(j));
 }
}
bool cross_compatible(W q,const Chart&A){
 for(auto& p:A.P){ W x=q&p.w; if(x&&(x&(x-1)))return false; }
 return true;
}
bool trial_cross(const Chart&A,const Chart&B,vector<W>& out){
 vector<W> keep;
 vector<int> pos[81];
 for(W q:XC)if(cross_compatible(q,A)&&cross_compatible(q,B)){
  for(W e=q;e;e&=e-1)pos[low(e)].push_back(keep.size());
  keep.push_back(q);
 }
 auto visit=[&](auto&& self,W left)->bool{
  if(!left)return true;
  vector<int> opts;size_t n=keep.size()+1;
  for(W e=left;e;e&=e-1){
   vector<int> now;
   for(int j:pos[low(e)])if((keep[j]&left)==keep[j]){
    now.push_back(j);if(now.size()==n)break;
   }
   if(now.size()<n){n=now.size();opts=move(now);if(n<=1)break;}
  }
  for(int j:opts){
   out.push_back(keep[j]);
   if(self(self,left^keep[j]))return true;
   out.pop_back();
  }
  return false;
 };
 return visit(visit,(b(81)-1));
}
void print_joint(K k,const array<D,4>& S,const vector<pair<const Chart*,int>>& m,vector<W> cross={}){
 int C=cross.empty()?0:1;
 if(!outputDone.emplace(k,C).second)return;
 cout<<(m.size()==3?"CROSS FOUR: ":(C?"CROSS THREE: ":"POTENTIAL THREE: "));
 for(auto &[y,a]:m)cout<<a<<' ';
 if(C)cout<<7680;
 cout<<'\n';
 for(int f=0;f<3;f++){for(int j=0;j<12;j++)cout<<k[12*f+j]<<' ';cout<<'\n';}
 cout<<"ALIGN ";
 for(auto row:S)for(int x:row)cout<<x<<' ';
 cout<<'\n';
 for(auto &[y,a]:m)dump(*y,a);
 if(C){
  cout<<"mask 7680 colorways 1\n";
  for(W q:cross){for(;q;q&=q-1)cout<<low(q)<<',';cout<<":\n";}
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
 if(C.color.empty())return false;
 ++chartsCount;
 auto& X=charts[k];
 int m=omit|(1<<(9+C.oi));

 for(auto&[a,A]:X)if(popcount((uint32_t)(a&m))==1){
  for(auto& U:A)if(packcomp(U,C)){
   auto S=find_first_of(U.color.begin(),U.color.end(),C.color.begin(),C.color.end());
   if(S!=U.color.end()){
    ++ncross;if(a&m&7680)++ncrossConc;
    int p=cc(U,a),q=cc(C,m); ++profiles[{min(p,q),max(p,q)}];
    int shape=(a&m&7680)?1:2;
    if(outputDone.emplace(k,shape).second){
      outputDone.erase({k,shape});
      // print_joint originally counts separated formats but only first chart per STS;
      // record nonconcurrent separately, if any.
      if(shape==2)outputDone.erase({k,1});
      print_joint(k,*S,{{&U,a},{&C,m}},held);
      if(shape==2)outputDone.insert({k,2});
    }
   }

   for(auto&[d,D0]:X)if(d>a&&popcount((uint32_t)(a&d))==1&&popcount((uint32_t)(d&m))==1)
    for(const auto& V0:D0)if(packcomp(U,V0)&&packcomp(V0,C)&&commonColor(U,V0,C)){
     ++nquartet;outputDone.erase({k,1});
     for(const auto& L:U.color)
      if(find(V0.color.begin(),V0.color.end(),L)!=V0.color.end()&&find(C.color.begin(),C.color.end(),L)!=C.color.end()){
       print_joint(k,L,{{&U,a},{&V0,d},{&C,m}},held);
       break;
      }
    }
  }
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
   if(memo[j]<0){auto &a=V[j];memo[j]=((left&a.w)==a.w&&local(a)&&viable(ways,a.missing));}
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
 ifstream nets("netfilter.txt"); for(auto &r:haveNet)for(auto &x:r)nets>>x; assert(bool(nets)); Ways blank;for(auto&r:blank)r.fill(~uint64_t(0));
 ifstream in(argv[1]);
 for(int i=0;i<81;i++){in>>tags[i];for(int j=0;j<3;j++)in>>T[i][j];held[tags[i]]|=b(i);}
 assert(bool(in)); for(W r:held)assert(__builtin_popcountll((uint64_t)r)+__builtin_popcountll((uint64_t)(r>>64))==9);
 if(argc>=3)budget=stoull(argv[2]);
 
 for(omit=0;omit<512;omit++)if(popcount((uint32_t)omit)==3){
  W A=0;int c=0;
  for(int j=0;j<9;j++)if(!(omit>>j&1)){
    for(int w=0;w<9;w++)A|=b(9*j+w);
    on[c++]=j;
  }
  V.clear();for(auto&r:L)r.clear();path.clear();steps=leaves=chartsCount=0;scout(0,{0,0,0},0,0);
  for(int j=0;j<(int)V.size();j++)for(W t=V[j].w;t;t&=t-1)L[low(t)].push_back(j);
  cover(A,blank);
  if(budget&&steps>=budget) {cout<<"CAPPED "<<omit<<"\n"; return 2;}
 }
 for(auto [key,num]:profiles)cout<<"PROFILE "<<key.first<<" "<<key.second<<" "<<num<<"\n";
 cout<<"TOTAL "<<ntr<<" "<<nconc<<" "<<ncross<<" "<<ncrossConc<<" "<<outputDone.size()<<" "<<nquartet<<"\n";
}
