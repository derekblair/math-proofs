#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <vector>
#include <set>
#include <map>
#include <cstdint>
#include <cstdlib>
#include <algorithm>
using namespace std;
using X=__uint128_t;
using I=uint32_t;
int pop(X a){return __builtin_popcountll((uint64_t)a)+__builtin_popcountll(a>>64);}
int low(X a){return (uint64_t)a?__builtin_ctzll((uint64_t)a):64+__builtin_ctzll((uint64_t)(a>>64));}
const int FULL=(1<<27)-1;
vector<X> tr[8192]; X forb[117], pmask[27], rmask[13], one[117];
I pts[117];
int types[8192];
using RES=array<X,9>;
vector<RES> R[8192];
uint64_t Tsteps=0,Rsteps=0;
size_t limit=0;
void trans(X Q, I P,I cls,X row, vector<X>& out){
 ++Tsteps;
 if(!P){assert(!cls);out.push_back(row);return;}
 int best=1000;X op=0;
 for(I a=cls;a;a&=a-1){
  X p=rmask[__builtin_ctz(a)]&Q;int v=pop(p);
  if(v<best){best=v;op=p;if(v<=1)break;}
 }
 if(best>0)for(I a=P;a;a&=a-1){
  X p=pmask[__builtin_ctz(a)]&Q;int v=pop(p);
  if(v<best){best=v;op=p;if(v<=1)break;}
 }
 for (;op;op&=op-1){
  int b=low(op);
  trans(Q&~forb[b],P&~pts[b],cls&~(1<<(b/9)),row|one[b],out);
 }
}
void resol(X U, const vector<X>& V,const vector<int>* L, RES& current,int i, vector<RES>& out){
 ++Rsteps;
 if(limit && out.size()>=limit)return;
 if(!U){assert(i==9);out.push_back(current);return;}
 vector<int> choices;size_t m=SIZE_MAX;
 for(X a=U;a;a&=a-1){
  int b=low(a);vector<int> v;
  for(int j:L[b])if((V[j]&U)==V[j]){
    v.push_back(j);if(v.size()==m)break;
  }
  if(v.empty())return;
  if(v.size()<m){m=v.size();choices=move(v);}
  if(m==1)break;
 }
 for(int j:choices){
  current[i]=V[j];resol(U^V[j],V,L,current,i+1,out);
 }
}
array<int,27> dg(I miss){
 vector<int> ds;
 I remaining=FULL;
 I e[27]={};
 for(int i=0;i<117;i++)if(miss>> (i/9)&1)
  for(I bits=pts[i];bits;bits&=bits-1) {int p=__builtin_ctz(bits);e[p]|=pts[i]^(1<<p);}
 array<int,27> ret={};
 while(remaining) {
  I row=remaining&-remaining, old=0;
  while(row!=old){old=row;for(I bits=row;bits;bits&=bits-1)row|=e[__builtin_ctz(bits)];}
  ds.push_back(__builtin_popcount(row));remaining^=row;
 }
 sort(ds.begin(),ds.end());copy(ds.begin(),ds.end(),ret.begin());return ret;
}
bool compatible(const RES& a,const RES& b){
 for(auto x:a)for(auto y:b){X p=x&y;if(p&(p-1))return false;}
 return true;
}
void print(RES const&r,int id){
 cout<<id<<":\n";
 for(auto b:r){for(X a=b;a;a&=a-1)cout<<low(a)<<",";cout<<"\n";}
}
int main(int argc,char**argv){
 if(argc<2)return 1;if(argc>=3)limit=atoll(argv[2]);
 ifstream in(argv[1]);
 for(int b=0;b<117;b++){
  int i,j,k;in>>i>>j>>k;assert(i<=26&&j<=26&&k<=26);
  one[b]=(X)1<<b;pts[b]=(1<<i)|(1<<j)|(1<<k);
  pmask[i]|=one[b];pmask[j]|=one[b];pmask[k]|=one[b];rmask[b/9]|=one[b];
 }
 for(int b=0;b<117;b++)for(int j=0;j<117;j++)
  if((pts[b]&pts[j]) || b/9==j/9)forb[b]|=one[j];
 vector<int> ms;size_t all_trans=0,all_res=0;
 map<array<int,27>,vector<int>> typemap;
 for(int m=0;m<8192;m++)if(__builtin_popcount((I)m)==4){
  auto tp=dg(m); 
  X U=0;I roles=(8191^m);
  for(int i=0;i<13;i++)if(roles>>i&1)U|=rmask[i];
  auto&V=tr[m];trans(U,FULL,roles,0,V);
  vector<int> L[117];for(int j=0;j<(int)V.size();j++)
   for(X b=V[j];b;b&=b-1)L[low(b)].push_back(j);
  RES A;resol(U,V,L,A,0,R[m]);
  if(!R[m].empty())ms.push_back(m);
  typemap[dg(m)].push_back(m);
  all_trans+=V.size();all_res+=R[m].size();
  if(typemap.size()==0)abort();
 }
 if(false) cout<<"TS="<<Tsteps<<" RS="<<Rsteps<<" tr="<<all_trans<<" OR="<<all_res<<" nonempty="<<ms.size()<<endl;
 if(false) for(auto&[types,L]:typemap){
  cout<<"type";
  for(int i:types)if(i>0)cout<<' '<<i;
  cout<<": "<<L.size()<<" counts:";
  map<pair<int,int>,int> n;
  for(int m:L)n[{tr[m].size(),R[m].size()}]++;
  for(auto&[k,v]:n)cout<<" "<<k.first<<","<<k.second<<"="<<v;
  cout<<endl;
 }
 uint64_t pairs=0,edges=0,tries=0;
 map<pair<int,int>,vector<vector<int>>> M;
 for(int a:ms)for(int b:ms)if(a<b&&__builtin_popcount(a&b)==1){
  ++pairs;
  vector<vector<int>> adj(R[a].size());
  size_t count=0;
  for(int i=0;i<(int)R[a].size();++i)for(int j=0;j<(int)R[b].size();++j){
   ++tries;
   if(compatible(R[a][i],R[b][j])) {adj[i].push_back(j);++count;}
  }
  if(!count)continue;
  M[{a,b}]=move(adj);edges+=count;
  cout<<argv[1]<<" pair "<<a<<" "<<b<<" "<<count<<endl;
 }
 for(int a:ms)for(int b:ms) if(a<b&&M.count({a,b}))for(int c:ms)if(b<c&&(a&b&c)&&M.count({a,c})&&M.count({b,c})){
  for(int i=0;i<(int)R[a].size();++i)for(int j:M.at({a,b})[i])
   for(int k:M.at({a,c})[i])if(binary_search(M.at({b,c})[j].begin(),M.at({b,c})[j].end(),k)){
    cout<<argv[1]<<" THREE "<<a<<" "<<b<<" "<<c<<endl;
    print(R[a][i],a);print(R[b][j],b);print(R[c][k],c);
    return 0;
   }
 }
 cout<<argv[1]<<" result "<<ms.size()<<" "<<pairs<<" "<<edges<<" "<<tries<<endl;
}
