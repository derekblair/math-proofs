#include <array>
#include <vector>
#include <algorithm>
#include <bit>
#include <bitset>
#include <cmath>
#include <iostream>
#include <map>
#include <set>
#include <cstdint>
#include <cassert>
using namespace std;
using A = array<int,4>;
using W=__uint128_t;
using R=bitset<780>;
int ix[40][40];array<int,40> L;
int n;vector<A> Q;
vector<R> E;
array<vector<int>,780>C;
vector<int> chosen;
uint64_t nodes=0,leaves=0;
map<int,uint64_t> stats;
W b(int x){return W(1)<<x;}
int low(W x){auto a=(uint64_t)x;return a?countr_zero(a):64+countr_zero((uint64_t)(x>>64));}
bool orth(const vector<A>& D,int plane,uint64_t om) {
 array<int,40> V; int v=0;for(int i=0;i<40;i++)if(!(L[i]>>plane&1))V[i]=v++;
 assert(v==27);
 vector<unsigned>P;
 array<vector<int>,40> color;
 for(auto q:D){
  int j=-1,z=0;unsigned s=0;
  for(int i:q)if(L[i]>>plane&1){j=i;z++;}else s|=1u<<V[i];
  if(z!=1||(om>>j&1u))continue;
  color[j].push_back(P.size());P.push_back(s);
 }
 assert(P.size()==81);
 vector<int>roles;for(int i=0;i<40;i++)if(!color[i].empty()){assert(color[i].size()==9);roles.push_back(i);}
 assert(roles.size()==9);
 array<vector<W>,81> rows;
 auto scout=[&](auto&& self,unsigned used,unsigned rem,W r)->void {
  if(!rem){
   for(W x=r;x;x&=x-1)rows[low(x)].push_back(r);
   return;
  }
  int k=-1,nr=10;
  for(int h=0;h<9;h++)if(rem>>h&1){
   int t=0;for(int z:color[roles[h]])t+=!(used&P[z]);
   if(!t)return;
   if(t<nr){nr=t;k=h;if(t==1)break;}
  }
  for(int z:color[roles[k]])if(!(used&P[z]))self(self,used|P[z],rem^(1u<<k),r|b(z));
 };
 scout(scout,0,511,0);
 auto cover=[&](auto&& self,W r)->bool {
  if(!r)return true;
  vector<W> live;
  int best=10000000;
  for(W x=r;x;x&=x-1){
   vector<W> v;
   for(W w:rows[low(x)])if((w&r)==w){
     v.push_back(w);
     if(int(v.size())>=best)break;
   }
   if(v.empty())return false;
   if(int(v.size())<best){best=v.size();live=move(v);if(best==1)break;}
  }
  for(W w:live)if(self(self,r^w))return true;
  return false;
 };
 return cover(cover,b(81)-1);
}
int verify(){
 vector<A>D;for(int i:chosen)D.push_back(Q[i]);
 assert(D.size()==130);
 vector<A>inside;
 for(auto q:D)if(all_of(q.begin(),q.end(),[](int x){return L[x]&1;}))inside.push_back(q);
 assert(inside.size()==13);
 for(int j=0;j<13;j++){
   uint64_t om=0;for(int x:inside[j])om|=uint64_t(1)<<x;
   if(!orth(D,0,om))return j;
 }
 uint64_t join[40][40]={}, H[130];map<uint64_t,int> closed;array<int,130> load{};
 for(int i=0;i<130;i++){
  uint64_t m=0;for(int x:D[i])m|=uint64_t(1)<<x;
  H[i]=m;
  for(int x:D[i]) for(int y:D[i]) if(x!=y)join[x][y]=m;
 }
 for(int i=0;i<130;i++)for(int a=0;a<40;a++)if(!(H[i]>>a&1)){
  uint64_t F=0;for(int x:D[i])F|=join[a][x];
  assert(popcount(F)==13);
  if(closed.count(F))continue;
  bool yes=true;
  for(auto x=F;x&&yes;x&=x-1)for(auto y=x&(x-1);y;y&=y-1)
   if((join[countr_zero(x)][countr_zero(y)]&F)!=join[countr_zero(x)][countr_zero(y)]){yes=false;break;}
  if(!yes)continue;
  closed[F]=1;
  for(int j=0;j<130;j++)if((H[j]&F)==H[j]&&++load[j]>2)return 13;
 }
 for(auto q:D){for(int x:q)cout<<x<<" ";cout<<"\n";}
 cout<<flush;
 return 14;
}
struct SymEntry{int group,i,anchor,key;};
vector<vector<SymEntry>> sym;
vector<vector<vector<int>>> symval;
void search(R w){
 ++nodes;
 if(!w.any()){
  ++leaves;int k=verify();
  if(++stats[k]==1)cout<<"FOUND "<<nodes<<" "<<leaves<<" "<<k<<endl;
  return;
 }
 vector<int> v;int minsize=100000;
 for(int j=(int)w._Find_first();j<780;j=(int)w._Find_next(j)){
  vector<int> t;
  for(int i:C[j])if((E[i]&w)==E[i]){
   t.push_back(i);
   if(int(t.size())>=minsize)break;
  }
  if(t.empty())return;
  if(int(t.size())<minsize){v=move(t);minsize=v.size();if(minsize==1)break;}
 }
 for(int i:v){
  vector<SymEntry> undo;
  set<int> changed;
  for(auto e:sym[i]){
   auto &v=symval[e.group][e.i][e.anchor];assert(v<0);v=e.key;
   undo.push_back(e);changed.insert(e.group);
  }
  bool good=true;
  for(int group:changed){
   const auto &g=symval[group];
   for(int a=0;a<(int)g.size();a++)for(int b=a+1;b<(int)g.size();b++)
    for(int p=0;p<(int)g[a].size();p++){
     if(g[a][p]<0||g[b][p]<0)break;
     if(g[a][p]!=g[b][p]){if(g[a][p]>g[b][p])good=false;break;}
    }
  }
  if(good){chosen.push_back(i);search(w^E[i]);chosen.pop_back();}
  for(auto e:undo)symval[e.group][e.i][e.anchor]=-1;
 }
}
int main(int argc,char**argv){
 cin>>n;assert(n>=2&&n<=8);int F=(1<<n)-1;for(int&x:L)cin>>x;assert(cin);
 int e=0;for(int a=0;a<40;a++)for(int b=a+1;b<40;b++)ix[a][b]=ix[b][a]=e++;
 for(int a=0;a<40;a++)for(int b=a+1;b<40;b++)for(int c=b+1;c<40;c++)for(int d=c+1;d<40;d++){
  A q{a,b,c,d};int mask=L[a]&L[b];R v;
  if(popcount((unsigned)mask)>2|| (L[a]|L[b]|L[c]|L[d])!=F)continue;
  bool g=true;
  for(int k=0;k<4;k++)for(int h=k+1;h<4;h++){
   if((L[q[k]]&L[q[h]])!=mask)g=false;
   v.set(ix[q[k]][q[h]]);
  }
  if(!g)continue;int index=Q.size();
  Q.push_back(q);E.push_back(v);
  for(auto j=v._Find_first();j<780;j=v._Find_next(j))C[j].push_back(index);
 }
 cout<<"LINES "<<Q.size()<<endl;
 sym.resize(Q.size());
 if(false){
  map<int,vector<int>> G;for(int i=0;i<40;i++)G[L[i]].push_back(i);
  vector<int> unq;for(auto &[_,g]:G)if(g.size()==1)unq.push_back(g[0]);
  auto val=[&](int j){auto q=Q[j];array<int,4>s;for(int i=0;i<4;i++)s[i]=L[q[i]];sort(s.begin(),s.end());int k=0;for(int x:s)k=(k<<n)|x;return k;};
  for(auto &[m,g]:G)if(g.size()>1){
   vector<pair<int,int>> anchors;
   for(int x:unq){
    set<int> keys;for(int i:C[ix[x][g[0]]])keys.insert(val(i));
    if((int)keys.size()>1)anchors.push_back({int(keys.size()),x});
   }
   sort(anchors.rbegin(),anchors.rend());
   if(anchors.empty())continue;
   int j=symval.size();
   symval.push_back(vector<vector<int>>(g.size(),vector<int>(anchors.size(),-1)));
   for(int p=0;p<(int)anchors.size();p++)
    for(int k=0;k<(int)g.size();k++)
     for(int i:C[ix[anchors[p].second][g[k]]])
      sym[i].push_back({j,k,p,val(i)});
  }
 }
 vector<pair<int,int>> zp,hp;
 for(int i=0;i<5;i++)assert(!L[i]);
 for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)zp.push_back({i,j});
 assert(zp.size()==10);
 auto other=[](A a){return pair{a[2],a[3]};};
 for(int i:C[ix[0][1]])hp.push_back(other(Q[i]));
 sort(hp.begin(),hp.end());assert(hp.size()==10&&adjacent_find(hp.begin(),hp.end())==hp.end());
 int cand[10][10]={};
 auto rnk=[&](pair<int,int> p){
  auto z=find(zp.begin(),zp.end(),p);assert(z!=zp.end());return int(z-zp.begin());
 };
 for(int i=0;i<10;i++){
  auto [a,b]=zp[i];assert(C[ix[a][b]].size()==10);
  for(int j:C[ix[a][b]]){
   auto p=lower_bound(hp.begin(),hp.end(),other(Q[j]));
   assert(p!=hp.end()&&*p==other(Q[j]));cand[i][p-hp.begin()]=j;
  }
 }
 map<int,vector<int>> aux;
 for(int i=0;i<10;i++)if(popcount((unsigned)L[hp[i].second])==4)
   aux[hp[i].second].push_back(i);
 assert(aux.size()==3);
 for(auto [x,v]:aux)assert(v.size()==2);
 vector<array<int,10>> graph_aut;
 array<int,6> sigma{0,1,2,3,4,5};
 auto labelPair=[&](int j){auto [a,b]=hp[j];int x=L[a],y=L[b];if(x>y)swap(x,y);return pair{x,y};};
 do{
  if(sigma[4]/2!=2||sigma[5]/2!=2)continue;
  bool good=true;
  for(int i=0;i<6;i+=2)if(sigma[i]/2!=sigma[i+1]/2)good=false;
  if(!good)continue;
  array<int,10>m;unsigned used=0;
  auto maplabel=[&](int x){int y=0;for(int i=0;i<6;i++)if(x>>i&1)y|=1<<sigma[i];return y;};
  for(int i=0;i<10;i++){
   auto [x,y]=labelPair(i);x=maplabel(x);y=maplabel(y);if(x>y)swap(x,y);
   int j=0;while(j<10&&(used>>j&1||labelPair(j)!=pair{x,y}))++j;
   assert(j<10);m[i]=j;used|=1u<<j;
  }
  graph_aut.push_back(m);
 }while(next_permutation(sigma.begin(),sigma.end()));
 assert(graph_aut.size()==16);
 auto ref=aux.begin()->second;
 int u=rnk({0,1}),v=rnk({2,3}),num=0;
 vector<int> rem;
 for(int i=0;i<10;i++)if(i!=ref[0]&&i!=ref[1])rem.push_back(i);
 int use=argc>1?stoi(argv[1]):-1,mod=argc>2?stoi(argv[2]):1;
 do{
  array<int,10>Z,P;
  Z[u]=ref[0];Z[v]=ref[1];
  for(int i=0,j=0;i<10;i++)if(i!=u&&i!=v)Z[i]=rem[j++];
  for(int i=0;i<10;i++)P[Z[i]]=i;
  bool ok=true;
  for(auto [_,a]:aux){
   auto [x,y]=zp[P[a[0]]];auto[c,d]=zp[P[a[1]]];
   if(x==c||x==d||y==c||y==d||P[a[0]]>P[a[1]]){ok=false;break;}
  }
  if(!ok)continue;
  for(auto m:graph_aut)for(int sw=0;sw<8;sw++){
   array<int,5>f{0,1,2,3,4};
   if(sw&1)swap(f[0],f[1]);
   if(sw&2)swap(f[2],f[3]);
   if(sw&4){for(int& j:f)if(j<4)j^=2;}
   array<int,10>Y,I;
   for(int j=0;j<10;j++){
    auto [a,b]=zp[j];int x=f[a],y=f[b];if(x>y)swap(x,y);
    Y[rnk({x,y})]=m[Z[j]];
   }
   for(int i=0;i<10;i++)I[Y[i]]=i;
   for(auto [_,a]:aux)if(I[a[0]]>I[a[1]])swap(Y[I[a[0]]],Y[I[a[1]]]);
   if(Y<Z){ok=false;break;}
  }
  if(!ok)continue;
  if(use<0||num%mod==use){
   R w;w.set();chosen.clear();
   for(int i=0;i<10;i++){
    int c=cand[i][Z[i]];
    assert((w&E[c])==E[c]);w^=E[c];chosen.push_back(c);
   }
   search(w);
  }
  ++num;
 }while(next_permutation(rem.begin(),rem.end()));
 cout<<"PATTERNS "<<num<<endl;
 cout<<"DONE "<<nodes<<" "<<leaves;for(auto [a,b]:stats)cout<<" "<<a<<":"<<b;cout<<endl;
}
