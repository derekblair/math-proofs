#include <array>
#include <fstream>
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
struct Projection {
 array<vector<int>,9> role;
 vector<int> owner;
 vector<unsigned> pp;
 vector<unsigned> extra;
 unsigned target;
};
vector<Projection> proj;
uint64_t pruned=0;
bool stable(const R& w){
 vector<char> known(Q.size(),false);for(int q:chosen)known[q]=true;
 for(auto &G:proj){
  array<vector<pair<unsigned,unsigned>>,9> live;
  for(int r=0;r<9;r++){
   for(int q:G.role[r])if(known[q]||(E[q]&w)==E[q])live[r].push_back({G.pp[q],G.extra[q]});
   if(live[r].empty())return false;
  }
  // At depth 105+, require an eligible class through every included tangent.
  auto any=[&](auto&& self,unsigned P,unsigned roles,unsigned used)->bool {
   if(!roles)return used==G.target;
   int pick=-1,lim=10000;
   unsigned possible=used;
   for(unsigned t=roles;t;t&=t-1){
    int r=countr_zero(t),n=0;
    for(auto [q,x]:live[r])if(!(q&P)&&!(x&used)){++n;possible|=x;}
    if(!n)return false;
    if(n<lim){pick=r;lim=n;}
   }
   if(possible!=G.target)return false;
   for(auto [q,x]:live[pick])if(!(P&q)&&!(x&used)&&self(self,P|q,roles^(1u<<pick),used|x))return true;
   return false;
  };
  for(int q:chosen){
    int r=G.owner[q];
    if(r>=0&&!any(any,G.pp[q],511^(1u<<r),G.extra[q]))return false;
  }
 }
 return true;
}
void setup_frontier(){
 array<int,40> pos;int x=0;
 for(int p=0;p<40;p++)if(!(L[p]&1))pos[p]=x++;
 assert(x==27);
 for(int j : {1,2,3,4}){
  Projection Z;
  Z.owner.assign(Q.size(),-1);Z.pp.assign(Q.size(),0);Z.extra.assign(Q.size(),0);
  Z.target=((1u<<n)-1)^1^(1u<<j);
  array<int,40> index;index.fill(-1);int id=0;
  for(int p=0;p<40;p++)if((L[p]&1)&&!(L[p]>>j&1))index[p]=id++;
  assert(id==9);
  for(int i=0;i<(int)Q.size();i++){
   auto q=Q[i];int n=0,k=-1;unsigned w=0;
   for(int v:q){if(L[v]&1){n++;k=index[v];}else w|=1u<<pos[v];}
   if(n==1&&k>=0){
     Z.owner[i]=k;Z.pp[i]=w;Z.role[k].push_back(i);
     unsigned t=L[q[0]]&L[q[1]]&L[q[2]]&L[q[3]];
     assert((t&Z.target)==t);
     Z.extra[i]=t;
   }
  }
  proj.push_back(move(Z));
 }
}
void search(R w){
 ++nodes;
 if(nodes%1000000==0)cout<<"TICK "<<nodes<<" "<<leaves<<" "<<pruned<<endl;
 if(chosen.size()>=105&&chosen.size()%8==1&&!stable(w)){++pruned;return;}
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
R zero_required;
array<vector<int>,780> zero_rows;
uint64_t znodes=0,zleaves=0;
void setup_zero(){
 for(int a=0;a<40;a++)for(int b=a+1;b<40;b++)
   if((!L[a]&&(bool)L[b]) || (popcount((unsigned)L[a])==2&&popcount((unsigned)L[b])==2&&!(L[a]&L[b])))zero_required.set(ix[a][b]);
 for(int j=0;j<(int)Q.size();j++){
  A x;for(int k=0;k<4;k++)x[k]=popcount((unsigned)L[Q[j][k]]);
  sort(x.begin(),x.end());if(x!=A{0,1,2,2})continue;
  auto p=E[j]&zero_required;
  assert(p.count()==4);
  for(auto c=p._Find_first();c<780;c=p._Find_next(c))zero_rows[c].push_back(j);
 }
}
void zero_complete(R w){
 ++znodes;
 if(znodes%1000000==0)cout<<"ZERO-TICK "<<znodes<<" "<<zleaves<<endl;
 R r=w&zero_required;
 if(!r.any()){
  ++zleaves;
  if(!stable(w)){++pruned;return;}
  search(w);
  return;
 }
 vector<int> best;int nr=100000;
 for(auto p=r._Find_first();p<780;p=r._Find_next(p)){
  vector<int> live;
  for(int i:zero_rows[p])if((E[i]&w)==E[i]){
   live.push_back(i);if(int(live.size())>=nr)break;
  }
  if(live.empty())return;
  if(int(live.size())<nr){nr=live.size();best=move(live);if(nr==1)break;}
 }
 for(int i:best){chosen.push_back(i);zero_complete(w^E[i]);chosen.pop_back();}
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
  if(!g)continue;
  if(popcount((unsigned)mask)==1){
   A D;for(int j=0;j<4;j++)D[j]=popcount((unsigned)L[q[j]]);
   sort(D.begin(),D.end());
   int t=countr_zero((unsigned)mask);
   if(t<4){
    if(D!=A{1,1,2,4}&&D!=A{1,2,2,3}&&D!=A{2,2,2,2})continue;
   }else if(D!=A{1,1,3,3}&&D!=A{1,2,2,3})continue;
  }
  int index=Q.size();
  Q.push_back(q);E.push_back(v);
  for(auto j=v._Find_first();j<780;j=v._Find_next(j))C[j].push_back(index);
 }
 cout<<"LINES "<<Q.size()<<endl;
 setup_frontier();setup_zero();
 sym.resize(Q.size());
 if(false){
  map<int,vector<int>> G;for(int i=0;i<40;i++)G[L[i]].push_back(i);
  vector<int> unq;for(auto &[_,g]:G)if(g.size()==1)unq.push_back(g[0]);
  auto val=[&](int j){auto q=Q[j];array<int,4>s;for(int i=0;i<4;i++)s[i]=L[q[i]];sort(s.begin(),s.end());int k=0;for(int x:s)k=(k<<n)|x;return k;};
  for(auto &[m,g]:G)if(g.size()==2&&popcount((unsigned)m)==1){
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
 using P=pair<int,int>;
 using Partition=array<P,6>;
 vector<P> zero_edges, all_edges;
 for(int i=0;i<6;i++)assert(!L[i]);
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
  all_edges.push_back({i,j});
  if(i/2!=j/2)zero_edges.push_back({i,j});
 }
 assert(zero_edges.size()==12);
 vector<array<int,12>> actions;
 array<int,6> perm{0,1,2,3,4,5};
 auto rank=[&](P pair){auto it=find(zero_edges.begin(),zero_edges.end(),pair);assert(it!=zero_edges.end());return int(it-zero_edges.begin());};
 do{
  bool okay=true;for(int i=0;i<6;i+=2)if(perm[i]/2!=perm[i+1]/2)okay=false;
  if(!okay)continue;
  array<int,12> m;
  for(int j=0;j<12;j++){auto [a,b]=zero_edges[j];int x=perm[a],y=perm[b];if(x>y)swap(x,y);m[j]=rank({x,y});}
  actions.push_back(m);
 }while(next_permutation(perm.begin(),perm.end()));
 assert(actions.size()==48);
 auto disjoint=[&](int a,int b){auto [r,s]=zero_edges[a];auto [x,y]=zero_edges[b];return r!=x&&r!=y&&s!=x&&s!=y;};
 vector<Partition> part;
 Partition Z;
 auto collect=[&](auto&& self,unsigned todo,int d)->void{
  if(!todo){
   assert(d==6);
   for(auto m:actions){
    Partition X;
    for(int i=0;i<6;i++){auto [a,b]=Z[i];int x=m[a],y=m[b];if(x>y)swap(x,y);X[i]={x,y};}
    sort(X.begin(),X.end());if(X<Z)return;
   }
   part.push_back(Z);
   return;
  }
  int a=countr_zero(todo);unsigned U=todo^(1u<<a);
  for(unsigned s=U;s;s&=s-1){int b=countr_zero(s);if(disjoint(a,b)){
   Z[d]={a,b};self(self,U^(1u<<b),d+1);
  }}
 };
 collect(collect,4095,0);
 vector<array<int,6>> labact;
 vector<P> pp;
 for(int a=0;a<4;a++)for(int b=a+1;b<4;b++)pp.push_back({a,b});
 array<int,4> pp0{0,1,2,3};
 do{
  array<int,6> map;
  for(int i=0;i<6;i++){auto[a,b]=pp[i];int x=pp0[a],y=pp0[b];if(x>y)swap(x,y);
   auto t=find(pp.begin(),pp.end(),P{x,y});assert(t!=pp.end());map[i]=t-pp.begin();}
  labact.push_back(map);
 }while(next_permutation(pp0.begin(),pp0.end()));
 assert(labact.size()==24);
 array<array<int,2>,6> r2;
 array<int,6> r3;
 vector<int> r1c;
 int r4=-1;
 for(int i=0;i<40;i++){if(L[i]==16)r1c.push_back(i);if(L[i]==15)r4=i;}
 assert(r1c.size()==3&&r4>=0);
 for(int j=0;j<6;j++){
  auto[a,b]=pp[j];int lm=(1<<a)|(1<<b),num=0;
  for(int i=0;i<40;i++){
   if(L[i]==(15^lm)){assert(num<2);r2[j][num++]=i;}
   if(L[i]==(16|lm))r3[j]=i;
  }
  assert(num==2);
 }
 vector<A> extra;
 for(int i=0;i<4;i++){
  vector<int> v;
  for(int j=0;j<40;j++)if(L[j]==(1<<i))v.push_back(j);
  int x=-1;
  for(int j=0;j<40;j++)if(L[j]==((1<<i)|16))x=j;
  assert(v.size()==2&&x>=0);
  A z{v[0],v[1],x,r4};sort(z.begin(),z.end());extra.push_back(z);
 }
 // The one type-C 1133 family pairs private C vertices along the fixed line graph.
 // Its exact pairing must still be searched: C-singleton names already fixed by zero matching.
 auto qindex=[&](P z,int a,int b){
  auto [x,y]=z;array<int,4> k{x,y,a,b};sort(k.begin(),k.end());
  auto it=lower_bound(Q.begin(),Q.end(),k);assert(it!=Q.end()&&*it==k);return int(it-Q.begin());
 };
 array<array<array<int,2>,6>,12> qrow;
 for(int e=0;e<12;e++)for(int j=0;j<6;j++)for(int k=0;k<2;k++)
  qrow[e][j][k]=qindex(zero_edges[e],r2[j][k],r3[j]);
 array<array<int,2>,4> single;
 for(int j=0;j<4;j++){
  int x=0;for(int i=0;i<40;i++)if(L[i]==(1<<j))single[j][x++]=i;
  assert(x==2);
 }
 array<array<pair<int,int>,2>,6> bits_by_role;
 array<int,4> first;first.fill(-1);
 int freebits=0;
 for(int j=0;j<6;j++){
  int u=15^(L[r3[j]]&15),z=0;
  for(int r=0;r<4;r++)if(u>>r&1){
   int k;
   if(first[r]<0){first[r]=j;k=-1;}
   else k=freebits++;
   bits_by_role[j][z++]={r,k};
  }
  assert(z==2);
 }
 assert(freebits==8);
 uint64_t fanbranches=0;
 array<array<bool,256>,115> seedbits{};
 {
  ifstream f("SEED-BITS.txt");assert(f);
  int sum=0;
  for(auto& k:seedbits){
   int n;f>>n;assert(n>=0&&n<=256);sum+=n;
   for(int i=0;i<n;i++){int v;f>>v;assert(v>=0&&v<256&&!k[v]);k[v]=true;}
  }
  assert(f&&sum==1844);
 }
 int use=argc>2?stoi(argv[2]):-1,mod=argc>3?stoi(argv[3]):1,count=0;
 cout<<"UNLABELLED "<<part.size()<<endl;
 for(auto A:part){
  vector<array<int,6>> stab;
  for(auto m:actions){
   array<int,6> p;bool good=true;
   for(int i=0;i<6;i++){
    auto[a,b]=A[i];int x=m[a],y=m[b];if(x>y)swap(x,y);
    auto it=find(A.begin(),A.end(),P{x,y});if(it==A.end()){good=false;break;}p[i]=it-A.begin();
   }
   if(good)stab.push_back(p);
  }
  array<int,6> z{0,1,2,3,4,5};
  do{
   bool ok=true;
   for(auto m:stab)for(auto n:labact){
    array<int,6> X;
    for(int j=0;j<6;j++)X[m[j]]=n[z[j]];
    if(X<z){ok=false;break;}
   }
   if(!ok)continue;
   if(use<0||count%mod==use){
    R w;w.set();chosen.clear();
    for(auto &v:symval)for(auto&s:v)fill(s.begin(),s.end(),-1);
    auto seed=[&](int c){
      assert((w&E[c])==E[c]);
      for(auto e:sym[c]){auto&k=symval[e.group][e.i][e.anchor];assert(k<0);k=e.key;}
      w^=E[c];chosen.push_back(c);
    }; 
    for(auto q:extra){auto it=lower_bound(Q.begin(),Q.end(),q);assert(it!=Q.end()&&*it==q);seed(it-Q.begin());}
    for(int j=0;j<3;j++)seed(qindex({2*j,2*j+1},r1c[j],r4));
    for(int j=0;j<6;j++){auto[a,b]=A[j];seed(qrow[a][z[j]][0]);seed(qrow[b][z[j]][1]);}
    auto core=chosen;
    array<array<int,2>,6> missing;
    for(int j=0;j<6;j++){
      auto[a,b]=A[j];auto[p,q]=zero_edges[a];auto[r,s]=zero_edges[b];
      unsigned left=63^((1u<<p)|(1u<<q)|(1u<<r)|(1u<<s));assert(popcount(left)==2);
      missing[z[j]]={int(countr_zero(left)),int(countr_zero(left&(left-1)))};
    }
    for(unsigned B=0;B<(1u<<freebits);B++){
     if(!seedbits[count][B])continue;
     R w1=w;chosen=core;bool good=true;
     for(int j=0;j<6&&good;j++)for(int side=0;side<2;side++){
      auto [r,u]=bits_by_role[j][0];auto [s,v]=bits_by_role[j][1];
      int p=side^(u<0?0:int(B>>u&1)),q=side^(v<0?0:int(B>>v&1));
      int row=qindex({missing[j][side],r3[j]},single[r][p],single[s][q]);
      if((w1&E[row])!=E[row]){good=false;break;}
      w1^=E[row]; chosen.push_back(row);
     }
     if(good){++fanbranches;assert((w1&zero_required).count()==144);zero_complete(w1);}
    }
   }
   ++count;
  }while(next_permutation(z.begin(),z.end()));
 }
 cout<<"PATTERNS "<<count<<" FANS "<<fanbranches<<" ZNODES "<<znodes<<" ZLEAVES "<<zleaves<<endl;
 cout<<"DONE "<<nodes<<" "<<leaves;for(auto [a,b]:stats)cout<<" "<<a<<":"<<b;cout<<endl;
}
