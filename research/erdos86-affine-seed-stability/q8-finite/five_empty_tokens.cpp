// Exact necessary-condition search for five empty squares when all degrees are 5 or 6.
// Pending a positive core, this neither constructs a graph nor states a global bound.
#include <array>
#include <vector>
#include <unordered_set>
#include <algorithm>
#include <iostream>
#include <cassert>
#include <functional>
#include <cstdint>
using namespace std;
struct Sq {array<int,4> v,e; int i,j;};
struct Opp {array<int,2> on,off; int d,s; vector<int> compat;};
vector<Sq> F; vector<Opp> O; vector<vector<int>> adj;
vector<int> lowRoots[256];
vector<pair<int,int>> edges;
int id[256][8],sid[256][8][8];
uint64_t seen3=0,seen4=0,tested=0,checked=0;
vector<int> stackO;
unordered_set<uint64_t> seen[5];
int stale[1024],count_missing[256], cap[256], lowSelected[256];
int lowCount=0, targetLow, strictBudget=0;
bool setbit(int e,int v){
 if(stale[e])return stale[e]==v;
 auto [a,b]=edges[e];
 if(v==-1&&(count_missing[a]==cap[a]||count_missing[b]==cap[b]))return false;
 stale[e]=v;
 if(v==-1){++count_missing[a];++count_missing[b];}
 return true;
}
void unset(int e){
 if(stale[e]==-1){auto [a,b]=edges[e];--count_missing[a];--count_missing[b];}
 stale[e]=0;
}
bool required(const vector<array<int,4>>& req){
 int best=5,index=-1;
 for(unsigned i=0;i<req.size();++i){
  const auto &q=req[i];bool hit=false;int av=0;
  for(int e:q){
   if(stale[e]==-1){hit=true;break;}
   if(!stale[e]&&count_missing[edges[e].first]<cap[edges[e].first]&&count_missing[edges[e].second]<cap[edges[e].second])++av;
  }
  if(hit)continue;
  if(!av)return false;
  if(av<best){best=av;index=i;}
 }
 if(index<0)return true;
 for(int e:req[index])if(!stale[e]&&setbit(e,-1)){
  bool go=required(req);unset(e);if(go)return true;
 }
 return false;
}
bool chooseF(const vector<pair<int,int>>& L,unsigned start,int need,vector<pair<int,int>>& roots){
 if(!need){
  vector<array<int,4>> req;
  for(auto [q,mask]:roots){
   const auto &sq=F[q];
   for(int d=0;d<8;d++)if(d!=sq.i&&d!=sq.j&&!(mask>>d&1)){
    array<int,4> n;
    for(int j=0;j<4;j++)n[j]=id[sq.v[j]][d];
    req.push_back(n);
   }
  }
  ++checked;
  if(!required(req))return false;
  cout<<"NECESSARY CORE; not a graph\nopposite";
  for(int x:stackO)cout<<" "<<x;
  cout<<"\nempty";for(auto [x,m]:roots)cout<<" "<<x;cout<<endl;
  return true;
 }
 for(unsigned j=start;j+need<=L.size();++j){
  auto [q,mask]=L[j];vector<int> changed;
  bool err=false;
  for(int e:F[q].e){
   if(stale[e]==-1)continue;
   if(!setbit(e,-1)){err=true;break;}
   changed.push_back(e);
  }
  if(!err){
   roots.push_back(L[j]);
   if(chooseF(L,j+1,need-1,roots))return true;
   roots.pop_back();
  }
  for(int e:changed)unset(e);
 }
 return false;
}
bool test(){
 ++tested;
 vector<pair<int,int>> L;
 for(int o:stackO)if(o<int(O.size()))for(int s:O[o].compat)L.push_back({s,1<<O[o].d});
 else for(int s:lowRoots[o-O.size()])L.push_back({s,0});
 sort(L.begin(),L.end());
 vector<pair<int,int>> roots;
 for(unsigned i=0;i<L.size();){
  int s=L[i].first,m=0;
  do{m|=L[i++].second;}while(i<L.size()&&L[i].first==s);
  int low=0;for(int v:F[s].v)low+=lowSelected[v];
  if(__builtin_popcount(unsigned(m))+low>=2){
   bool ok=true;for(int e:F[s].e)if(stale[e]==1)ok=false;
   if(ok)roots.push_back({s,m});
  }
 }
 vector<pair<int,int>> selected;
 return roots.size()>=5&&chooseF(roots,0,5,selected);
}
bool rec(){
 int k=stackO.size();
 vector<int> order=stackO;
 sort(order.begin(),order.end());
 uint64_t H=0;for(int e:order)H=(H<<12)|e;
 if(!seen[k].insert(H).second)return false;
 if(k==3)++seen3;
 if(k==4){
  assert(lowCount==targetLow);
  ++seen4;bool budgetGood=true;
  for(int v=0;v<256;++v){
   cap[v]=3+lowSelected[v];
   if(count_missing[v]>cap[v])budgetGood=false;
  }
  bool go=budgetGood&&test();
  fill(cap,cap+256,4);
  return go;
 }
 vector<int> N;
 for(int i:stackO)N.insert(N.end(),adj[i].begin(),adj[i].end());
 sort(N.begin(),N.end());N.erase(unique(N.begin(),N.end()),N.end());
 for(int z:N){
  if(find(stackO.begin(),stackO.end(),z)!=stackO.end())continue;
  bool isLow=z>=int(O.size());
  if(isLow && lowCount==targetLow)continue;
  if(!isLow && k-lowCount==4-targetLow)continue;
  if(isLow){
    ++lowCount;lowSelected[z-O.size()]=1;stackO.push_back(z);
    bool go=rec();stackO.pop_back();lowSelected[z-O.size()]=0;--lowCount;
    if(go)return true;
    continue;
  }
  vector<int> change;
  bool err=false;
  for(auto [p,V]:vector<pair<int,array<int,2>>>{{1,O[z].on},{-1,O[z].off}}){
   for(int a:V){
    if(stale[a]==p)continue;
    if(!setbit(a,p)){err=true;break;}
    change.push_back(a);
   }
   if(err)break;
  }
  if(!err){
   stackO.push_back(z);
   bool ok=rec();
   stackO.pop_back();
   if(ok)return true;
  }
  for(int a:change)unset(a);
 }
 return false;
}
int main(int argc,char**argv){
 int normalized=argc>1?stoi(argv[1]):0;
 targetLow=argc>2?stoi(argv[2]):0; assert(0<=targetLow&&targetLow<=3);
 fill(cap,cap+256,4);
 for(int x=0;x<256;x++)for(int d=0;d<8;d++)if(!(x>>d&1)){
  id[x][d]=id[x^(1<<d)][d]=edges.size();edges.push_back({x,x^(1<<d)});
 }
 for(int x=0;x<256;x++)for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)if(!(x>>i&1)&&!(x>>j&1)){
  sid[x][i][j]=F.size();
  F.push_back({{x,x^(1<<i),x^(1<<j),x^(1<<i)^(1<<j)},
    {id[x][i],id[x^(1<<j)][i],id[x][j],id[x^(1<<i)][j]},i,j});
 }
 vector<vector<int>> inv(F.size());
 for(unsigned q=0;q<F.size();q++)for(int t=0;t<2;t++){
  auto s=F[q];
  int a=t?s.j:s.i,b=t?s.i:s.j;
  Opp p{{s.e[2*t],s.e[2*t+1]},{s.e[2*(1-t)],s.e[2*(1-t)+1]},a,b,{}};
  for(int e:p.off)for(int k=0;k<8;k++)if(k!=a&&k!=b){
   int x=edges[e].first & ~(1<<k);
   int S=sid[x][min(k,b)][max(k,b)];
   p.compat.push_back(S);inv[S].push_back(O.size());
  }
  O.push_back(p);
 }
 adj.resize(O.size()+256);
 for(unsigned k=0;k<F.size();++k){
  auto L=inv[k];
  for(int v:F[k].v){L.push_back(O.size()+v);lowRoots[v].push_back(k);}
  for(int i:L)for(int j:L)if(i!=j&&(i>=int(O.size())||j>=int(O.size())||O[i].d!=O[j].d))adj[i].push_back(j);
 }
 for(auto &a:adj){sort(a.begin(),a.end());a.erase(unique(a.begin(),a.end()),a.end());}
 assert(O.size()==3584 && F.size()==1792);
 assert(0<=normalized && normalized<int(O.size()));
 assert(count_if(adj[normalized].begin(),adj[normalized].end(),[&](int z){return z<int(O.size());})==192);
 stackO={normalized};for(int a:O[normalized].on)assert(setbit(a,1));for(int a:O[normalized].off)assert(setbit(a,-1));
 bool go=rec();
 cout<<"triples "<<seen3<<" quadruples "<<seen4<<" test "<<tested<<" roots "<<checked<<" necessary core "<<go<<endl;
}
