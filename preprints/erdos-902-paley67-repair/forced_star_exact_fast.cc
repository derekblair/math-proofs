#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;
using U=__uint128_t;
constexpr int N=66;
using Q=array<int,4>;
U bit(int a){return (U)1<<a;}
array<U,N> in;
bool bad(Q q){return !(in[q[0]]&in[q[1]]&in[q[2]]&in[q[3]]);}
bool square[67]={};
vector<Q> B;
vector<unsigned short> F;
unordered_set<string> dead;
long long nodes=0,terminalChecks=0;
int R=0;
bool capped=false;
long long cap=200000;
void flip(int a,int b){in[a]^=bit(b);in[b]^=bit(a);}
short id(int a,int b){if(a>b)swap(a,b);return a*N+b;}
void flip(int p){flip(p/N,p%N);}
bool has(int e){return find(F.begin(),F.end(),e)!=F.end();}
bool total_bad(Q& q){
 ++terminalChecks;
 for(int a=0;a<N;a++)for(int b=a+1;b<N;b++){
  U ab=in[a]&in[b];
  for(int c=b+1;c<N;c++){
   U abc=ab&in[c];
   for(int d=c+1;d<N;d++)if(!(abc&in[d])){q={a,b,c,d};return true;}
  }
 }
 return false;
}
vector<vector<unsigned short>> changes(Q q,int left){
 vector<vector<unsigned short>> r;
 U block=bit(q[0])|bit(q[1])|bit(q[2])|bit(q[3]);
 for(int v=0;v<N;v++)if(!(block&bit(v))){
  vector<unsigned short> e;
  bool ok=true;
  for(int a:q)if(!(in[a]&bit(v))){
   int c=id(a,v);
   if(has(c)||int(e.size())==left){ok=false;break;}
   e.push_back(c);
  }
  if(ok&&!e.empty())r.push_back(move(e));
 }
 sort(r.begin(),r.end(),[](const auto&a,const auto&b){return a.size()<b.size();});
 return r;
}
bool dfs(){
 if(++nodes>cap){capped=true;return false;}
 auto h=F;sort(h.begin(),h.end());
 string k;for(auto x:h){k+=char(x&255);k+=char(x>>8);}
 if(dead.contains(k))return false;
 vector<vector<unsigned short>> opts;
 int best=100,left=R-int(F.size());
 for(Q q:B)if(bad(q)){
  auto c=changes(q,left);
  if(int(c.size())<best){best=c.size();opts=move(c);}
  if(!best)break;
 }
 if(best==100){
  Q q;
  if(!total_bad(q))return true;
  opts=changes(q,left);
 }
 for(auto &op:opts){
  for(int x:op){F.push_back(x);flip(x);}
  if(dfs())return true;
  for(int x:op){flip(x);F.pop_back();}
  if(capped)return false;
 }
 dead.insert(move(k));
 return false;
}
pair<array<int,3>,int> triple_cut(){
 int maxCost=-1;array<int,3> key{};
 for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++){
  array<int,3> q{a,b,c};array<int,4> histogram{};
  for(int v=0;v<N;v++)if(v!=a&&v!=b&&v!=c){
   int need=0;bool ok=true;
   for(int u:q)if(!(in[u]&bit(v))){
    if(has(id(u,v))){ok=false;break;}
    need++;
   }
   if(ok)histogram[need]++;
  }
  int want=max(0,5-histogram[0]),price=0;
  for(int k=1;k<=3;k++){int t=min(want,histogram[k]);price+=t*k;want-=t;}
  if(want)price=10000;
  if(price>maxCost){maxCost=price;key=q;}
 }
 return {key,maxCost};
}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 int maxR=atoi(argv[1]);cap=atoll(argv[2]);
 for(int a=1;a<67;++a)square[a*a%67]=true;
 array<U,67> original{};
 for(int a=0;a<67;a++)for(int b=0;b<67;b++)if(square[(a-b+67)%67])original[a]|=bit(b);
 for(int a=0;a<67;a++)for(int b=a+1;b<67;b++)for(int c=b+1;c<67;c++)for(int d=c+1;d<67;d++)
  if(!(original[a]&original[b]&original[c]&original[d]))return 3;
 for(int a=0;a<N;a++)in[a]=original[a]&(bit(N)-1);
 for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++)for(int d=c+1;d<N;d++)
  if(bad({a,b,c,d}))B.push_back({a,b,c,d});

 cout<<"verified Paley67; remove vertex66, undominated "<<B.size()<<endl;
 const vector<Q> baseline=B;
 const auto seed=in;
 for(bool inside:{false,true}){
  int center=-1;
  for(int v=0;v<N;v++)if(bool(original[v]&bit(66))==inside){center=v;break;}
  vector<int> g;
  for(int u=0;u<N;u++)if(u!=center&&(original[u]&bit(66))&&!(seed[u]&bit(center)))g.push_back(id(u,center));
  if(g.size()!=unsigned(inside?16:17))return 4;
  for(int skip=-1;skip<(inside?0:int(g.size()));++skip){
   in=seed;F.clear();B.clear();
   for(int i=0;i<int(g.size());i++)if(i!=skip){F.push_back(g[i]);flip(g[i]);}
   for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++)for(int d=c+1;d<N;d++)
    if(bad({a,b,c,d}))B.push_back({a,b,c,d});
   const int locked=F.size(), holes=B.size();
   vector<pair<int,Q>> priorit;
   for(const auto &q:B)priorit.emplace_back(changes(q,maxR-locked).size(),q);
   sort(priorit.begin(),priorit.end());
   B.clear();
   for(size_t i=0;i<priorit.size()&&i<48;i++)B.push_back(priorit[i].second);

   R=maxR;nodes=terminalChecks=0;dead.clear();capped=false;
   const auto [q,lb]=triple_cut();
   cout<<"triple "<<q[0]<<","<<q[1]<<","<<q[2]<<" additionalLB "<<lb<<endl;
   bool y=lb>R-locked?false:dfs();
   cout<<"inside "<<inside<<" center "<<center<<" omit "<<skip<<" fixed "<<locked<<" holes "<<holes
       <<" nodes "<<nodes<<" complete scans "<<terminalChecks<<" capped "<<capped<<" witness "<<y<<endl;
   if(y){for(int v:F)cout<<v/N<<","<<v%N<<" ";cout<<endl;return 0;}
  }
 }
}
