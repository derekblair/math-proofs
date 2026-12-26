#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <functional>
#include <initializer_list>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>
using namespace std;
using U=uint64_t;
using Rows=array<unsigned,10>;
struct Test{string name;int s;vector<pair<int,int>> arcs;};
int keybit(int v,int w){return w*(w-1)/2+v;}
Rows rows(int n,U key){
 Rows a{};
 for(int w=1;w<n;w++)for(int v=0;v<w;v++){
  if((key>>keybit(v,w))&1) a[v]|=1u<<w;
  else a[w]|=1u<<v;
 }
 return a;
}
U canon(int n,U key){
 Rows a=rows(n,key);
 vector<int> C(n,0);
 while(true){
  map<vector<int>,int> dict;
  vector<vector<int>> H(n);
  for(int u=0;u<n;u++){
   H[u]=vector<int>(1+*max_element(C.begin(),C.end())+1,0);
   H[u][0]=C[u];
   for(int v=0;v<n;v++)if((a[u]>>v)&1)H[u][1+C[v]]++;
   dict.emplace(H[u],0);
  }
  int j=0;for(auto &x:dict)x.second=j++;
  vector<int> Q(n);for(int u=0;u<n;u++)Q[u]=dict.at(H[u]);
  if(C==Q)break;
  C=Q;
 }
 vector<vector<int>> groups(1+*max_element(C.begin(),C.end()));
 for(int u=0;u<n;u++)groups[C[u]].push_back(u);
 U best=~0ull; vector<int> P;P.reserve(n);
 function<void(int)> go=[&](int k){
  if(k==(int)groups.size()){
   U word=0;
   for(int w=1;w<n;w++)for(int v=0;v<w;v++)
    if((a[P[v]]>>P[w])&1)word|=1ull<<keybit(v,w);
   best=min(best,word);return;
  }
  auto &g=groups[k];
  do{P.insert(P.end(),g.begin(),g.end());go(k+1);P.resize(P.size()-g.size());}
  while(next_permutation(g.begin(),g.end()));
 };
 go(0);return best;
}
bool embeds(const Rows&a,int n,const Test &T){
 vector<int> order(T.s);for(int i=0;i<T.s;i++)order[i]=i;
 vector<array<unsigned,2>> req(T.s);
 for(auto [u,v]:T.arcs){req[u][0]|=1u<<v;req[v][1]|=1u<<u;}
 stable_sort(order.begin(),order.end(),[&](int u,int v){return __builtin_popcount(req[u][0]|req[u][1])>__builtin_popcount(req[v][0]|req[v][1]);});
 array<int,10>P;P.fill(-1); unsigned lim=(1u<<n)-1;
 function<bool(int,unsigned)> go=[&](int k,unsigned unused){
  if(k==T.s)return true;
  int u=order[k];
  for(unsigned x=unused;x;x&=x-1){
   int y=__builtin_ctz(x);
   if(__builtin_popcount(a[y])<__builtin_popcount(req[u][0]) || n-1-__builtin_popcount(a[y])<__builtin_popcount(req[u][1]))continue;
   bool ok=true;
   for(int j=0;j<k&&ok;j++){
    int v=order[j],z=P[v];
    if((req[u][0]>>v)&1)ok=(a[y]>>z)&1;
    if((req[u][1]>>v)&1)ok=(a[z]>>y)&1;
   }
   if(ok){P[u]=y;if(go(k+1,unused^(1u<<y)))return true;}
  }return false;
 };
 return go(0,lim);
}
int main(int argc,char **argv){
 const vector<Test> targets={
  {"hot-r13-mixed",6,{{0,1},{0,5},{1,2},{1,3},{4,1}}},
  {"r12A",7,{{0,1},{0,6},{1,2},{1,3},{1,4},{1,5}}},
  {"r12B",7,{{0,1},{0,6},{1,2},{2,3},{2,4},{2,5}}},
  {"r12C",7,{{0,1},{0,6},{1,2},{2,3},{2,4},{4,5}}},
  {"r12D",7,{{0,1},{0,6},{1,2},{2,3},{3,4},{3,5}}},
  {"r12E",7,{{0,1},{0,6},{1,2},{1,3},{3,4},{4,5}}},
 };
 int cap=(argc>1?stoi(argv[1]):8);assert(cap>=7&&cap<=9);
 const vector<int> expected={0,1,1,2,4,12,56,456,6880,191536};
 vector<U> cur={0};
 for(int n=2;n<=cap;n++){
  unordered_set<U> D;
  for(U key:cur)for(U e=0;e<(1ull<<(n-1));e++)D.insert(canon(n,key|(e<<keybit(0,n-1))));
  cur.assign(D.begin(),D.end());sort(cur.begin(),cur.end());assert((int)cur.size()==expected[n]);
  cout<<"isotypes "<<n<<' '<<cur.size()<<endl;
  if(n<6)continue;
  for(const auto &T:targets)if(T.s<=n){
   size_t bad=0;U first=~0ull;
   for(U key:cur)if(!embeds(rows(n,key),n,T)){bad++;first=min(first,key);}
   cout<<T.name<<" n="<<n<<" bad="<<bad; if(bad)cout<<" example="<<first;cout<<endl;
  }
 }
}
