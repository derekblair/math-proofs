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

int main(){
 const vector<Test> targets={
{"16[1,1,1,12[11[10]]]",9,{{0,1},{0,2},{1,3},{1,4},{1,5},{1,6},{6,7},{7,8}}},
{"16[1,1,13[12[11[10]]]]",9,{{0,1},{0,2},{1,3},{1,4},{1,5},{5,6},{6,7},{7,8}}},
{"16[1,14[1,12[11[10]]]]",9,{{0,1},{0,2},{1,3},{1,4},{4,5},{4,6},{6,7},{7,8}}},
{"16[15[1,1,12[11[10]]]]",9,{{0,1},{0,2},{1,3},{3,4},{3,5},{3,6},{6,7},{7,8}}},
{"16[15[1,13[12[11[10]]]]]",9,{{0,1},{0,2},{1,3},{3,4},{3,5},{5,6},{6,7},{7,8}}},
{"16[15[14[1,12[11[10]]]]]",9,{{0,1},{0,2},{1,3},{3,4},{4,5},{4,6},{6,7},{7,8}}},
{"16[1,14[13[12[11[10]]]]]",9,{{0,1},{0,2},{1,3},{1,4},{4,5},{5,6},{6,7},{7,8}}},

 };
 const vector<int> expected={0,1,1,2,4,12,56,456,6880,191536};
 vector<U> cur={0};
 for(int n=2;n<=9;n++){
  unordered_set<U> D;
  size_t cases=0;
  for(U key:cur)for(U e=0;e<(1ull<<(n-1));e++){ D.insert(canon(n,key|(e<<keybit(0,n-1))));cases++; }
  cur.assign(D.begin(),D.end());sort(cur.begin(),cur.end());assert((int)cur.size()==expected[n]);
  cout<<"isotypes "<<n<<' '<<cur.size()<<" extensions="<<cases<<endl;
 }
 for(const auto &T:targets){
  vector<U> bad,unique;
  for(U key:cur)if(!embeds(rows(9,key),9,T))bad.push_back(key);
  size_t tested=0,mis=0;
  for(U key:bad)for(U e=0;e<(1ull<<9);e++){
   U k=key|(e<<keybit(0,9)); tested++;
   if(!embeds(rows(10,k),10,T)){if(mis<5)cerr<<"miss "<<T.name<<' '<<k<<endl;mis++;}
  }
  cout<<T.name<<" bad9="<<bad.size()<<" extended="<<tested<<" bad10="<<mis<<endl;
 }
}
