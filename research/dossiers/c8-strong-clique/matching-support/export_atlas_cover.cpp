#include <algorithm>
#include <array>
#include <cassert>
#include <functional>
#include <iostream>
#include <numeric>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using G=array<unsigned,16>;
using U=__uint128_t;
using E=pair<int,int>;
int pc(unsigned x){return __builtin_popcount(x);}
int lo(unsigned x){return __builtin_ctz(x);}
void add(G&A,int x,int y){A[x]|=1u<<y;A[y]|=1u<<x;}
bool path(const G&A,int n,int x,int y,int d){
 auto walk=[&](auto&&self,int v,unsigned R,int l)->bool{
  if(l==1)return A[v]>>y&1;
  for(unsigned q=A[v]&R;q;q&=q-1)if(self(self,lo(q),R^(q&-q),l-1))return true;
  return false;
 };
 return walk(walk,x,((1u<<n)-1)^((1u<<x)|(1u<<y)),d);
}
bool covered(const G&A,int i,int j,int n){
 for(int r=0;r<n;r+=2){
  unsigned mask=3u<<r;
  if((mask&((1u<<i)|(1u<<j)))||((A[i]|A[j])&mask))continue;
  return false;
 }
 return true;
}
U key(const G&A,int m,array<int,16>& witness){
 const int n=2*m;
 vector<int> colors(n);
 for(int i=0;i<n;i++)colors[i]=pc(A[i])*8+pc(A[i^1]);
 for(int k=0;k<n;k++){
  vector<vector<int>> S(n);
  for(int i=0;i<n;i++){
   for(unsigned q=A[i]^(1u<<(i^1));q;q&=q-1)S[i].push_back(colors[lo(q)]);
   sort(S[i].begin(),S[i].end());
   S[i].insert(S[i].begin(),{colors[i],colors[i^1]});
  }
  auto T=S;sort(T.begin(),T.end());T.erase(unique(T.begin(),T.end()),T.end());
  vector<int>D(n);
  for(int i=0;i<n;i++)D[i]=lower_bound(T.begin(),T.end(),S[i])-T.begin();
  if(D==colors)break;
  colors.swap(D);
 }
 map<pair<int,int>,vector<int>> M;
 for(int i=0;i<m;i++)M[minmax(colors[2*i],colors[2*i+1])].push_back(i);
 vector<vector<int>> Q;for(auto&[c,v]:M)Q.push_back(v);
 int P[16]{};
 U best=~U(0);
 auto solve=[&](auto&&self,int z,int used)->void{
  if(z==int(Q.size())){
   U out=0;int b=0;
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++,b++)if(A[P[i]]>>P[j]&1)out|=U(1)<<b;
   if(out<best){best=out; copy(P,P+n,witness.begin());}return;
  }
  auto p=Q[z];
  do{
   auto orient=[&](auto&&it,int s)->void{
    if(s==int(p.size())){self(self,z+1,used+s);return;}
    int x=2*p[s],y=x+1;
    if(colors[x]>colors[y])swap(x,y);
    P[2*(used+s)]=x;P[2*(used+s)+1]=y;it(it,s+1);
    if(colors[x]==colors[y]){P[2*(used+s)]=y;P[2*(used+s)+1]=x;it(it,s+1);}
   };
   orient(orient,0);
  }while(next_permutation(p.begin(),p.end()));
 };
 solve(solve,0,0);
 return best;
}
#include <fstream>
#include <sstream>

bool path7(const G&A,int n,int x,int y,array<int,8>& p){
 p[0]=x; p[7]=y;
 auto walk=[&](auto&&self,int v,unsigned R,int d)->bool{
  if(d==7)return A[v]>>y&1;
  for(unsigned q=A[v]&R;q;q&=q-1){
   p[d]=lo(q);
   if(self(self,p[d],R^(q&-q),d+1))return true;
  }
  return false;
 };
 return walk(walk,x,((1u<<n)-1)^((1u<<x)|(1u<<y)),1);
}
struct Canon { int idx; array<int,16> witness; };
int main(int argc,char**argv){
 int k=atoi(argv[1]),n=2*k,m;
 vector<G> seeds;
 while(cin>>m){
  G a{};
  for(int j=0;j<2*m;j++)cin>>a[j];
  if(m==k)seeds.push_back(a);
 }
 map<U,Canon> canon;
 ifstream charts(argv[2]);
 string line;
 int row=0;
 while(getline(charts,line)){
  istringstream in(line); char A; int z;
  in>>A>>z;
  G g{};
  for(int i=0;i<n;i++)in>>g[i];
  array<int,16> p{};
  U h=key(g,k,p);
  assert(canon.emplace(h,Canon{row++,p}).second);
 }
 assert(row==(k==4?2637:k==5?471:14));
 size_t leaves=0,cycles=0,branches=0;
 for(size_t i=0;i<seeds.size();++i){
  vector<E> edges;
  for(int a=0;a<n;++a)for(int b=a+1;b<n;++b)
   if(!(seeds[i][a]>>b&1))edges.emplace_back(a,b);
  cout<<"B "<<i<<'\n';
  auto go=[&](auto&&self,G A,size_t d)->void{
   if(d==edges.size()){
    array<int,16> wp{},perm{};
    U h=key(A,k,wp);
    auto it=canon.find(h); assert(it!=canon.end());
    for(int j=0;j<n;j++)perm[wp[j]]=it->second.witness[j];
    unsigned long long packed=0;
    for(int j=0;j<n;j++)packed|=1ULL*perm[j]<<(4*j);
    cout<<"L "<<it->second.idx<<' '<<packed<<'\n';++leaves;return;
   }
   auto [x,y]=edges[d];
   array<int,8> p{};
   ++branches;
   if(path7(A,n,x,y,p)){
    unsigned long long packed=0;
    for(int j=0;j<8;j++)packed|=1ULL*p[j]<<(4*j);
    cout<<"C "<<packed<<'\n';++cycles;
    self(self,A,d+1);
   }else{
    cout<<"S\n";
    self(self,A,d+1);
    add(A,x,y);self(self,A,d+1);
   }
  };
  go(go,seeds[i],0);
 }
 cerr<<"size "<<k<<" charts "<<canon.size()<<" leaf "<<leaves
     <<" cycle "<<cycles<<" branch "<<branches<<'\n';
}
