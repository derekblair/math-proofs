#include <cstdint>
#include <algorithm>
#include <array>
#include <fstream>
#include <functional>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U=unsigned int;using B=__uint128_t;
constexpr int n=18;
using E=pair<int,int>;using L=vector<E>;
void chk(bool x){if(!x)throw runtime_error("audit invariant failed");}
int pop(U& v){int x=__builtin_ctz(v);v&=v-1;return x;}
int pop(B& v){int x=(uint64_t)v?__builtin_ctzll(v):64+__builtin_ctzll(v>>64);v&=v-1;return x;}
array<U,n> unpack(const L& a){array<U,n> r{};for(auto [x,y]:a){r[x]|=1u<<y;r[y]|=1u<<x;}return r;}
vector<B> make(const vector<L>& H){
 vector<B> A(n*(1+H.size()));
 for(int i=0;i<(int)H.size();i++)for(auto [a,b]:H[i]){
  int x=i*n+a,y=(i+1)*n+b;A[x]|=B(1)<<y;A[y]|=B(1)<<x;
 }
 return A;
}
bool literal(const vector<L>& H){
 auto G=make(H);int start=n*H.size(),end=G.size();
 for(int root=start;root<end;root++){
  auto dfs=[&](auto&& self,int v,int k,B used)->bool{
   if((k==3||k==7)&&(G[v]>>root&1))return true;
   if(k==7)return false;
   B f=G[v]&~used;
   while(f){int y=pop(f);if((y<start||y>root)&&self(self,y,k+1,used|B(1)<<y))return true;}
   return false;
  };
  if(dfs(dfs,root,0,B(1)<<root))return true;
 }
 return false;
}
array<U,n> options(const vector<L>& H){
 auto G=make(H);int start=n*H.size(),end=G.size();
 array<U,n> A{};A.fill((1u<<n)-1);
 for(int root=start;root<end;root++){
  A[root-start]&=~(1u<<(root-start));
  auto dfs=[&](auto&& self,int v,int d,B used)->void{
   if((d==2||d==6)&&v>=start)A[root-start]&=~(1u<<(v-start));
   if(d==6)return;
   B q=G[v]&~used;while(q){int y=pop(q);self(self,y,d+1,used|B(1)<<y);}
  };
  dfs(dfs,root,0,B(1)<<root);
 }
 return A;
}
using Sink=function<void(const L&)>;
void factors(array<U,n> A,const Sink& sink,array<U,n> P={},bool prune=false){
 array<int,n> r;r.fill(2);L result;
 auto rec = [&](auto&& dfs,array<U,n> U0,array<int,n> demand)->void{
  int x=-1,score=100;
  for(int i=0;i<n;i++)if(demand[i]){
   int v=__builtin_popcount(U0[i])-demand[i];if(v<0)return;
   if(v<score){score=v;x=i;}
  }
  if(x<0){sink(result);return;}
  U chk=U0[x];
  while(chk){
   int a=pop(chk);
   U second=demand[x]==1?(1u<<a):chk;
   while(second){
    int b=pop(second);auto U1=U0;auto d=demand;d[x]=0;
    for(int i=0;i<n;i++)U1[i]&=~(1u<<x);
    U1[x]=0;
    vector<int> set{a};if(demand[x]==2)set.push_back(b);
    vector<int> done;bool bad=false;
    for(int y:set){
     if(prune){
      if(P[x]>>y&1){bad=true;break;}
      U q=P[x]&~(1u<<y);
      while(q){int z=pop(q);if(P[z]&P[y]&~((1u<<x)|(1u<<y))){bad=true;break;}}
      if(bad)break;
     }
     P[x]|=1u<<y;P[y]|=1u<<x;done.push_back(y);
     result.push_back({min(x,y),max(x,y)});
     if(!--d[y]){U1[y]=0;for(int j=0;j<n;j++)U1[j]&=~(1u<<y);}
    }
    if(!bad)dfs(dfs,U1,d);
    for(int v:done){P[x]^=1u<<v;P[v]^=1u<<x;result.pop_back();}
   }
  }
 };
 rec(rec,A,r);
}
L append(L E,bool reverse=false){
 sort(E.begin(),E.end());L a;
 for(int i=0;i<n;i++)for(auto j:{E[i].first,E[i].second})a.push_back(reverse?std::pair<int,int>{i,j}:std::pair<int,int>{j,i});
 return a;
}
array<U,n> prev(const L& E){
 array<vector<int>,n> l;
 for(auto [a,b]:E)l[a].push_back(b);
 L P;
 for(auto& z:l){chk(z.size()==2);P.emplace_back(z[0],z[1]);}
 return unpack(P);
}
L graph6(string s){
 chk(s[0]-63==n);int p=0;L es;
 for(int j=0;j<n;j++)for(int i=0;i<j;i++,p++){
  if((s.at(1+p/6)-63)>>(5-p%6)&1)es.emplace_back(i,j);
 }
 chk(es.size()==2*n);return es;
}
int main(int argc,char** argv){
 int begin=argc>1?atoi(argv[1]):1,end=argc>2?atoi(argv[2]):64;
 ifstream file("seed18.g6");string s;int id=0;
 while(file>>s){
  id++;if(id<begin||id>end)continue;
  L G=graph6(s);vector<L> literal_good;
  size_t starts=0,candidate=0,good=0,fifth=0;
  factors(unpack(G),[&](const L& R){
   starts++;auto A=unpack(R);L Q;
   for(auto [i,j]:G)if(!(A[i]>>j&1))Q.emplace_back(i,j);
   vector<L> base{append(R,true),append(Q)};
   auto num=options(base);
   if(any_of(num.begin(),num.end(),[](U a){return __builtin_popcount(a)<2;}))return;
   factors(num,[&](const L& T){
    candidate++;auto H=base;H.push_back(append(T));
    if(literal(H))return;
    good++;
    auto A=options(H);if(any_of(A.begin(),A.end(),[](U a){return __builtin_popcount(a)<2;}))return;
    factors(A,[&](const L& S){
     auto I=H;I.push_back(append(S));if(literal(I))return;fifth++;
     ofstream w("CXX-WITNESS18.json");w<<'[';
     for(size_t k=0;k<I.size();k++){if(k)w<<',';w<<'[';for(size_t z=0;z<I[k].size();z++){
       if(z)w<<',';w<<'['<<I[k][z].first<<','<<I[k][z].second<<']';
     }w<<']';}w<<']';w.close();
     cout<<"WITNESS5 "<<id<<" "<<starts<<" "<<good<<endl;exit(0);
    },prev(H.back()),true);
   },prev(base.back()),true);
  });
  cout<<id<<" "<<starts<<" "<<candidate<<" "<<good<<" "<<fifth<<endl;
 }
}
