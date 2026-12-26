#include <memory>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using Bits=__uint128_t;
using Set=array<Bits,5>;
using Match=array<pair<int,int>,6>;
using Paint=array<Match,11>;
int ID[12][12];
int ct(Bits v){return __builtin_popcountll((uint64_t)(v>>64))+__builtin_popcountll((uint64_t)v);}
struct Exact{
 int missing,n[12]{};
 Paint M;
 vector<Bits> factors;
 vector<Set> covers;
 vector<Bits> linked[66];
 Set stack{};
 Exact(const Paint&m,int j):missing(j),M(m){}
 void rainbow(unsigned unfixed,Bits E){
  if(!unfixed){factors.push_back(E);return;}
  int c=-1,best=7;
  for(int k=0;k<11;++k)if(unfixed>>k&1){
   int m=0;
   for(auto [u,v]:M[k])m+= (n[u]<2 && n[v]<2 && u!=missing && v!=missing);
   if(m<best){c=k;best=m;}
  }
  for(auto [u,v]:M[c])if(u!=missing&&v!=missing&&n[u]<2&&n[v]<2){
   n[u]++;n[v]++;rainbow(unfixed^(1u<<c),E|((Bits)1<<ID[u][v]));n[u]--;n[v]--;
  }
 }
 void exact(Bits E,int h){
  if(!E){assert(h==5 && covers.size()<20000);covers.push_back(stack);return;}
  int k=-1,best=10000;
  for(int i=0;i<66;++i)if((E>>i)&1){
   int c=0;
   for(Bits z:linked[i])c+= (z&E)==z;
   if(c<best){best=c;k=i;}
  }
  for(Bits z:linked[k])if((z&E)==z){stack[h]=z;exact(E^z,h+1);}
 }
 void run(){
  rainbow((1<<11)-1,0);
  for(Bits z:factors)for(int k=0;k<66;++k)if(z>>k&1)linked[k].push_back(z);
  Bits E=0;
  for(int i=0;i<12;++i)for(int j=0;j<i;++j)if(i!=missing&&j!=missing)E|=(Bits)1<<ID[i][j];
  exact(E,0);
 }
};
bool link(const Set&a,const Set&b){
 int B[5]={};
 for(auto f:a){
  int k=0;
  for(int i=0;i<5;++i){
   int c=ct(f&b[i]);
   if(c==1){++k;++B[i];}
   else if(c!=2)return false;
  }
  if(k!=1)return false;
 }
 for(int x:B)if(x!=1)return false;
 return true;
}

int main(){
 int id=0;for(int i=0;i<12;++i)for(int j=0;j<i;++j)ID[i][j]=ID[j][i]=id++;
 const int roots[4]={0,4,8,10};
 for(int t=0;t<2199;++t){
  int type;cin>>type;assert(cin&&type==1);
  Paint m;set<pair<int,int>> pairs;
  for(auto &c:m){int used=0;for(auto &[u,v]:c){
    cin>>u>>v;assert(u<v&&v<12&&(used&(1<<u|1<<v))==0);used|=(1<<u)|(1<<v);
    assert(pairs.insert({u,v}).second);
  }}
  array<unique_ptr<Exact>,4> D;
  int u=0;
  for(int i=0;i<4;++i){
    D[i]=make_unique<Exact>(m,roots[i]);D[i]->run();
    if(D[i]->covers.size()<D[u]->covers.size())u=i;
  }
  int x=roots[u],y=x+1,z=x+2;
  int r=-1;
  if(u>=2){
    for(int i=0;i<4;++i)if(i!=u&&(r<0||D[i]->covers.size()<D[r]->covers.size()))r=i;
    assert(r>=0);z=roots[r];
  }
  int e=0,w=0,h=0;
  const auto &A=D[u]->covers;
  if(!A.empty()){
    Exact bb(m,y);bb.run();
    const auto &B=bb.covers;
    assert(A.size()==B.size());
    vector<vector<int>> prev(B.size());
    for(int i=0;i<(int)A.size();++i)for(int j=0;j<(int)B.size();++j)
      if(link(A[i],B[j])){prev[j].push_back(i);++e;}
    if(e){
      unique_ptr<Exact> cc;
      if(r<0){cc=make_unique<Exact>(m,z);cc->run();assert(cc->covers.size()==A.size());}
      const auto &C=(r<0?cc:D[r])->covers;
      for(int j=0;j<(int)B.size();++j)if(!prev[j].empty())for(const auto &c:C)if(link(B[j],c))
        for(int i:prev[j]){++w;h+=link(A[i],c);}
    }
  }
  cout<<t;for(auto &q:D)cout<<' '<<q->covers.size();
  cout<<' '<<x<<' '<<y<<' '<<z<<' '<<e<<' '<<w<<' '<<h<<endl;
 }
}
