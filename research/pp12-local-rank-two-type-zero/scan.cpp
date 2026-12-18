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


Bits trans(Bits f,const int p[66]) {
 Bits q=0;for(int i=0;i<66;++i)if(f>>i&1)q|=(Bits)1<<p[i];
 return q;
}
vector<Set> translate(const vector<Set>& P,const int p[66]){
 vector<Set> out;
 for(auto s:P){for(Bits &f:s)f=trans(f,p);out.push_back(s);}
 return out;
}
int main(){
 int id=0;
 for(int i=0;i<12;++i)for(int j=0;j<i;++j)ID[i][j]=ID[j][i]=id++;
 int T[4][66];
 for(int g=0;g<4;++g)for(int i=0;i<12;++i)for(int j=0;j<i;++j)
   T[g][ID[i][j]]=ID[i^g][j^g];
 const int roots[3]={0,4,8};
 int idx,type,prior=-1;
 while(cin>>idx>>type){
  assert(type==0&&idx>prior&&idx<11679);prior=idx;
  Paint m;set<pair<int,int>> edges;
  for(auto &c:m){int used=0;for(auto &[u,v]:c){
    cin>>u>>v;assert(cin&&u<v&&v<12&&!(used&(1<<u|1<<v)));used|=(1<<u)|(1<<v);
    assert(edges.insert({u,v}).second);
  }}
  array<unique_ptr<Exact>,3> D;
  int best=0;
  for(int i=0;i<3;++i){
    D[i]=make_unique<Exact>(m,roots[i]);D[i]->run();
    if(D[i]->covers.size()<D[best]->covers.size())best=i;
  }
  const auto &A=D[best]->covers;
  long long links=0,walks=0,triangles=0,quad=0;
  if(!A.empty()){
   auto B=translate(A,T[1]);
   vector<vector<int>> back(B.size());
   for(int i=0;i<(int)A.size();++i)for(int j=0;j<(int)B.size();++j)
    if(link(A[i],B[j])){back[j].push_back(i);++links;}
   if(links){
    auto C=translate(A,T[2]);
    vector<Set> Z;
    for(int j=0;j<(int)B.size();++j)if(!back[j].empty())for(auto &c:C)if(link(B[j],c))
      for(int i:back[j]){
         ++walks;
         if(!link(A[i],c))continue;
         ++triangles;
         if(Z.empty())Z=translate(A,T[3]);
         for(auto &d:Z)quad+=link(A[i],d)&&link(B[j],d)&&link(c,d);
      }
   }
  }
  cout<<idx;for(auto &q:D)cout<<' '<<q->covers.size();
  cout<<' '<<roots[best]<<' '<<links<<' '<<walks<<' '<<triangles<<' '<<quad<<endl;
 }
 assert(cin.eof());
}
