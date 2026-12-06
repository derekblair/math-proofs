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
 const int n=1086;
 for(int t=0;t<n;++t){
  Paint m;set<pair<int,int>> pairs;
  for(auto &c:m){int used=0;for(auto &[u,v]:c){
   cin>>u>>v;assert(u<v&&(used&(1<<u|1<<v))==0);used|=(1<<u)|(1<<v);
   assert(pairs.insert({u,v}).second);
  }}
  assert(pairs.size()==66);
  Exact a(m,0),b(m,1),c(m,2);a.run();b.run();c.run();
  vector<vector<int>> back(b.covers.size());
  int n0=0,n1=0,n2=0;
  for(int p=0;p<(int)a.covers.size();++p)for(int q=0;q<(int)b.covers.size();++q)
    if(link(a.covers[p],b.covers[q])){back[q].push_back(p);n0++;}
  for(int q=0;q<(int)b.covers.size();++q)if(!back[q].empty())
   for(auto &h:c.covers)if(link(b.covers[q],h))
    for(int p:back[q]){
      ++n1;
      if(!link(a.covers[p],h))continue;
      ++n2;
      Exact d(m,3);d.run();
      int left_only=0;
      for(auto &outside:d.covers)left_only+=link(a.covers[p],outside);
      assert(left_only==0);
      cerr<<t<<' '<<d.factors.size()<<' '<<d.covers.size()<<' '<<left_only<<'\n';
    }
  assert(a.factors.size()==b.factors.size()&&b.factors.size()==c.factors.size());
  assert(a.covers.size()==b.covers.size()&&b.covers.size()==c.covers.size());
  cout<<t<<' '<<a.factors.size()<<' '<<a.covers.size()<<' '<<n0<<' '<<n1<<' '<<n2<<'\n';
 }
}
