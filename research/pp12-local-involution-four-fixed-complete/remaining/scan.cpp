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
 const auto move=[](int x){return x>=4?(x^1):x;};
 int T[66];for(int i=0;i<12;++i)for(int j=0;j<i;++j)T[ID[i][j]]=ID[move(i)][move(j)];
 int idx,lab,prior=-1;
 constexpr size_t budget=250000;
 while(cin>>idx>>lab){
  assert(idx>prior&&idx<34042&&0<=lab&&lab<6);prior=idx;
  Paint m;set<pair<int,int>> edges;
  for(auto &c:m){int used=0;for(auto &[u,v]:c){
    cin>>u>>v;assert(cin&&u<v&&v<12&&!(used&(1<<u|1<<v)));used|=(1<<u)|(1<<v);
    assert(edges.insert({u,v}).second);
  }}
  array<unique_ptr<Exact>,4> D;
  array<vector<Set>,4> mates;
  vector<pair<size_t,int>> ranks;
  int a=-1,b=-1,status=2,mask=0;
  long long probes=0,links=0,walks=0,triangles=0,quad=0;
  auto partner=[&](int i)->const vector<Set>&{
      if(mates[i].empty())mates[i]=translate(D[i]->covers,T);
      return mates[i];
  };
  for(int i=0;i<4;++i){
    D[i]=make_unique<Exact>(m,4+2*i);D[i]->run();
    const auto &A=D[i]->covers;
    ranks.push_back({A.size(),i});
    if(A.empty()){a=i;status=0;break;}
    if(A.size()*A.size()>budget)continue;
    const auto &B=partner(i);
    mask|=1<<i;
    bool found=false;
    for(const auto &x:A){
      for(const auto &y:B){++probes;if(link(x,y)){found=true;break;}}
      if(found)break;
    }
    if(!found){a=i;status=1;break;}
  }
  if(status==2){
   assert(ranks.size()==4);
   sort(ranks.begin(),ranks.end());
   a=ranks[0].second;b=ranks[1].second;
   const auto &A=D[a]->covers;
   const auto &B=partner(a);
   const auto &C=D[b]->covers;
   vector<vector<int>> back(B.size());
   for(int i=0;i<(int)A.size();++i)for(int j=0;j<(int)B.size();++j)
    if(link(A[i],B[j])){back[j].push_back(i);++links;}
   if(links){
    for(int j=0;j<(int)B.size();++j)if(!back[j].empty())for(auto &c:C)if(link(B[j],c))
      for(int i:back[j]){
         ++walks;
         if(!link(A[i],c))continue;
         ++triangles;
         for(auto &d:partner(b))quad+=link(A[i],d)&&link(B[j],d)&&link(c,d);
      }
   }
  }
  cout<<idx<<' '<<lab<<' '<<status;
  for(auto &q:D)cout<<' '<<(q?(long long)q->covers.size():-1);
  cout<<' '<<4+2*a<<' '<<(b<0?-1:4+2*b)<<' '<<mask<<' '<<probes<<' '<<links
      <<' '<<walks<<' '<<triangles<<' '<<quad<<endl;
 }
 assert(cin.eof());
}
