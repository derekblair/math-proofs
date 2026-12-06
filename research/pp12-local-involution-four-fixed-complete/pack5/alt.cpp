#include <memory>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Z=__uint128_t;
using G=array<Z,5>;
int END0[66],END1[66],ID[12][12];
int card(Z z){return __builtin_popcountll((uint64_t)(z>>64))+__builtin_popcountll((uint64_t)z);}
int low(Z z){uint64_t t=z;return t?__builtin_ctzll(t):64+__builtin_ctzll((uint64_t)(z>>64));}
struct Domain{
 vector<int> M[11]; vector<Z> factors,bins[66];
 vector<G> part;
 int D[12]{};
 G gp{};
 void build(int j,int c,Z z) {
   if(c==11){
     for(int i=0;i<12;++i)assert(D[i]==(i==j?0:2));
     factors.push_back(z);return;
   }
   for(int e:M[c]){
      int u=END0[e],v=END1[e];
      if(D[u]<2&&D[v]<2){++D[u];++D[v];build(j,c+1,z|((Z)1<<e));--D[u];--D[v];}
   }
 }
 void cover(Z z,int d){
   if(!z){assert(d==5 && part.size()<20000);part.push_back(gp);return;}
   for(Z f:bins[low(z)])if((z&f)==f){gp[d]=f;cover(z^f,d+1);}
 }
 Domain(int j,const array<array<int,6>,11>& P){
   for(int c=0;c<11;++c)for(int e:P[c])if(END0[e]!=j&&END1[e]!=j)M[c].push_back(e);
   build(j,0,0);
   for(Z f:factors)for(Z z=f;z;z&=z-1)bins[low(z)].push_back(f);
   Z all=0;for(int e=0;e<66;++e)if(END0[e]!=j&&END1[e]!=j)all|=(Z)1<<e;
   cover(all,0);
 }
};
bool ok(const G&a,const G&b){
 int C[5]{};
 for(Z z:a){
   int n=0;
   for(int j=0;j<5;++j){
     int s=card(z&b[j]);
     if(s==1){++n;++C[j];}
     else if(s!=2)return false;
   }
   if(n!=1)return false;
 }
 return all_of(C,C+5,[](int n){return n==1;});
}




int main(){
 int k=0;
 for(int i=0;i<12;++i)for(int j=i+1;j<12;++j){
  ID[i][j]=ID[j][i]=k;END0[k]=i;END1[k++]=j;
 }
 int idx,lab,prev=-1;
 while(cin>>idx>>lab){
  assert(idx>prev&&idx<34042&&0<=lab&&lab<6);prev=idx;
  array<array<int,6>,11> P;
  for(auto &F:P)for(auto &e:F){int u,v;cin>>u>>v;assert(cin&&u<v&&v<12);e=ID[u][v];}
  vector<unique_ptr<Domain>> Dm;
  vector<pair<size_t,int>> sizes;
  for(int v:{4,6,8,10}){
    Dm.push_back(make_unique<Domain>(v,P));sizes.emplace_back(Dm.back()->part.size(),v);
    if(Dm.back()->part.empty())break;
  }
  sort(sizes.begin(),sizes.end());
  int r=sizes[0].second,s=-1;
  auto &A=Dm[(r-4)/2]->part;
  long long links=0,paths=0,tri=0,quad=0;
  if(!A.empty()){
    assert(sizes.size()==4);s=sizes[1].second;
    auto &C=Dm[(s-4)/2]->part;
    Domain Db(r+1,P);assert(Db.part.size()==A.size());
    vector<vector<const G*>> next;
    for(auto &b:Db.part){
       next.emplace_back();
       for(auto &a:A)if(ok(a,b))next.back().push_back(&a);
       links+=next.back().size();
    }
    if(links){
      unique_ptr<Domain> D3;
      for(size_t t=0;t<Db.part.size();++t)if(!next[t].empty()){
         auto &b=Db.part[t];
         for(auto &c:C)if(ok(b,c))
          for(auto a:next[t]){
             ++paths;
             if(!ok(*a,c))continue;
             ++tri;
             if(!D3){D3=make_unique<Domain>(s+1,P);assert(D3->part.size()==C.size());}
             for(auto &d:D3->part)quad+=ok(*a,d)&&ok(b,d)&&ok(c,d);
          }
      }
    }
  }
  cout<<idx<<' '<<lab;
  for(int i=0;i<4;++i)cout<<' '<<(i<(int)Dm.size()?(long long)Dm[i]->part.size():-1);
  cout<<' '<<r<<' '<<s<<' '<<links<<' '<<paths<<' '<<tri<<' '<<quad<<endl;
 }
 assert(cin.eof());
}
