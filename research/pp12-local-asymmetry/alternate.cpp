#include <string>
#include <memory>
#include <chrono>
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
Z incident[12]{};
int card(Z z){return __builtin_popcountll((uint64_t)(z>>64))+__builtin_popcountll((uint64_t)z);}
int low(Z z){uint64_t t=z;return t?__builtin_ctzll(t):64+__builtin_ctzll((uint64_t)(z>>64));}
struct Domain{
 vector<int> M[11]; vector<Z> factors,bins[66];
 vector<G> part;
 int D[12]{};
 Z edge[11]{},tail[12]{};
 G gp{};
 void build(int j,int c,Z z,Z active,int mask){
   if(c==11){assert(!mask);factors.push_back(z);return;}
   Z f=edge[c]&active;
   if(!f)return;
   if(c>=5 && c<=8){
    Z future=tail[c]&active;
    for(unsigned v=mask;v;v&=v-1){
      int u=__builtin_ctz(v);
      if(card(future&incident[u])<2-D[u])return;
    }
   }
   for(int e:M[c])if(f>>e&1){
      int u=END0[e],v=END1[e];++D[u];++D[v];
      Z available=active;int need=mask;
      if(D[u]==2){available&=~incident[u];need^=1<<u;}
      if(D[v]==2){available&=~incident[v];need^=1<<v;}
      build(j,c+1,z|((Z)1<<e),available,need);
      --D[u];--D[v];
   }
 }
 void cover(Z z,int d){
   if(!z){assert(d==5);part.push_back(gp);return;}
   for(Z f:bins[low(z)])if((z&f)==f){gp[d]=f;cover(z^f,d+1);}
 }
 Domain(int j,const array<array<int,6>,11>& P){
   for(int c=0;c<11;++c)for(int e:P[c])if(END0[e]!=j&&END1[e]!=j)M[c].push_back(e);
   for(int c=0;c<11;++c)for(int e:M[c])edge[c]|=(Z)1<<e;
   for(int c=10;c>=0;--c)tail[c]=tail[c+1]|edge[c];
   build(j,0,0,tail[0],4095^(1<<j));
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





int main(int argc,char **argv){
 vector<int> order{3,2,1,0};
 if(argc!=1){
  assert(argc==2);
  string q=argv[1];assert(q.size()==4);
  for(int i=0;i<4;++i)order[i]=q[i]-'0';
  auto v=order;sort(v.begin(),v.end());assert((v==vector<int>{0,1,2,3}));
 }
 int k=0;
 for(int i=0;i<12;++i)for(int j=i+1;j<12;++j){
  ID[i][j]=ID[j][i]=k;END0[k]=i;END1[k]=j;incident[i]|=(Z)1<<k;incident[j]|=(Z)1<<k;++k;
 }
 int idx,lab,prev=-1;
 while(cin>>idx>>lab){
  assert(idx>prev&&0<=lab&&lab<1933);prev=idx;
  array<array<int,6>,11> P;
  for(auto &F:P)for(auto &e:F){int u,v;cin>>u>>v;assert(cin&&u<v&&v<12);e=ID[u][v];}
  array<unique_ptr<Domain>,4> Dm,other;
  vector<pair<size_t,int>> sizes;
  int status=2,r=-1,s=-1,mask=0;
  long long comparisons=0,L=0,W=0,C=0,Q=0;
  auto mate=[&](int i)->const vector<G>&{
      if(!other[i])other[i]=make_unique<Domain>(5+2*i,P);
      assert(other[i]->part.size()==Dm[i]->part.size());
      return other[i]->part;
  };
  for(int j:order){
    Dm[j]=make_unique<Domain>(4+2*j,P);
    const auto &A=Dm[j]->part;
    sizes.emplace_back(A.size(),j);
    if(A.empty()){r=j;status=0;break;}
    if(A.size()>500)continue;
    mask|=1<<j;
    bool okpair=false;
    for(const auto &Y:mate(j)){
      for(const auto &X:A){++comparisons;if(ok(X,Y)){okpair=true;break;}}
      if(okpair)break;
    }
    if(!okpair){r=j;status=1;break;}
  }
  if(status==2){
   assert(sizes.size()==4);
   sort(sizes.begin(),sizes.end());
   r=sizes[0].second;s=sizes[1].second;
   const auto &A=Dm[r]->part;
   const auto &Dm3=Dm[s]->part;
   for(const auto &Y:mate(r)){
      vector<const G*> before;
      for(const auto &X:A)if(ok(X,Y))before.push_back(&X);
      L+=before.size();
      if(before.empty())continue;
      for(const auto &Z:Dm3)if(ok(Y,Z))for(const auto X:before){
         ++W;
         if(!ok(*X,Z))continue;
         ++C;
         for(const auto &T:mate(s))Q+=ok(*X,T)&&ok(Y,T)&&ok(Z,T);
      }
   }
  }
  cout<<idx<<' '<<lab<<' '<<status;
  for(int i=0;i<4;++i)cout<<' '<<(Dm[i]?(long long)Dm[i]->part.size():-1);
  cout<<' '<<4+2*r<<' '<<(s<0?-1:4+2*s)<<' '<<mask<<' '<<comparisons<<' '<<L<<' '<<W<<' '<<C<<' '<<Q<<endl;
 }
 assert(cin.eof());
}
