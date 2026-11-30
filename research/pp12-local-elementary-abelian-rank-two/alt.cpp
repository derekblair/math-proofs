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
 for(int u=0;u<12;++u)for(int v=u+1;v<12;++v){
   ID[u][v]=ID[v][u]=k;END0[k]=u;END1[k++]=v;
 }
 for(int i=0;i<337;++i){
   int ty;cin>>ty;assert(cin&&(ty==4||ty==8));
   array<array<int,6>,11> P;
   for(auto &F:P)for(auto &e:F){int u,v;cin>>u>>v;e=ID[u][v];}
   Domain A(0,P),B(1,P),C(2,P);
   int edges=0,paths=0,closed=0;
   for(auto &b:B.part){
      vector<const G*> into;
      for(auto &a:A.part)if(ok(a,b))into.push_back(&a);
      edges+=into.size();
      if(into.empty())continue;
      for(auto &c:C.part)if(ok(b,c))
          for(auto a:into){++paths;if(ok(*a,c))++closed;}
   }
   cout<<i<<' '<<A.factors.size()<<' '<<A.part.size()<<' '<<edges<<' '<<paths<<' '<<closed<<'\n';
 }
}
