#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
using V=array<int,128>;
using K=array<unsigned,18>;
int dot(int a,int b){return __builtin_parity(unsigned(a&b));}
int main(int ac,char**av){
 assert(ac==6);int budget=atoi(av[4]),siz=atoi(av[5]);assert(budget==6||budget==8||budget==10||budget==12||budget==18);int dim=atoi(av[1]),n=1<<dim,u=atoi(av[2]),k=atoi(av[3]);
 assert(dim==6);
 assert(0<=k&&k<=int(K{}.size()));
 V F{},A{};char s[8];assert(scanf("%7s",s)==1);
 for(int x=0;x<n;x++)assert(scanf("%d",&F[x])==1);
 for(int x=n;x<128;x++)F[x]=F[x&(n-1)];
 for(int x=0;x<n;x++)assert(scanf("%d",&A[x])==1);
 vector<int>S,L;
 for(int x=0;x<n;x++)if(A[x]%3)S.push_back(x);
 bool old[128]{true},pick[128]{};
 V coord{};int current=1;
 vector<int>b;
 for(int x:S)if(!old[x]){
  b.push_back(x);
  for(int i=0;i<current;i++)coord[i+current]=coord[i]^x,old[coord[i+current]]=true;
  current*=2;
 }
 assert(current==n);
 V M{};
 vector<V>G;
 auto gen=[&](auto self,int i)->void{
  if(i==dim){
   V dual{};
   for(int x=0;x<n;x++)if(A[coord[x]]!=A[M[x]])return;
   V idx{};for(int x=0;x<n;x++){int z=0;for(int j=0;j<dim;j++)z|=dot(x,M[1<<j])<<j;idx[z]=x;}
   for(int x=0;x<n;x++){int y=0;for(int j=0;j<dim;j++)y|=dot(x,b[j])<<j;dual[x]=idx[y];assert(F[x]==F[dual[x]]);}
   G.push_back(dual);return;
  }
  const int q=1<<i;
  for(int x:S){
   bool ok=true;for(int j=0;j<q;j++)if(M[j]==x){ok=false;break;}
   if(!ok||A[b[i]]!=A[x])continue;
   assert(q>0&&2*q<=n);for(int j=0;j<q;j++)M[q+j]=x^M[j];
   self(self,i+1);
  }
 };gen(gen,0);assert(!G.empty());

 set<unsigned long long> keys;
 V T{};int total=0;
 while(cin>>T[0]){
  for(int y=1;y<64;y++)assert(bool(cin>>T[y]));
  V B=T;
  for(int b=1;b<64;b*=2)for(int x=0;x<64;x++)if(!(x&b)){int u=B[x],v=B[x|b];B[x]=u+v;B[x|b]=u-v;}
  unsigned long long key=~0ULL;
  for(auto const &g:G){
   unsigned long long z=0;
   for(int x=0;x<64;x++)if(B[x]){assert(B[x]==64*F[x]&&F[x]);z|=1ULL<<g[x];}
   key=min(key,z);
  }
  total++;
  if(keys.insert(key).second){
   for(int y=0;y<64;y++)cout<<(y?" ":"")<<T[y];cout<<'\n';
  }
 }
 cerr<<"inactive symmetry "<<G.size()<<" original "<<total<<" representatives "<<keys.size()<<"\n";
}
