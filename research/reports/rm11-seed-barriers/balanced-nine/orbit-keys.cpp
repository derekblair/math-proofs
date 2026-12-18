#include <cstdlib>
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
using K=array<unsigned,12>;
int dot(int a,int b){return __builtin_parity(unsigned(a&b));}
int main(int ac,char**av){
 assert(ac==6);int budget=atoi(av[4]),siz=atoi(av[5]);assert(budget==6||budget==8||budget==10||budget==12);int dim=atoi(av[1]),n=1<<dim,u=atoi(av[2]),k=atoi(av[3]);
 assert(dim==6||dim==7);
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
   assert(q>0&&2*q<=n);for(int j=0;j<q&&q+j<n;j++)M[q+j]=x^M[j];
   self(self,i+1);
  }
 };gen(gen,0);assert(!G.empty());
 set<K>seen,srcSeen;V Id{};for(int x=0;x<n;x++)Id[x]=x;long long rows=0,capacity=0,unique=0;
 string line;
 while(getline(cin,line)){
  if(!line.starts_with("pin "))continue;
  stringstream t(line);string s;int lk,z,h;t>>s>>lk>>z>>h;
  assert(lk==k&&z>=1&&z<128&&h>=0&&h<=1);
  ++rows;int q=0,up=0;
  for(int x=0;x<128;x++)if(!F[x]&&dot(x,z)!=h)++up;
  vector<pair<int,int>> X;
  while(t>>s){auto p=s.find(':');int x=stoi(s.substr(0,p)),v=stoi(s.substr(p+1));assert(!F[x]||F[x]==v);
   X.emplace_back(x,v);q+=!F[x];if(F[x]&&dot(x,z)!=h)--up;
  }
  assert(int(X.size())==k);
  if(q>budget-k||up<2*k-2*((43-budget+20+4*budget-siz-u)/3)+4*q)continue;
  ++capacity;
  auto make=[&](const V&g)->K{
   if(dim==7){
    K a{};int i=0;for(auto [x,v]:X)a[i++]=2*g[x]+(v<0)+1;
    sort(a.begin(),a.end());return a;
   }
   array<unsigned,64>D{};
   for(auto [x,v]:X)D[g[x&63]]|=1u<<((x>>6)+2*(v<0));
   K a{};int j=0;
   array<int,7>base{},val{};
   for(int x=0;x<64;x++)if(D[x]){
    unsigned w=D[x],swap=((w&5)<<1)|((w&10)>>1);
    int a0=x|64,b=0;
    if(w!=swap){
     while(a0){int bit=countr_zero(unsigned(a0));if(base[bit]){a0^=base[bit];b^=val[bit];}
      else{base[bit]=a0;val[bit]=int(swap<w)^b;b=int(swap<w);break;}
     }
     if(b)w=swap;
    }
    a[j++]=(x<<4)|w;
   }
   return a;
  };
  K first=make(Id);if(dim==6&&!srcSeen.insert(first).second)continue;
  K best=first;for(auto &g:G)best=min(best,make(g));
  if(seen.insert(best).second){
   ++unique;
   if(getenv("KEY_ONLY")){
    for(auto x:best)cout<<x<<" ";
    cout<<'\n';
   }else cout<<line<<'\n';
  }
 }
 cerr<<"terminal sym "<<G.size()<<" rows "<<rows<<" capacity "<<capacity<<" orbits "<<unique<<"\n";
}
