#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <sstream>
#include <unordered_set>
#include <vector>
using namespace std;
using R=array<int,128>;
using U=uint64_t;
int C(int x,int y){return popcount(unsigned(x&y))%2?-1:1;}
int sig(int v){for(int p:{6,-2,-10,-18}){if(v==p)return 1;if(v==-p)return -1;}return 0;}
void H(R&a){for(int b=1;b<128;b*=2)for(int y=0;y<128;y++)if(!(y&b)){int u=a[y],v=a[y|b];a[y]=u+v;a[y|b]=u-v;}}
int rankq(R q){
 for(int b=1;b<128;b*=2)for(int y=0;y<128;y++)if(y&b)q[y]^=q[y^b];
 for(int y=0;y<128;y++)if(popcount(unsigned(y))>2&&q[y])return -1;
 array<int,7> e{};int r=0;
 for(int i=0;i<7;i++){
  int v=0;for(int j=0;j<7;j++)if(i!=j)v|=q[(1<<i)|(1<<j)]<<j;
  while(v){int j=countr_zero(unsigned(v));if(e[j])v^=e[j];else{e[j]=v;++r;break;}}
 }
 return r;
}
int main(int ac,char**av){
 assert(ac==3);int k=atoi(av[1]);assert(k==16||k==18);
 R F{},A{};string s;cin>>s;assert(s=="rep");
 for(int x=0;x<64;x++){cin>>F[x];F[x+64]=F[x];}
 for(int x=0;x<64;x++)cin>>A[x];
 R B=F;H(B);assert(B==A);
 vector<int>P;for(int y=0;y<64;y++)if(A[y]==26)P.push_back(y);
 assert(P.size()==8);
 int e[8][8]{},idx=0;
 vector<pair<int,int>>edges;
 for(int i=0;i<8;i++)for(int j=i+1;j<8;j++){e[i][j]=e[j][i]=idx++;edges.emplace_back(i,j);}
 array<int,28> site{};
 array<int,64> id;id.fill(-1);
 for(int x=1;x<64;x++)if(F[x]){
  int t=0;for(int i=0;i<8;i++)if(C(x,P[i])!=F[x])t|=1<<i;
  assert(popcount(unsigned(t))==2);
  int i=countr_zero(unsigned(t)),j=countr_zero(unsigned(t&(t-1)));
  int z=e[i][j];assert(!site[z]);site[z]=x;id[x]=z;
 }
 ifstream src(av[2]);assert(src);
 unordered_set<U> todo;
 for(string line;getline(src,line);){
  istringstream q(line);string tag;int kk,r;q>>tag>>kk>>r;assert(tag=="graph"&&kk==k&&(r==4||r==6));
  U t=0;
  for(string s;q>>s;){auto p=s.find(':');int x=stoi(s.substr(0,p)),m=stoi(s.substr(p+1));
   assert(x>0&&x<64&&id[x]>=0&&m>=1&&m<=2&&!(t>>(2*id[x])&3));
   t|=U(m)<<(2*id[x]);
  }
  assert(todo.insert(t).second);
 }
 auto permute=[&](U w,const array<int,8>& pi){
  U t=0;
  for(int z=0;z<28;z++){
   auto [i,j]=edges[z];t|=((w>>(2*z))&3)<<(2*e[pi[i]][pi[j]]);
  }
  return t;
 };
 vector<U> reps;
 auto tot=todo.size();
 for(;!todo.empty();){
  const U w=*todo.begin();
  array<int,8> p{};iota(p.begin(),p.end(),0);
  set<U> orb;
  do{orb.insert(permute(w,p));}while(next_permutation(p.begin()+(k==18?2:0),p.end()));
  if(k==18){
   swap(p[0],p[1]);
   do{orb.insert(permute(w,p));}while(next_permutation(p.begin()+2,p.end()));
  }
  for(U x:orb)assert(todo.erase(x)==1);
  reps.push_back(*orb.begin());
 }
 sort(reps.begin(),reps.end());
 long long lifts=0,scalar=0,phase=0,pins=0,cap=0;
 const int Wt=count_if(F.begin(),F.end(),[](int a){return a!=0;});
 assert((109-Wt)%3==0);
 for(U w:reps){
  R base{};vector<int> single;
  for(int z=0;z<28;z++){
   const int x=site[z],c=(w>>(2*z))&3;
   if(c==2)base[x]=base[x+64]=F[x];
   if(c==1)single.push_back(x);
  }
  for(unsigned mask=0;mask<(1u<<single.size());mask++){
   ++lifts;
   R f=base;
   for(unsigned j=0;j<single.size();j++){
    int x=single[j];f[x+64*((mask>>j)&1)]=F[x];
   }
   R T=f;H(T);
   R W{},Q{};
   bool ok=true;
   for(int y=0;y<128;y++){
    int z=sig(A[y]-3*T[y]);if(!z){ok=false;break;}
    W[y]=z;Q[y]=z<0;
   }
   if(!ok)continue;++scalar;
   if(rankq(Q)!=6)continue;++phase;
   H(W);
   int up=0,h=!W[0],z=0;
   for(int x=0;x<128;x++){
    if(!W[x])up+=!F[x]-bool(f[x]);
    if(f[x]&&W[x]&&W[x]!=16*f[x]){ok=false;break;}
   }
   if(!ok)continue;++pins;
   if(up<2*k-2*((109-Wt)/3))continue;
   ++cap;
   for(int t=1;t<128;t++){
    bool ok=true;
    for(int x=0;x<128;x++)if(bool(W[x])!=(C(x,t)==1-2*h)){ok=false;break;}
    if(ok){z=t;break;}
   }
   assert(z);
   printf("pin %d %d %d",k,z,h);
   for(int x=0;x<128;x++)if(f[x])printf(" %d:%d",x,f[x]);
   puts("");
  }
 }
 fprintf(stderr,"terminal %d projected %zu orbits %zu lifts %lld palette %lld rank-six %lld pins %lld capacity %lld\n",
     k,tot,reps.size(),lifts,scalar,phase,pins,cap);
}
