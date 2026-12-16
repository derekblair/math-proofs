#include <algorithm>
#include <cstdint>
#include <array>
#include <cassert>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
int ix[6][6];
array<array<int,4>,15> rest;
void init(){
 int p=0;
 for(int a=0;a<6;a++)for(int b=a+1;b<6;b++){
  ix[a][b]=ix[b][a]=p;int j=0;
  for(int i=0;i<6;i++)if(i!=a&&i!=b)rest[p][j++]=i;
  ++p;
 }
}
int matchidx(const array<int,4>& r,int a,int b,int c,int d){
 int mate[6];mate[a]=b;mate[b]=a;mate[c]=d;mate[d]=c;
 for(int j=1;j<4;j++)if(mate[r[0]]==r[j])return j-1;
 abort();
}
struct Rec{int n,s,w,joins;vector<int>P;array<int,45>T;};
vector<Rec> read(const char *f,const int cap){
 ifstream h(f);assert(h);
 vector<Rec> V;
 for(int n,s,w;h>>n>>s>>w;){
  Rec r{n,s,w,0,vector<int>(n),{}};
  for(int &x:r.P)h>>x;
  for(int &x:r.T)h>>x;
  array<int,6> p{0,n-1,r.P[0],r.P[s-1],r.P[s],r.P.back()};
  for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)if(p[a]==p[b])r.joins|=1<<ix[a][b];
  V.push_back(r);if((int)V.size()==cap)break;
 }
 return V;
}
int main(int argc,char**argv){
 init();
 auto L=read(argv[1],atoi(argv[3])),R=read(argv[2],atoi(argv[3]));
 int64_t best=1000000000;uint64_t trials=0,passed=0;
 vector<array<int,6>> perm;
 for(int a=0;a<2;a++){
  array<int,6> p={a,1-a,2,3,4,5};
  do {
    // Make the original four-crossing witness connected.
    if(matchidx(rest[0],p[2],p[3],p[4],p[5])==0)continue;
    perm.push_back(p);
  }while(next_permutation(p.begin()+2,p.end()));
 }
 for(auto p:perm){
  array<int,45> move{};
  for(int j=0;j<15;j++){
   int a=-1,b=-1;
   for(int i=0;i<6;i++)if(find(rest[j].begin(),rest[j].end(),i)==rest[j].end()){
    if(a==-1)a=i;else b=i;
   }
   int q=ix[p[a]][p[b]];
   for(int t=0;t<3;t++){
    auto r=rest[j];int u=r[0],v=r[t+1],w=-1,z=-1;
    for(int y:r)if(y!=u&&y!=v){if(w==-1)w=y;else z=y;}
    move[3*j+t]=3*q+matchidx(rest[q],p[u],p[v],p[w],p[z]);
   }
  }
  for(auto &r:R){
   int block=0;
   for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)if(r.joins>>ix[p[a]][p[b]]&1)block|=1<<ix[a][b];
   array<int,45>RC;
   for(int j=0;j<15;j++)for(int t=0;t<3;t++)
     RC[3*j+t]=r.T[move[3*j+(t+1)%3]]+r.T[move[3*j+(t+2)%3]];
   for(auto &l:L){
    trials++;
    if(l.joins&block)continue;
    passed++;
    int64_t d=0;
    for(int q=0;q<45&&d<best;q++)d+=int64_t(l.T[q])*RC[q];
    if(d<best){
     assert(d>=4&&d%2==0);
     best=d;
     cout<<"BEST "<<d<<" N "<<l.n+r.n<<"\nA "<<l.n<<" "<<l.s;for(int x:l.P)cout<<" "<<x;
     cout<<"\nB "<<r.n<<" "<<r.s;for(int x:r.P)cout<<" "<<x;
     cout<<"\nperm";for(int x:p)cout<<" "<<x;cout<<endl;
     if(d<16)return 0;
    }
   }
  }
 }
 cout<<"terminal variants "<<perm.size()<<" joined "<<passed<<" proposed "<<trials<<" best "<<best<<endl;
}
