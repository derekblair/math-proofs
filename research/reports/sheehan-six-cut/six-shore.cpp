#include <algorithm>
#include <array>
#include <cassert>
#include <bit>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
using W=uint32_t;
W bit(int x){return 1u<<x;}
int pop(W &a){int j=countr_zero(a);a&=a-1;return j;}
int ix[6][6];
array<array<int,4>,15> rest;
void init() {
 int p=0;
 for(int a=0;a<6;a++)for(int b=a+1;b<6;b++){
  ix[a][b]=ix[b][a]=p;int j=0;
  for(int i=0;i<6;i++)if(i!=a&&i!=b)rest[p][j++]=i;
  ++p;
 }
}
int tally(const vector<W>& A,const array<int,6>& port,array<int,45>& val){
 const int n=A.size();
 vector<W> B=A;vector<int> end(6);
 for(int a=0;a<5;a++){
  const int s=port[a];
  W targets=0;
  for(int b=a+1;b<6;b++)if(port[b]!=s)targets|=bit(port[b]);
  if(!targets)continue;
  auto test=[&](int u){
   array<int,18> component{};
   W rem=bit(n)-1; int c=0;
   while(rem){
    if(c==2)return;
    W layer=rem&(-rem);
    while(layer){
     rem&=~layer;W next=0;
     for(W t=layer;t;){int j=pop(t);component[j]=c;next|=B[j];}
     layer=next&rem;
    }
    ++c;
   }
   if(c!=2)return;
   for(int b=a+1;b<6;b++)if(port[b]==u){
    int idx=ix[a][b];
    const auto &r=rest[idx];
    int col=component[port[r[0]]],number=0,j0=-1;
    for(int j=1;j<4;j++)if(component[port[r[j]]]==col)++number,j0=j;
    if(number==1)++val[3*idx+j0-1]; 
   }
  };
  auto dfs=[&](auto&&self,int u,W S)->void{
   if(!S){if(targets&bit(u))test(u);return;}
   if(!(S&targets))return;
   for(W t=A[u]&S;t;){
    int w=pop(t);
    B[u]^=bit(w);B[w]^=bit(u);
    self(self,w,S^bit(w));
    B[u]^=bit(w);B[w]^=bit(u);
   }
  };
  dfs(dfs,s,(bit(n)-1)^bit(s));
 }
 assert(val[0]>0);
 return accumulate(val.begin(),val.end(),0);
}
struct Rec {int n,m,w; array<int,45> value; vector<int> P;};
int main(int argc,char **argv){
 init();
 int n=atoi(argv[1]),mode=atoi(argv[2]),cap=atoi(argv[3]);
 assert(n>=5&&n<=10);
 vector<int>P(n);iota(P.begin(),P.end(),0);
 vector<W> red(n);
 for(int i=0;i<n-1;i++){red[i]|=bit(i+1);red[i+1]|=bit(i);}
 map<array<int,46>,Rec> profile;
 int count=0;
 mt19937 rng(439410+n);
 do{
  if(mode)shuffle(P.begin(),P.end(),rng);
  for(int k=1;k<n;k++){
   // The two blue paths are labeled, but reversing each preserves the local graph.
   // Orientation alternatives are restored when gluing.
   if(P[0]>P[k-1]||P[k]>P[n-1]||P[0]>P[k])continue;
   vector<W>A=red;
   bool ok=true;
   for(int i=1;i<n;i++)if(i!=k){
    int a=P[i-1],b=P[i];if(A[a]&bit(b)){ok=false;break;}
    A[a]|=bit(b);A[b]|=bit(a);
   }
   if(!ok)continue;
   array<int,6> p={0,n-1,P[0],P[k-1],P[k],P[n-1]};
   array<int,46>K{};array<int,45>T{};
   int m=0;
   for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)if(p[a]==p[b])m|=bit(ix[a][b]);
   int w=tally(A,p,T);
   K[0]=m;copy(T.begin(),T.end(),K.begin()+1);
   profile.try_emplace(K,Rec{n,k,w,T,P});++count;
  }
  if(mode&&count>=cap)break;
 }while(mode||next_permutation(P.begin(),P.end()));
 vector<Rec> out;
 for(auto &[k,u]:profile)out.push_back(u);
 sort(out.begin(),out.end(),[](const Rec&u,const Rec&v){return u.w<v.w;});
 cerr<<"processed "<<count<<" distinct profiles "<<out.size()<<endl;
 int keep=min(cap,(int)out.size());
 for(int i=0;i<keep;i++){
  const auto &r=out[i];
  cout<<r.n<<" "<<r.m<<" "<<r.w;
  for(int x:r.P)cout<<" "<<x;
  for(int x:r.value)cout<<" "<<x;
  cout<<endl;
 }
}
