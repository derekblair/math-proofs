#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
using W=uint64_t;
W bit(int v){return W(1)<<v;}
bool red(int u,int v,int n){return (u+1)%n==v||(v+1)%n==u;}
mt19937_64 rng(202611301329ULL);
struct Result{int c=0;uint64_t nodes=0; vector<int> alternative;};
Result count(const vector<int>& B,vector<int> M,int limit=2){
 int n=B.size();
 assert(n>=6&&n<64);
 vector<W>A(n);
 auto edge=[&](int x,int y){assert(x!=y&&!(A[x]&bit(y)));A[x]|=bit(y);A[y]|=bit(x);};
 for(int i=0;i<n;i++)edge(i,(i+1)%n);
 for(int i=0;i<n;i++)edge(B[i],B[(i+1)%n]);
 vector<int> mate(n);iota(mate.begin(),mate.end(),0);
 for(int x:M){
  int y=(x+1)%n;
  assert(mate[x]==x&&mate[y]==y);
  mate[x]=y;mate[y]=x;
 }
 int s=M[0],t=mate[s];
 W full=bit(n)-1;
 Result r;
 vector<int>P={s,t};
 auto dfs=[&](auto&&self,int u,W S)->void{
  ++r.nodes;
  if(!S){if(A[u]&bit(s)){++r.c;r.alternative=P;}return;}
  if(!(A[s]&S))return;
  for(W m=A[u]&S; m && r.c<limit;){
   int j=__builtin_ctzll(m);m&=m-1;
   int v=mate[j];
   assert(S&bit(v)); // both members of a block enter or leave together
   if((S&~(bit(j)|bit(v)))&&!(A[v]&S&~bit(j)))continue;
   P.push_back(j);
   if(v!=j)P.push_back(v);
   self(self,v,S&~(bit(j)|bit(v)));
   if(v!=j)P.pop_back();
   P.pop_back();
  }
 };
 dfs(dfs,t,full&~(bit(s)|bit(t)));
 assert(r.c>0); // the displayed red cycle contains the matching
 return r;
}
bool valid(const vector<int>&B){
 int n=B.size();
 for(int i=0;i<n;i++)if(red(B[i],B[(i+1)%n],n))return false;
 return true;
}
int main(int argc,char**argv){
 int k=atoi(argv[1]),start=atoi(argv[2]),stop=atoi(argv[3]);
 assert(k>=3&&start>=2*k);
 for(int n=start;n<=stop;n++){
  vector<vector<int>> marks;
  vector<int> V;
  auto gen=[&](auto&&self,int a)->void{
   if((int)V.size()==k){marks.push_back(V);return;}
   for(int i=a;i<n;i++){
    if(i==n-1&&!V.empty()&&V[0]==0)continue;
    V.push_back(i);self(self,i+2);V.pop_back();
   }
  };
  gen(gen,0);
  vector<int>B(n);iota(B.begin(),B.end(),0);
  uint64_t b=0,all=0,graphs=0,singletons=0;
  do{
   if(B[1]>B.back()||!valid(B))continue;
   ++b;bool found=false;
   for(const auto &M:marks){
    ++all;auto v=count(B,M);
    if(v.c==1){
     ++singletons;found=true;
     cout<<"SINGLETON "<<n<<" marks";
     for(int x:M)cout<<" "<<x;
     cout<<" blue";for(int x:B)cout<<" "<<x;
     cout<<" graph-index "<<b<<" trial-index "<<all<<endl;
    }
   }
   graphs+=found;
  }while(next_permutation(B.begin()+1,B.end()));
  cout<<"exhaustive "<<n<<" blue "<<b<<" mark lists "<<marks.size()<<" checked "<<all<<" singleton graphs "<<graphs<<" singleton trials "<<singletons<<endl;
 }
}
