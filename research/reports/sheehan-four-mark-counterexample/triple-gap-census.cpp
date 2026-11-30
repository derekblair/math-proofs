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
 int start=atoi(argv[1]),stop=atoi(argv[2]);
 for(int n=start;n<=stop;n++){
  vector<vector<int>>T;
  for(int a=2;a<=n-4;a++)for(int b=a;b<=n-a-2;b++){
   int c=n-a-b;
   if(c<b)continue;
   T.push_back({0,a,a+b});
  }
  vector<int>B(n);iota(B.begin(),B.end(),0);
  uint64_t cyclic=0,checks=0,work=0;
  do{
   if(B[1]>B.back()||!valid(B))continue;
   cyclic++;
   for(const auto &M:T){
    auto r=count(B,M);++checks;work+=r.nodes;
    if(r.c==1){
     cout<<"SINGLETON "<<n<<" marks";
     for(int x:M)cout<<" "<<x;
     cout<<" blue";for(int x:B)cout<<" "<<x;
     cout<<" tested "<<checks<<endl;
     return 0;
    }
   }
  }while(next_permutation(B.begin()+1,B.end()));
  cout<<"exhaustive normalized "<<n<<" blue "<<cyclic<<" mark-gap representatives "
      <<T.size()<<" checked "<<checks<<" states "<<work<<endl;
 }
}
