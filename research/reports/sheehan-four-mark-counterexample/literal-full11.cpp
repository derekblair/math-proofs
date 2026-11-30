#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
bool isred(int a,int b,int n){return (a+1)%n==b||(b+1)%n==a;}
void table(const vector<int>& B, vector<unsigned>& seen) {
 int n=B.size();vector<int>A(n);
 for(int c=0;c<n;c++){
  A[c]=(1<<((c+1)%n))|(1<<((c+n-1)%n));
 }
 for(int c=0;c<n;c++){
  int x=B[c],y=B[(c+1)%n];assert(!(A[x]>>y&1));
  A[x]|=1<<y;A[y]|=1<<x;
 }
 auto go=[&](auto&&dfs,int u,int v,int unused,int marks)->void{
  if(!unused){
   if(v<u&&(A[u]&1))++seen[marks|((u==n-1)?1<<(n-1):u==1?1:0)];
   return;
  }
  for(int q=A[u]&unused;q;q&=q-1){
   int x=__builtin_ctz(q);
   int m=isred(u,x,n)?1<<((u+1)%n==x?u:x):0;
   dfs(dfs,x,v?v:x,unused^(1<<x),marks|m);
  }
 };
 go(go,0,0,((1<<n)-1)^1,0);
}
int main(){
 const int n=11;
 vector<int>B(n);iota(B.begin(),B.end(),0);
 vector<int>T;
 for(int s=1;s<1<<n;s++)if(__builtin_popcount(s)==4
    && !(s&((s<<1)|(s>>(n-1)))))T.push_back(s);
 unsigned rows=0;uint64_t checks=0,single=0;
 do{
  if(B[1]>B.back())continue;
  bool ok=true;
  for(int i=0;i<n;i++)if(isred(B[i],B[(i+1)%n],n)){ok=false;break;}
  if(!ok)continue;
  vector<unsigned>S(1<<n);
  table(B,S);
  assert(S.back()==1);
  for(int q=0;q<n;q++)for(int base=0;base<1<<n;base+=2<<q)
   for(int j=base;j<base+(1<<q);j++)S[j]+=S[j+(1<<q)];
  for(int s:T)if(++checks,S[s]==1){
   ++single;
   cout<<"11";
   for(int i=0;i<n;i++)if(s>>i&1)cout<<" "<<i;
   for(int i:B)cout<<" "<<i;
   cout<<"\n";
  }
  ++rows;
 }while(next_permutation(B.begin()+1,B.end()));
 cerr<<"blue "<<rows<<" matchings "<<T.size()<<" checks "<<checks<<" singletons "<<single<<endl;
}
