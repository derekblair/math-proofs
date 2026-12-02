#include <bits/stdc++.h>
using namespace std; using U=uint32_t; using U64=uint64_t;
struct Find{
 int P[40];
 Find(){iota(P,P+40,0);}
 int root(int x){while(x!=P[x]){P[x]=P[P[x]];x=P[x];}return x;}
 bool merge(int x,int y){x=root(x);y=root(y);if(x==y)return false;P[x]=y;return true;}
};
int n;
vector<vector<pair<U,U>>> by;
vector<int> A;
vector<int> cuts;
vector<U64> nodes,prune;
U64 leaves;
bool cover(int q,U used){
 for(auto [s,cut]:by[q]){
  U w=0;
  for(U k=s;k;k&=k-1)w|=1u<<A[__builtin_ctz(k)];
  int cut2=cuts[w];if(cut2<0)continue;
  Find d;
  for(int i=0;i<n-1;i++){if(!(cut>>i&1))d.merge(i,i+1);if(!(cut2>>i&1))d.merge(n+i,n+i+1);}
  bool ok=true;
  for(U k=s;k;k&=k-1){int i=__builtin_ctz(k);if(!d.merge(i,n+A[i])){ok=false;break;}}
  if(ok)return true;
 }
 return false;
}
bool dfs(int i,U rem,int option0=-1){
 ++nodes[i];
 if(i==n){++leaves;return false;}
 for(U xx=rem;xx;xx&=xx-1){
  U bit=xx&-xx;int z=__builtin_ctz(bit);A[i]=z;
  if(i==0&&option0>=0&&A[i]!=option0)continue;
  if(i>0&&abs(A[i]-A[i-1])==1){++prune[0];continue;}
  U nr=rem^bit;
  if(i==n-1&&z<A[0])continue;
  if(i>0&&i<n-1&&!(nr>>A[0]))continue;
  // A completed proper common interval lifts a smaller certified cover.
  int lo=z,hi=z;bool block=false;
  for(int j=i-1;j>=0;j--){
   lo=min(lo,A[j]);hi=max(hi,A[j]);
   if(i-j+1<n&&hi-lo==i-j){block=true;break;}
  }
  if(block){++prune[1];continue;}
  if(cover(i,rem^nr)){++prune[2];continue;}
  if(!dfs(i+1,nr,option0)){if(i!=n-1){}else{
    cout<<"FAIL "<<n;for(int x:A)cout<<" "<<x;cout<<endl;exit(1);
  }}
 }
 return true;
}
int main(int argc,char**argv){
 n=atoi(argv[1]);int z=argc>2?atoi(argv[2]):-1;
 by.resize(n);A.resize(n);cuts.assign(1u<<n,-1);nodes.resize(n+1);prune.resize(3);
 for(U s=1;s<(1u<<n);s++){
  U k=s,t=0;bool good=true;
  while(k){int x=__builtin_ctz(k);k^=1u<<x;if(!(k>>(x+1)&1)){good=false;break;}k^=1u<<(x+1);t|=1u<<x;}
  if(good){cuts[s]=t;by[31-__builtin_clz(s)].emplace_back(s,t);}
 }
 dfs(0,(1u<<n)-1,z);
 cout<<n<<" "<<z<<" no failure, nodes";
 for(auto v:nodes)cout<<" "<<v;
 cout<<" prune";for(auto v:prune)cout<<" "<<v;cout<<endl;
}
