#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <utility>
#include <vector>
using namespace std;
using G=array<unsigned,16>;
using U=__uint128_t;
int pc(unsigned x){return __builtin_popcount(x);}
int lo(unsigned x){return __builtin_ctz(x);}
void edge(G&A,int x,int y){A[x]|=1u<<y;A[y]|=1u<<x;}
bool ok(const G&A,int n,int x,int y){
 if(pc(A[x])>=7||pc(A[y])>=7)return false;
 auto walk=[&](auto&&self,int v,unsigned R,int d)->bool{
  if(d==1)return A[v]>>y&1;
  for(unsigned q=A[v]&R;q;q&=q-1)if(self(self,lo(q),R^(q&-q),d-1))return true;
  return false;
 };
 return !walk(walk,x,((1u<<n)-1)^((1u<<x)|(1u<<y)),7);
}
U key(const G&A,int m){
 int n=2*m;
 vector<int>P(m);iota(P.begin(),P.end(),0);
 U best=~U(0);
 do{
  for(unsigned O=0;O<(1u<<m);O++){
   int idx[16]{};
   for(int i=0;i<m;i++){int flip=(O>>i)&1;idx[2*i]=2*P[i]+flip;idx[2*i+1]=2*P[i]+1-flip;}
   U M=0;int b=0;
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++,b++)if((A[idx[i]]>>idx[j])&1)M|=U(1)<<b;
   best=min(best,M);
  }
 }while(next_permutation(P.begin(),P.end()));
 return best;
}
int main(){
 vector<G> L(1);edge(L[0],0,1);
 for(int m=2;m<=7;m++){
  const int x=2*m-2,y=x+1,n=2*m;
  vector<G> D;set<U> K;long long raw=0;
  for(G A:L){
   edge(A,x,y);
   auto go=[&](auto&&self,G C,int p)->void{
    if(p==m-1){
     raw++;if(K.insert(key(C,m)).second)D.push_back(C);return;
    }
    for(int u:{2*p,2*p+1})for(int v:{x,y})if(ok(C,n,u,v)){
     G W=C;edge(W,u,v);self(self,W,p+1);
    }
   };
   go(go,A,0);
  }
  cout<<"stage "<<m<<" "<<raw<<" "<<D.size()<<endl;
  L.swap(D);
 }
 for(const G& A:L){cout<<"G";for(int i=0;i<14;i++)cout<<" "<<A[i];cout<<endl;}
}
