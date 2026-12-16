#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <utility>
#include <vector>
using namespace std;
using G=array<unsigned,20>;
using U=array<uint64_t,3>;
int cap=9;
int pc(unsigned x){return __builtin_popcount(x);}
int lo(unsigned x){return __builtin_ctz(x);}
void edge(G&A,int x,int y){A[x]|=1u<<y;A[y]|=1u<<x;}
bool ok(const G&A,int n,int x,int y){
 if(pc(A[x])>=cap||pc(A[y])>=cap)return false;
 auto walk=[&](auto&&self,int v,unsigned R,int d)->bool{
  if(d==1)return A[v]>>y&1;
  for(unsigned q=A[v]&R;q;q&=q-1)if(self(self,lo(q),R^(q&-q),d-1))return true;
  return false;
 };
 return !walk(walk,x,((1u<<n)-1)^((1u<<x)|(1u<<y)),9);
}
U key(const G&A,int m){
 const int n=2*m;
 vector<int> colors(n);
 for(int i=0;i<n;i++)colors[i]=pc(A[i])*21+pc(A[i^1]);
 for(int k=0;k<n;k++){
  vector<vector<int>> S(n);
  for(int i=0;i<n;i++){
   for(unsigned q=A[i]^(1u<<(i^1));q;q&=q-1)S[i].push_back(colors[lo(q)]);
   sort(S[i].begin(),S[i].end());
   S[i].insert(S[i].begin(),{colors[i],colors[i^1]});
  }
  auto T=S;sort(T.begin(),T.end());T.erase(unique(T.begin(),T.end()),T.end());
  vector<int>D(n);
  for(int i=0;i<n;i++)D[i]=lower_bound(T.begin(),T.end(),S[i])-T.begin();
  if(D==colors)break;
  colors.swap(D);
 }
 map<pair<int,int>,vector<int>> M;
 for(int i=0;i<m;i++)M[minmax(colors[2*i],colors[2*i+1])].push_back(i);
 vector<vector<int>> Q;for(auto&[c,v]:M)Q.push_back(v);
 int P[20]{};
 U best{~uint64_t(0),~uint64_t(0),~uint64_t(0)};
 auto solve=[&](auto&&self,int z,int used)->void{
  if(z==int(Q.size())){
   U out{};int b=0;
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++,b++)if(A[P[i]]>>P[j]&1)out[b/64]|=uint64_t(1)<<(b%64);
   best=min(best,out);return;
  }
  auto p=Q[z];
  do{
   auto orient=[&](auto&&it,int s)->void{
    if(s==int(p.size())){self(self,z+1,used+s);return;}
    int x=2*p[s],y=x+1;
    if(colors[x]>colors[y])swap(x,y);
    P[2*(used+s)]=x;P[2*(used+s)+1]=y;it(it,s+1);
    if(colors[x]==colors[y]){P[2*(used+s)]=y;P[2*(used+s)+1]=x;it(it,s+1);}
   };
   orient(orient,0);
  }while(next_permutation(p.begin(),p.end()));
 };
 solve(solve,0,0);
 return best;
}
int main(int argc,char** argv){
 int last=argc>1?atoi(argv[1]):7;
 cap=argc>2?atoi(argv[2]):9;
 if(last<2||last>10||cap<1||cap>20)return 2;
 vector<G> L(1);edge(L[0],0,1);
 for(int m=2;m<=last;m++){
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
 if(argc>3)for(const G& A:L){cout<<"G";for(int i=0;i<2*last;i++)cout<<" "<<A[i];cout<<endl;}
}
