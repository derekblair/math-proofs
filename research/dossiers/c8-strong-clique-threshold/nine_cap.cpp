#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <numeric>
#include <unordered_set>
#include <vector>
using namespace std;
using G=array<unsigned,9>;
using LL=uint64_t;
int lo(unsigned x){return __builtin_ctz(x);}
int bc(LL x){return __builtin_popcountll(x);}
bool c8(const G&A,int n){
 unsigned all=(1u<<n)-1;
 for(int s=0;s<=n-8;s++){
  unsigned U=all ^ ((1u<<(s+1))-1);
  function<bool(int,unsigned,int)> go=[&](int v,unsigned R,int d){
   if(d==7)return bool(A[v]&(1u<<s));
   for(unsigned X=R&A[v];X;X&=X-1)if(go(lo(X),R^(X&-X),d+1))return true;
   return false;
  };
  if(go(s,U,0))return true;
 }
 return false;
}
bool k6(const G&A,int n){
 for(unsigned Q=0;Q<(1u<<n);Q++)if(bc(Q)==6){
  bool ok=true;
  for(unsigned R=Q;R;R&=R-1)if(bc(A[lo(R)]&Q)!=5){ok=false;break;}
  if(ok)return true;
 }
 return false;
}
bool fc(const G&A,int n){
 unsigned all=(1u<<n)-1,reach=1;
 for(;;){unsigned r=reach;for(unsigned X=r;X;X&=X-1)reach|=A[lo(X)];if(r==reach)break;}
 if(reach!=all)return false;
 array<int,512> memo;memo.fill(-1);memo[0]=1;
 function<bool(unsigned)> pm=[&](unsigned M){
  if(memo[M]>=0)return bool(memo[M]);
  int v=lo(M);unsigned R=M&(M-1);
  for(unsigned X=A[v]&R;X;X&=X-1)if(pm(R^(X&-X))){memo[M]=1;return true;}
  memo[M]=0;return false;
 };
 for(int v=0;v<n;v++)if(!pm(all^(1u<<v)))return false;
 return true;
}
int ec(const G&A,int n){
 int ret=0;for(int x=0;x<n;x++)ret+=bc(A[x]);return ret/2;
}
LL key(const G&A,int n){
 vector<int>C(n);
 for(int i=0;i<n;i++)C[i]=bc(A[i]);
 for(int step=0;step<n;step++){
  vector<vector<int>> S(n);
  for(int u=0;u<n;u++){
   for(unsigned X=A[u];X;X&=X-1)S[u].push_back(C[lo(X)]);
   sort(S[u].begin(),S[u].end());S[u].insert(S[u].begin(),C[u]);
  }
  auto W=S;sort(W.begin(),W.end());W.erase(unique(W.begin(),W.end()),W.end());
  vector<int>D(n);for(int i=0;i<n;i++)D[i]=lower_bound(W.begin(),W.end(),S[i])-W.begin();
  if(D==C)break;
  C=move(D);
 }
 vector<vector<int>> groups(n);
 for(int i=0;i<n;i++)groups[C[i]].push_back(i);
 array<int,9>P{};
 LL best=~0ull;
 function<void(int,int)> go=[&](int c,int k){
  if(c==n){
   LL mask=0;int i=0;
   for(int u=0;u<n;u++)for(int v=u+1;v<n;v++,i++)
    if(A[P[u]]>>P[v]&1)mask|=1ull<<i;
   best=min(best,mask);return;
  }
  auto& W=groups[c];
  do{copy(W.begin(),W.end(),P.begin()+k);go(c+1,k+W.size());}while(next_permutation(W.begin(),W.end()));
 };
 go(0,0);
 return best;
}
G add(G A,int n,unsigned N){
 A[n]=N;
 for(unsigned X=N;X;X&=X-1)A[lo(X)]|=1u<<n;
 return A;
}
bool bridges(const G&A){
 G S=A;
 for(int x=0;x<9;x++)for(int y=x+1;y<9;y++)if(!(A[x]>>y&1)){
  G R=A;R[x]|=1u<<y;R[y]|=1u<<x;
  if(!c8(R,9)){S[x]|=1u<<y;S[y]|=1u<<x;}
 }
 vector<unsigned> E;
 for(int x=0;x<9;x++)for(int y=x+1;y<9;y++)if(A[x]>>y&1)E.push_back((1u<<x)|(1u<<y));
 for(unsigned e:E)for(unsigned f:E)if(!(e&f)){
  int a=lo(e),b=lo(e&(e-1));
  if(!((S[a]|S[b])&f))return false;
 }
 return true;
}
int main(){
 int ix[7][7]{},k=0;vector<pair<int,int>> E;
 for(int x=0;x<7;x++)for(int y=x+1;y<7;y++){ix[x][y]=ix[y][x]=k++;E.push_back({x,y});}
 vector<unsigned char>seen(1u<<21);
 array<int,7>P{};iota(P.begin(),P.end(),0);
 vector<array<int,21>> perm;
 do{array<int,21>Q{};for(int j=0;j<21;j++)Q[j]=ix[P[E[j].first]][P[E[j].second]];perm.push_back(Q);}while(next_permutation(P.begin(),P.end()));
 vector<G>L7,L8,L9;
 uint64_t tally7=0,raw8=0,raw9=0;
 for(unsigned M=0;M<(1u<<21);M++)if(bc(M)>=13){
  G A{};for(unsigned X=M;X;X&=X-1){auto[a,b]=E[lo(X)];A[a]|=1u<<b;A[b]|=1u<<a;}
  if(k6(A,7))continue;
  tally7++;
  if(seen[M])continue;
  L7.push_back(A);
  for(const auto& Q:perm){unsigned Y=0;for(unsigned X=M;X;X&=X-1)Y|=1u<<Q[lo(X)];seen[Y]=1;}
 }
 unordered_set<LL>K8,K9;
 for(const G& A:L7)for(unsigned M=0;M<128;M++)if(bc(M)<=3 && ec(A,7)+bc(M)>=16){
  G B=add(A,7,M);if(k6(B,8)||c8(B,8))continue;raw8++;
  if(K8.insert(key(B,8)).second)L8.push_back(B);
 }
 for(const G& A:L8)for(unsigned M=0;M<256;M++)if(bc(M)<=4 && ec(A,8)+bc(M)>=20){
  G B=add(A,8,M);if(k6(B,9)||c8(B,9)||!fc(B,9))continue;raw9++;
  if(K9.insert(key(B,9)).second)L9.push_back(B);
 }
 array<int,37> classes{};
 int viable=0;
 for(const G& A:L9){classes[ec(A,9)]++;viable+=bridges(A);}
 assert(tally7==401509&&L7.size()==236&&raw8==1543&&L8.size()==431);
 assert(L9.size()==47&&classes[20]==34&&classes[21]==11&&classes[22]==2&&!viable);
 cout<<"orders 7/8/9: "<<tally7<<' '<<L7.size()<<" / "<<raw8<<' '<<L8.size()<<" / "<<raw9<<' '<<L9.size()<<'\n';
 cout<<"vertices 9, counts at edges 20,21,22: "<<classes[20]<<' '<<classes[21]<<' '<<classes[22]<<"; viable bridges "<<viable<<'\n';
}
