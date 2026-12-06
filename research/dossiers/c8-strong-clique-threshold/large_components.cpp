#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using G=array<unsigned,15>;
using LL=__uint128_t;
int lo(unsigned x){return __builtin_ctz(x);}
int bc(unsigned x){return __builtin_popcount(x);}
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
 array<int,15>P{};
 LL best=~LL(0);
 function<void(int,int)> go=[&](int c,int k){
  if(c==n){
   LL mask=0;int i=0;
   for(int u=0;u<n;u++)for(int v=u+1;v<n;v++,i++)
    if(A[P[u]]>>P[v]&1)mask|=LL(1)<<i;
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
bool bridges(const G&A,int n){
 G S=A;
 for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)if(!(A[x]>>y&1)){
  G R=A;R[x]|=1u<<y;R[y]|=1u<<x;
  if(!c8(R,n)){S[x]|=1u<<y;S[y]|=1u<<x;}
 }
 vector<unsigned> E;
 for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)if(A[x]>>y&1)E.push_back((1u<<x)|(1u<<y));
 for(unsigned e:E)for(unsigned f:E)if(!(e&f)){
  int a=lo(e),b=lo(e&(e-1));
  if(!((S[a]|S[b])&f))return false;
 }
 return true;
}
int main(int argc,char**argv){
 const bool narrow=argc>1;
 if(narrow)assert(string(argv[1])=="eleven");
 const int wide[14]={0,0,0,0,0,0,0,10,13,17,21,26,31,37};
 const int tight[14]={0,0,0,0,0,0,0,13,16,20,24,29,0,0};
 const int* hit=narrow?tight:wide;
 const vector<size_t> expected=narrow?vector<size_t>{236,431,66,5,0}:vector<size_t>{663,2536,1962,355,21,1,0};
 int ix[7][7]{},k=0;vector<pair<int,int>> E;
 for(int x=0;x<7;x++)for(int y=x+1;y<7;y++){ix[x][y]=ix[y][x]=k++;E.push_back({x,y});}
 vector<unsigned char>seen(1u<<21);
 array<int,7>P{};iota(P.begin(),P.end(),0);
 vector<array<int,21>> perm;
 do{array<int,21>Q{};for(int j=0;j<21;j++)Q[j]=ix[P[E[j].first]][P[E[j].second]];perm.push_back(Q);}while(next_permutation(P.begin(),P.end()));
 vector<G>L7,L8,L9;
 uint64_t tally7=0,raw8=0,raw9=0;
 for(unsigned M=0;M<(1u<<21);M++)if(bc(M)>=hit[7]){
  G A{};for(unsigned X=M;X;X&=X-1){auto[a,b]=E[lo(X)];A[a]|=1u<<b;A[b]|=1u<<a;}
  if(k6(A,7))continue;
  tally7++;
  if(seen[M])continue;
  L7.push_back(A);
  for(const auto& Q:perm){unsigned Y=0;for(unsigned X=M;X;X&=X-1)Y|=1u<<Q[lo(X)];seen[Y]=1;}
 }
 set<LL>K8,K9;
 for(const G& A:L7)for(unsigned M=0;M<128;M++)if(bc(M)<=3 && ec(A,7)+bc(M)>=hit[8]){
  G B=add(A,7,M);if(k6(B,8)||c8(B,8)||(!narrow&&!bridges(B,8)))continue;raw8++;
  if(K8.insert(key(B,8)).second)L8.push_back(B);
 }
 for(const G& A:L8)for(unsigned M=0;M<256;M++)if(bc(M)<=4 && ec(A,8)+bc(M)>=hit[9]){
  G B=add(A,8,M);if(k6(B,9)||c8(B,9)||!bridges(B,9))continue;raw9++;
  if(K9.insert(key(B,9)).second)L9.push_back(B);
 }


 assert(L7.size()==expected[0] && L8.size()==expected[1] && L9.size()==expected[2]);
 cout<<"order threshold raw representatives\n";
 cout<<7<<' '<<hit[7]<<' '<<tally7<<' '<<L7.size()<<'\n';
 cout<<8<<' '<<hit[8]<<' '<<raw8<<' '<<L8.size()<<'\n';
 cout<<9<<' '<<hit[9]<<' '<<raw9<<' '<<L9.size()<<'\n';
 vector<G>L=L9,Q;
 for(int n=10;n<7+int(expected.size());n++){
  set<LL>D;int raw=0;Q.clear();
  int cap=(n-1)/2;
  for(const G&A:L)for(unsigned M=0;M<(1u<<(n-1));M++)if(bc(M)<=cap && ec(A,n-1)+bc(M)>=hit[n]){
   G B=add(A,n-1,M);
   if(k6(B,n)||c8(B,n)||!bridges(B,n))continue;
   raw++;
   if(D.insert(key(B,n)).second)Q.push_back(B);
  }
  assert(Q.size()==expected[n-7]);
  cout<<n<<' '<<hit[n]<<' '<<raw<<' '<<Q.size()<<'\n';
  L=Q;
 }
}
