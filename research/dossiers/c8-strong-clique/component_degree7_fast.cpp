#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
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
 if(n<8)return false;
 int root=n-1;
 auto go=[&](auto&&self,int x,unsigned R,int l)->bool{
  if(l==1)return A[x]>>root&1;
  for(unsigned q=R&A[x];q;q&=q-1)if(self(self,lo(q),R^(q&-q),l-1))return true;
  return false;
 };
 return go(go,root,(1u<<root)-1,8);
}
bool newK6(const G&A,int n){
 unsigned M=A[n-1];
 if(bc(M)!=5)return false;
 for(unsigned q=M;q;q&=q-1)if(bc(A[lo(q)]&M)!=4)return false;
 return true;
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
 array<int,32768> memo;memo.fill(-1);memo[0]=1;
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
 const unsigned all=(1u<<n)-1;
 for(int x=0;x<n;x++)if(bc(A[x])<7){
  unsigned banned=0, targets=all & ~(A[x]|(1u<<x));
  auto go=[&](auto&&self,int y,unsigned rem,int d)->void{
   if(d==7){banned|=1u<<y;return;}
   for(unsigned q=A[y]&rem;q;q&=q-1)self(self,lo(q),rem^(q&-q),d+1);
  };
  go(go,x,all^(1u<<x),0);
  S[x]|=targets&~banned;
  for(unsigned q=S[x]&~A[x];q;q&=q-1)if(bc(A[lo(q)])>=7)S[x]^=q&-q;
 }
 vector<unsigned> E;
 for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)if(A[x]>>y&1)E.push_back((1u<<x)|(1u<<y));
 for(unsigned e:E)for(unsigned f:E)if(!(e&f)){
  int a=lo(e),b=lo(e&(e-1));
  if(!((S[a]|S[b])&f))return false;
 }
 for(unsigned e:E){
  const int a=lo(e),b=lo(e&(e-1));
  const auto addable=[&](const G&B,int x,int y){
   if(bc(B[x])>=7||bc(B[y])>=7)return false;
   auto dfs=[&](auto&&self,int v,unsigned R,int left)->bool{
    if(left==1)return bool(B[v]&(1u<<y));
    for(unsigned q=B[v]&R;q;q&=q-1)if(self(self,lo(q),R^(q&-q),left-1))return true;
    return false;
   };
   return !dfs(dfs,x,all&~((1u<<x)|(1u<<y)),7);
  };
  auto pass=[&](auto&&self,const G&B)->bool{
   unsigned seen=e|B[a]|B[b];
   unsigned pending=0, num=5;
   for(unsigned f:E)if(!(seen&f)){
    unsigned k=bc(f&S[a])*int(bc(B[a])<8)+bc(f&S[b])*int(bc(B[b])<8);
    if(!k)return false;
    if(k<num)num=k,pending=f;
   }
   if(!pending)return true;
   for(int r:{a,b})for(unsigned q=pending&S[r];q;q&=q-1){
    int z=lo(q);if(!addable(B,r,z))continue;
    G C=B;C[r]|=1u<<z;C[z]|=1u<<r;
    if(self(self,C))return true;
   }
   return false;
  };
  if(!pass(pass,A))return false;
 }
 return true;
}
int main(int argc,char**argv){
 assert(argc>1);
 const int d=atoi(argv[1]), end=2*d+1;
 assert(3<=d && d<=7);
 auto limit=[&](int n){return n>=14 ? 5 : min(4,(n-1)/2);};
 int hit[16]{};
 hit[end]=argc>2?atoi(argv[2]):7*d-20;
 for(int i=end;i>=8;i--)hit[i-1]=hit[i]-limit(i);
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
 if(d==3){
  int nfc=0;
  for(const G&A:L7)if(bridges(A,7)&&fc(A,7)){
   nfc++;cout<<"FC "<<ec(A,7);for(int i=0;i<7;i++)cout<<' '<<A[i];cout<<'\n';
  }
  cout<<"exact FC "<<nfc<<endl;return 0;
 }
 set<LL>K8,K9;
 for(const G& A:L7)for(unsigned M=0;M<128;M++)if(bc(M)<=3 && ec(A,7)+bc(M)>=hit[8]){
  G B=add(A,7,M);if(any_of(B.begin(),B.begin()+8,[&](unsigned x){return bc(x)<bc(M);})||c8(B,8)||(!bridges(B,8)))continue;raw8++;
  if(K8.insert(key(B,8)).second)L8.push_back(B);
 }
 for(const G& A:L8)for(unsigned M=0;M<256;M++)if(bc(M)<=4 && ec(A,8)+bc(M)>=hit[9]){
  G B=add(A,8,M);if(any_of(B.begin(),B.begin()+9,[&](unsigned x){return bc(x)<bc(M);})||c8(B,9)||!bridges(B,9))continue;raw9++;
  if(K9.insert(key(B,9)).second)L9.push_back(B);
 }



 cout<<"order threshold raw representatives\n";
 cout<<7<<' '<<hit[7]<<' '<<tally7<<' '<<L7.size()<<endl;
 cout<<8<<' '<<hit[8]<<' '<<raw8<<' '<<L8.size()<<endl;
 cout<<9<<' '<<hit[9]<<' '<<raw9<<' '<<L9.size()<<endl;
 if(d==4){
  array<int,25> counts{};
  for(const G&A:L9)if(fc(A,9)){
   int c=ec(A,9);counts[c]++;
   cout<<"FC "<<c;for(int i=0;i<9;i++)cout<<' '<<A[i];cout<<'\n';
  }
  return 0;
 }
 vector<G>L=L9,Q;
 for(int n=10;n<=end;n++){
  set<LL>D;int raw=0;Q.clear();
  int cap=limit(n);
  vector<unsigned> masks[6];
  for(unsigned M=0;M<(1u<<(n-1));M++)if(bc(M)<=cap)masks[bc(M)].push_back(M);
  for(const G&A:L){
   const int edges=ec(A,n-1);
   unsigned sat=0,need[6]{};
   int limiting=0;
   for(int x=0;x<n-1;x++){
    int deg=bc(A[x]);
    if(deg==7)sat|=1u<<x;
    limiting|=int(deg>7);
    for(int a=1;a<=cap;a++)if(deg<a)need[a]|=1u<<x;
   }
   if(limiting)continue;
   for(int a=max(0,hit[n]-edges);a<=cap;a++){
    if(bc(need[a])>a)continue;
    for(unsigned M:masks[a]){
     if(M&sat || (M&need[a])!=need[a])continue;
     G B=add(A,n-1,M);
     if((a==5&&newK6(B,n))||c8(B,n)||!bridges(B,n))continue;
     raw++;
     if(D.insert(key(B,n)).second)Q.push_back(B);
    }
   }
  }

  cout<<n<<' '<<hit[n]<<' '<<raw<<' '<<Q.size()<<endl;
  if(n==end){
   int k=0;
   for(const G&A:Q)if(fc(A,n)){k++;cout<<"FC " << ec(A,n);for(int j=0;j<n;j++)cout<<' '<<A[j];cout<<'\n';}
   cout<<"exact FC "<<k<<endl;
  }
  L=Q;
 }
}
