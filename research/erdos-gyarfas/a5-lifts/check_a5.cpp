// Independent exact A5 replay: S5 orbits, a BFS tree, explicit lifted graph.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <queue>
#include <vector>
using namespace std;
using P=array<int,5>;
static vector<P> S,G;
static int M[60][60],I[60],C[120][60];
static int n,least,start,k, N=60;
static int adj[480][3],degs[480];
static bool visited[480];
static int labelsA[5];
static vector<array<int,3>> edges;
static uint64_t sums[4],tested=0;
static P compose(P a,P b) {P c;for(int i=0;i<5;++i)c[i]=a[b[i]];return c;}
static P inverse(P a) {P c;for(int i=0;i<5;++i)c[a[i]]=i;return c;}
static int gi(P p) {
  auto x=lower_bound(G.begin(),G.end(),p);
  assert(x!=G.end()&&*x==p);return x-G.begin();
}
static void groups() {
  P a{0,1,2,3,4};
  do {S.push_back(a);
    // Parity by cycles, not inversions.
    bool found[5]{};
    int c=0;
    for(int j=0;j<5;++j)if(!found[j]){++c;for(int m=j;!found[m];m=a[m])found[m]=true;}
    if(c%2)G.push_back(a);
  }while(next_permutation(a.begin(),a.end()));
  assert(S.size()==120&&G.size()==60);
  for(int x=0;x<60;++x){
    I[x]=gi(inverse(G[x]));
    for(int y=0;y<60;++y)M[x][y]=gi(compose(G[x],G[y]));
    for(int y=0;y<120;++y)C[y][x]=gi(compose(S[y],compose(G[x],inverse(S[y]))));
  }
}
static bool dfs(int x,int depth) {
  if(depth==1)return adj[x][0]==start||adj[x][1]==start||adj[x][2]==start;
  for(int y:adj[x])if(y%n>=least&&!visited[y]){
    visited[y]=true;bool ok=dfs(y,depth-1);visited[y]=false;
    if(ok)return true;
  }
  return false;
}
static bool cycle(int l) {
  for(least=0;least<n;++least){
    start=least;visited[start]=true;
    bool ok=dfs(start,l);
    visited[start]=false;
    if(ok)return true;
  }
  return false;
}
static void test(uint64_t w) {
  ++tested;
  fill(degs,degs+N*n,0);
  for(auto [u,v,c]:edges) {
    int e=c>=0?labelsA[c]:0;
    for(int a=0;a<N;++a){
      int x=a*n+u,y=M[a][e]*n+v;
      adj[x][degs[x]++]=y;adj[y][degs[y]++]=x;
    }
  }
  int s=0;while(s<3&&!cycle(4<<s))++s;
  sums[s]+=w;
}
static void emit(int i,const vector<int>& stab,uint64_t w) {
  if(i>=k||i>=5){assert(i==k);test(w);return;}
  bool assigned[60]{};
  for(int x=0;x<60;++x)if(!assigned[x]){
    vector<int> st;
    int cnt=0;
    for(int h:stab){
      int y=C[h][x];
      if(y==x)st.push_back(h);
      if(!assigned[y]){assigned[y]=true;++cnt;}
    }
    assert(cnt*st.size()==stab.size());
    labelsA[i]=x;
    emit(i+1,st,w*cnt);
  }
}
int main(int ac,char**av){
  if(ac!=2)return 2;
  n=atoi(av[1]);if(n!=6&&n!=8)return 2;
  groups();
  bool b[8][8]{},used[8]{},t[8][8]{};
  for(int u=0;u<n;++u)for(int v=u+1;v<n;++v)
    b[v][u]=b[u][v]=n==6?u/3!=v/3:__builtin_popcount(u^v)==1;
  queue<int> fifo;fifo.push(0);used[0]=true;
  while(!fifo.empty()){
    int u=fifo.front();fifo.pop();
    for(int v=n-1;v>=0;--v)if(b[u][v]&&!used[v]){
      used[v]=t[u][v]=t[v][u]=true;fifo.push(v);
    }
  }
  for(int u=0;u<n;++u)for(int v=u+1;v<n;++v)
    if(b[u][v])edges.push_back({v,u,t[u][v]?-1:k++});
  assert(k==(n==6?4:5));
  vector<int> stab(120);iota(stab.begin(),stab.end(),0);
  emit(0,stab,1);
  cout<<n<<" checked "<<tested<<" raw";
  for(auto w:sums)cout<<' '<<w;
  cout<<'\n';
}
