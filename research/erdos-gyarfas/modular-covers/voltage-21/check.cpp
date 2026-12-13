// Independent replay: BFS tree, explicit lifted graph, and single-path cycle test.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <queue>
#include <vector>
using namespace std;
static int mlt[21][21], inv[21];
static int adj[168][3], deg[168];
static bool on[168];
static int n, start, least;
static bool findcycle(int x, int left) {
  if(left==1) return adj[x][0]==start || adj[x][1]==start || adj[x][2]==start;
  for(int y:adj[x]) if((y% n)>=least && !on[y]) {
    on[y]=true;
    bool got=findcycle(y,left-1);
    on[y]=false;
    if(got) return true;
  }
  return false;
}
static bool cycle(int length) {
  for(least=0;least<n;++least) {
    start=least;
    on[start]=true;
    bool got=findcycle(start,length);
    on[start]=false;
    if(got) return true;
  }
  return false;
}
int main(int argc,char**argv) {
  if(argc!=2) return 2;
  n=atoi(argv[1]); assert(n==6 || n==8);
  // Multiplication by composing all 21 affine maps explicitly.
  int perms[21][7];
  for(int b=0;b<3;++b) for(int a=0;a<7;++a)
    for(int x=0;x<7;++x) perms[7*b+a][x]=((1<<b)*x+a)%7;
  for(int x=0;x<21;++x) for(int y=0;y<21;++y) {
    int v[7]; for(int z=0;z<7;++z) v[z]=perms[x][perms[y][z]];
    int count=0;
    for(int c=0;c<21;++c) if(equal(v,v+7,perms[c])) {mlt[x][y]=c; ++count;}
    assert(count==1);
    if(!mlt[x][y]) inv[x]=y;
  }
  bool base[8][8]{}, tree[8][8]{}, live[8]{};
  for(int u=0;u<n;++u) for(int v=u+1;v<n;++v)
    base[u][v]=base[v][u]=n==6?u/3!=v/3:__builtin_popcount(u^v)==1;
  queue<int> todo; live[0]=true; todo.push(0);
  while(!todo.empty()) {
    int u=todo.front(); todo.pop();
    for(int v=n-1;v>=0;--v) if(base[u][v] && !live[v]) {
      live[v]=tree[u][v]=tree[v][u]=true; todo.push(v);
    }
  }
  int k=0; unsigned total=1;
  vector<array<int,3>> es;
  for(int u=0;u<n;++u) for(int v=u+1;v<n;++v) if(base[u][v]) {
    es.push_back({v,u,tree[u][v]?-1:k});
    if(!tree[u][v]) {total*=21;++k;}
  }
  uint64_t tally[4]{};
  for(unsigned i=0;i<total;++i) {
    int code=i;
    fill(deg,deg+21*n,0);
    for(auto [u,v,ch]:es) {
      int lab=0;
      if(ch>=0) {lab=code%21;code/=21;}
      for(int g=0;g<21;++g) {
        const int x=g*n+u, y=mlt[g][lab]*n+v;
        adj[x][deg[x]++]=y; adj[y][deg[y]++]=x;
      }
    }
    assert(!code);
    int j=0;
    for(;j<3 && !cycle(4<<j);++j) {}
    ++tally[j];
  }
  cout<<"n="<<n<<" total="<<total<<" counts";
  for(auto v:tally) cout<<' '<<v;
  cout<<'\n';
  return tally[3]!=0;
}
