#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <queue>
#include <vector>
#include <utility>
struct Voltage {
  int mul[21][21]{}, inv[21]{};
  Voltage() {
    const int p[3] = {1,2,4};
    for(int x=0;x<21;++x) for(int y=0;y<21;++y) {
      mul[x][y] = ((x%7+p[x/7]*(y%7))%7)+7*((x/7+y/7)%3);
      if(mul[x][y]==0) inv[x]=y;
    }
    for(int x=0;x<21;++x) assert(mul[inv[x]][x]==0);
  }
} group;
struct Scan {
  int n; std::vector<std::pair<int,int>> edges; int chord[12], label[12]{}, k=0;
  int nb[168][3]{}, deg[168]{}, seen[168]{}, tag=0;
  int out[8][3]{}, eid[8][3]{}, direction[8][3]{}, od[8]{}, vout[8][3]{};
  std::uint64_t tally[8]{}, example=0, configs=1;
  Scan(bool cube):n(cube?8:6) {
    if(cube) {
      for(int u=0;u<n;++u) for(int b:{1,2,4}) if(u<(u^b)) edges.emplace_back(u,u^b);
    } else {
      for(int u=0;u<3;++u) for(int v=3;v<6;++v) edges.emplace_back(u,v);
    }
    int uf[8]; for(int u=0;u<n;++u) uf[u]=u;
    auto root=[&](int u){while(u!=uf[u]) u=uf[u]; return u;};
    for(int i=0;i<(int)edges.size();++i) {
      auto [u,v]=edges[i]; int a=root(u),b=root(v);
      chord[i]=-1;
      if(a!=b) uf[a]=b; else {chord[i]=k++; configs*=21;}
      int f=od[u]++, g=od[v]++;
      out[u][f]=v; eid[u][f]=i; direction[u][f]=0;
      out[v][g]=u; eid[v][g]=i; direction[v][g]=1;
    }
    assert(k==(cube?5:4));
  }
  void set_labels(std::uint64_t id) {
    for(int i=0;i<(int)edges.size();++i) {
      if(chord[i]<0) label[i]=0;
      else {label[i]=id%21; id/=21;}
    }
    assert(id==0);
    for(int u=0;u<n;++u) for(int j=0;j<3;++j) {
      int l=label[eid[u][j]];
      vout[u][j]=direction[u][j]?group.inv[l]:l;
    }
  }
  // A projected branch determines its lifted endpoint. Tag only vertices on the current path.
  bool dfs(int base,int sheet,int start,int left) {
    if(left==1) {
      for(int i=0;i<3;++i)
        if(out[base][i]==start && group.mul[sheet][vout[base][i]]==0) return true;
      return false;
    }
    for(int i=0;i<3;++i) {
      int v=out[base][i], h=group.mul[sheet][vout[base][i]], w=21*v+h;
      if(v<start || seen[w]==tag) continue;
      seen[w]=tag;
      if(dfs(v,h,start,left-1)) return true;
      seen[w]=0;
    }
    return false;
  }
  bool cycle(int len) {
    for(int u=0;u<n;++u) {
      ++tag; seen[21*u]=tag;
      if(dfs(u,0,u,len)) return true;
    }
    return false;
  }
  void run(std::uint64_t lo,std::uint64_t hi) {
    assert(lo<=hi && hi<=configs && hi-lo<50000000);
    for(std::uint64_t id=lo;id<hi;++id) {
      set_labels(id);
      int slot=0, len=4;
      while(len<=n*21 && !cycle(len)) { len*=2; ++slot; }
      if(len>n*21) {std::printf("candidate id=%llu\n",(unsigned long long)id);std::fflush(stdout);}
      ++tally[slot];
    }
    std::printf("n=%d lo=%llu hi=%llu counts",n,(unsigned long long)lo,(unsigned long long)hi);
    for(int i=0;i<8;++i) std::printf(" %llu",(unsigned long long)tally[i]);
    std::puts("");
  }
};
int main(int argc,char**argv) {
  if(argc!=2 && argc!=4) return 2;
  Scan s(std::atoi(argv[1])==8);
  const auto low=argc==4?std::strtoull(argv[2],nullptr,10):0;
  const auto hi=argc==4?std::strtoull(argv[3],nullptr,10):s.configs;
  s.run(low,hi);
}
