#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

int main() {
  constexpr unsigned n = 7, m = 21;
  std::array<std::array<int, n>, n> ix{};
  std::vector<std::array<unsigned, 2>> edges;
  for (unsigned u=0;u<n;u++) for (unsigned v=u+1;v<n;v++) {
    ix[u][v]=ix[v][u]=edges.size();
    edges.push_back({u,v});
  }
  assert(edges.size()==m);
  std::vector<uint32_t> triangles;
  for (unsigned u=0;u<n;u++) for (unsigned v=u+1;v<n;v++)
    for (unsigned w=v+1;w<n;w++)
      triangles.push_back((1u<<ix[u][v])|(1u<<ix[v][w])|(1u<<ix[u][w]));

  unsigned triangle_free=0, maximal=0, colorings=0;
  std::array<unsigned, m+1> by_edges{};
  for (uint32_t g=0;g<(1u<<m);g++) {
    bool good=true;
    for (auto t:triangles) if ((g&t)==t) {good=false; break;}
    if (!good) continue;
    triangle_free++;
    for (unsigned i=0;i<m;i++) if (!(g&(1u<<i))) {
      auto [u,v]=edges[i]; bool blocked=false;
      for (unsigned w=0;w<n;w++) if (w!=u && w!=v &&
          (g&(1u<<ix[u][w])) && (g&(1u<<ix[v][w]))) {blocked=true; break;}
      if (!blocked) {good=false; break;}
    }
    if (!good) continue;

    std::vector<std::array<unsigned, 2>> current;
    for (unsigned i=0;i<m;i++) if(g&(1u<<i)) current.push_back(edges[i]);
    assert(current.size()<=12);
    const uint32_t all=(1u<<current.size())-1;
    std::vector<bool> cover(all+1,false);
    for (unsigned a=0;a<(1u<<n);a++) {
      uint32_t need_one=0, need_zero=0;
      for (unsigned i=0;i<current.size();i++) {
        auto [u,v]=current[i]; auto x=(a>>u)&1, y=(a>>v)&1;
        if (x==0&&y==0) need_one|=1u<<i;
        if (x==1&&y==1) need_zero|=1u<<i;
      }
      uint32_t free=all^(need_one|need_zero);
      for (uint32_t sub=free;;sub=(sub-1)&free) {
        cover[need_one|sub]=true;
        if (sub==0) break;
      }
    }
    for (bool ok:cover) assert(ok);
    maximal++; colorings+=cover.size(); by_edges[current.size()]++;
  }
  std::cout<<"labeled masks "<<(1u<<m)<<" triangle-free "<<triangle_free
           <<" maximal "<<maximal<<" precolorings "<<colorings<<"\n";
  for(unsigned i=0;i<=m;i++) if(by_edges[i]) std::cout<<i<<":"<<by_edges[i]<<" ";
  std::cout<<"\nSEVEN-LINK-EXTENSION-PASS\n";
}
