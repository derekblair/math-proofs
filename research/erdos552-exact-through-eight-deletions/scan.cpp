#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
using U = uint32_t;
int n, best; uint64_t graphs, masks;
std::array<U,10> adj{};
std::vector<std::pair<int,int>> edge;
std::array<uint64_t, 10> winner{};
void scan(int k, int m) {
  if(k==(int)edge.size()){
    graphs++;
    U good=(1u<<n)-1;
    for(int i=0;i<n;i++)for(U w=adj[i];w;w&=w-1) {
      int j=std::countr_zero(w);
      if(adj[i]&adj[j]){good^=1u<<i;break;}
    }
    for(U A=good;;A=(A-1)&good) {
      int c=0, nucleus=-1; bool ok=true;
      for(int i=0;i<n;i++){
        const U to=adj[i]&A;
        if((A>>i)&1){if(to){ok=false;break;}}
        else if(std::popcount(to)>=2){
          if(nucleus>=0||to!=A||(adj[i]&~A)){ok=false;break;}
          nucleus=i;
        }
        c+=bool((A>>i)&1);
      }
      if(ok){
        masks++;
        const int v=m-(n-c);
        if(v>best){best=v;winner.fill(0);}
        if(v==best)winner[c]++;
      }
      if(!A)break;
    }
    return;
  }
  auto [i,j]=edge[k];
  scan(k+1,m);
  // Adding ij creates a C4 iff an existing 3-path from i to j exists.
  for(U w=adj[i];w;w&=w-1) if(adj[std::countr_zero(w)]&adj[j])return;
  adj[i]^=1u<<j;adj[j]^=1u<<i;
  scan(k+1,m+1);
  adj[i]^=1u<<j;adj[j]^=1u<<i;
}
int main() {
  for(n=2;n<=8;n++){
    edge.clear();winner.fill(0);best=-100;graphs=masks=0;
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)edge.push_back({i,j});
    scan(0,0);
    std::cout<<"r "<<n<<" graphs "<<graphs<<" masks "<<masks<<" max "<<best<<" winners-by-absolute";
    for(int i=0;i<=n;i++)if(winner[i])std::cout<<" "<<i<<":"<<winner[i];
    std::cout<<std::endl;
  }
}
