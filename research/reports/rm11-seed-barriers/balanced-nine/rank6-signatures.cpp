#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
#include <algorithm>
using U=uint64_t;using H=std::array<unsigned,33>;
static constexpr U K[6]={0x5555555555555555ull,0x3333333333333333ull,0x0f0f0f0f0f0f0f0full,0x00ff00ff00ff00ffull,0x0000ffff0000ffffull,0x00000000ffffffffull};
U move(U s,int r){
 for(int i=0;i<6;i++)if(r>>i&1){int k=1<<i;s=((s&K[i])<<k)|((s&~K[i])>>k);}
 return s;
}
std::array<int,64> der(U x){
 std::array<int,64> A{};
 for(int r=1;r<64;r++)A[r]=std::popcount(x&move(x,r));
 return A;
}
U bit(int x){return U(1)<<x;}
int main(){
 std::ifstream in("rank6-low-catalog.out");std::string line;std::map<int,std::set<H>> out;
 while(std::getline(in,line)){
  if(line.rfind("11 29 ",0)!=0&&line.rfind("11 32 ",0)!=0)continue;
  std::istringstream i(line);int m,n;U a,b,s;
  if(!(i>>m>>n>>std::hex>>a>>b>>s))return 2;
  auto A=der(s);H h{};for(int j=1;j<64;j++)h[A[j]]++;
  out[n].insert(h);
 }
 for(auto &[n,h]:out)for(const auto&v:h){printf("%d",n);for(auto a:v)printf(" %u",a);puts("");}
}
