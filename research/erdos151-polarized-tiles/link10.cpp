#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <limits>
#include <string>
int main() {
  constexpr std::array<long long,11> low={4729725,428715,84357,26579,11557,6275,3965,2779,2093,1659,1365};
  constexpr std::array<long long,11> high={27720,2310,420,126,56,35,30,35,56,126,420};
  std::string s, sl, sh;
  long long bl=std::numeric_limits<long long>::max(), bh=bl, n=0;
  while (std::cin>>s) {
    assert(s.size()==9&&s[0]-63==10);
    std::array<unsigned,10>A{};int k=0;
    for(int v=1;v<10;++v)for(int u=0;u<v;++u,++k)
      if((s[1+k/6]-63)>>(5-k%6)&1) A[u]|=1U<<v,A[v]|=1U<<u;
    for(int i=0;i<10;++i)for(int j=i+1;j<10;++j)
      if(A[i]>>j&1)assert(!(A[i]&A[j]));
    std::array<bool,1024> ok{}; ok[0]=true;
    long long x=low[0],y=high[0];
    for(unsigned m=1;m<1024;++m) {
      auto r=m&(m-1); int v=std::countr_zero(m);
      if((ok[m]=ok[r]&&!(A[v]&r))) {
        x+=low[std::popcount(m)];y+=high[std::popcount(m)];
      }
    }
    if(x<bl) bl=x,sl=s;
    if(y<bh) bh=y,sh=s;
    ++n;
  }
  std::cout<<n<<" triangle-free links; matched "<<bl<<"/56770560 "<<sl
           <<"; unmatched "<<bh<<"/360360 "<<sh<<"\n";
}
