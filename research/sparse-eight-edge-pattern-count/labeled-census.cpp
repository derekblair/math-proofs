#include <array>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>
using U=unsigned;
int main(){
 for(int n=3;n<=8;n++){
  std::vector<std::pair<int,int>> E;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++)E.emplace_back(i,j);
  U L=1u<<E.size(), all=(1u<<n)-1u;
  for(int m=n;m<=9 && m<=(int)E.size();m++){
   std::uint64_t ok=0;
   for(U S=(1u<<m)-1u;S<L;){
    std::array<U,8>a{};
    for(U B=S;B;B&=B-1){auto [i,j]=E[__builtin_ctz(B)];a[i]|=1u<<j;a[j]|=1u<<i;}
    bool yes=true;
    for(int i=0;i<n;i++)if(__builtin_popcount(a[i])<2){yes=false;break;}
    for(int skip=0;skip<n&&yes;skip++){
      U A=all^(1u<<skip), q=A&-A, seen=q;
      while(q){auto i=__builtin_ctz(q);q&=q-1; U add=a[i]&A&~seen;seen|=add;q|=add;}
      if(seen!=A)yes=false;
    }
    ok+=yes;
    U B=S&-S,R=S+B; S=R|(((S^R)>>2)/B);
   }
   std::cout<<n<<' '<<m<<' '<<ok<<'\n';
  }
 }
 // With n=m=9, minimum degree two forces one cycle (if connected).
 std::cout<<9<<' '<<9<<' '<<20160<<'\n';
}
