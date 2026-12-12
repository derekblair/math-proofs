#include <array>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>
using U=uint64_t;
int main(){
 for(int n=3;n<=9;n++){
  std::vector<std::pair<int,int>> E;
  for(int j=1;j<n;j++)for(int i=0;i<j;i++)E.emplace_back(i,j);
  U L=1ull<<E.size(), all=(1ull<<n)-1ull;
  for(int m=10;m<=10 && m<=(int)E.size();m++){
   std::uint64_t ok=0;
   for(U S=(1ull<<m)-1ull;S<L;){
    std::array<U,9>a{};
    for(U B=S;B;B&=B-1){auto [i,j]=E[__builtin_ctzll(B)];a[i]|=1ull<<j;a[j]|=1ull<<i;}
    bool yes=true;
    for(int i=0;i<n;i++)if(__builtin_popcountll(a[i])<2){yes=false;break;}
    for(int skip=0;skip<n&&yes;skip++){
      U A=all^(1ull<<skip), q=A&-A, seen=q;
      while(q){auto i=__builtin_ctzll(q);q&=q-1; U add=a[i]&A&~seen;seen|=add;q|=add;}
      if(seen!=A)yes=false;
    }
    ok+=yes;
    U B=S&-S,R=S+B; S=R|(((S^R)>>2)/B);
   }
   std::cout<<n<<' '<<m<<' '<<ok<<'\n';
  }
 }
 // With n=m=10, minimum degree two forces one cycle (if connected).
 std::cout<<10<<' '<<10<<' '<<181440<<'\n';
}
