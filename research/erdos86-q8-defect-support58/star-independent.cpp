#include <array>
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>

// Set vertex 0 to maximum degree d, then by permutation assign
// its neighbors to 1..d. The remaining 21 labelled pairs are free.
int main(){
    using A=std::array<unsigned,7>;
    std::array<int,29> win; win.fill(-1);
    std::vector<std::pair<int,int>> pairs;
    for(int x=0;x<7;x++)for(int y=x+1;y<7;y++)pairs.emplace_back(x,y);
    for(int d=0;d<=7;d++){
        A hs{}; const unsigned spokes=(1u<<d)-1;
        unsigned previous=0;
        for(unsigned i=0;i<(1u<<21);i++){
            unsigned mask=i^(i>>1);
            if(i){
                auto [x,y]=pairs[std::countr_zero(mask^previous)];
                hs[x]^=1u<<y; hs[y]^=1u<<x;
            }
            previous=mask;
            int wedges=d*(d-1)/2;
            bool valid=true;
            for(int x=0;x<7;x++){
                int degree=std::popcount(hs[x])+int(x<d);
                if(degree>d){valid=false;break;}
                wedges+=degree*(degree-1)/2;
            }
            if(!valid)continue;
            int tri=0;
            for(int x=0;x<7;x++){
                if(x<d)tri+=std::popcount(hs[x]&spokes&(~0u<<(x+1)));
                for(int y=x+1;y<7;y++)if((hs[x]>>y)&1)
                    tri+=std::popcount(hs[x]&hs[y]&(~0u<<(y+1)));
            }
            const int m=d+std::popcount(mask);
            const int count=wedges-3*tri;
            assert(count>=0);
            win[m]=std::max(win[m],count);
        }
    }
    assert(win[7]==21&&win[9]==21);
    for(unsigned i=0;i<win.size();i++)std::cout<<i<<' '<<win[i]<<'\n';
}
