#include <array>
#include <bit>
#include <vector>
#include <algorithm>
inline unsigned rot(unsigned s,int i){
    return ((s<<i)|(s>>(7-i)))&127u;
}
inline bool survives(unsigned a,unsigned b,int r){
    // An omitted edge at sheet x hits a translate of this pattern.
    // Negating all coordinates preserves the minimum cover size.
    static std::array<std::array<int8_t,128>,128> cache{};
    auto &c=cache[a][b];
    if(!c){
      std::array<int,128> dp;dp.fill(8);dp[0]=0;
      std::vector<unsigned> shifts;
      for(unsigned pattern:{a,b})if(pattern)for(int i=0;i<7;i++)shifts.push_back(rot(pattern,i));
      std::sort(shifts.begin(),shifts.end());
      shifts.erase(std::unique(shifts.begin(),shifts.end()),shifts.end());
      for(unsigned m=0;m<127;++m)if(dp[m]<7)for(unsigned s:shifts)dp[m|s]=std::min(dp[m|s],dp[m]+1);
      c=dp[127];cache[b][a]=c;
    }
    return c>r;
}
