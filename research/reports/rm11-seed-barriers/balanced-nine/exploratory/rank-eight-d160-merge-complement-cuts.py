#!/usr/bin/env python3
"""Intersect all equal or complementary Walsh-count restrictions after fixing a prefix."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
marker='    if(!moment)return false;'
patch=r'''
    // Normalize a cut to its lexicographically smaller free side. An
    // opposite-side count n becomes need-n after complementing.
    if(left<=30){
     struct K {U side;uint32_t allowed;int index;bool reversed;};
     array<K,64> banks;
     auto reflect=[&](uint32_t a){
      uint32_t b=0;
      for(;a;a&=a-1)b|=1u<<(need-countr_zero(a));
      return b;
     };
     for(int j=0;j<64;j++){
      U b=cuts[j].neg&avail,c=avail^b;
      const int fixed=pc(cuts[j].neg&in);
      const auto a=masks[j]>>fixed;
      const bool reverse=c<b;
      banks[j]={reverse?c:b,reverse?reflect(a):a,j,reverse};
     }
     sort(banks.begin(),banks.end(),[](const K& a,const K& b){return a.side<b.side;});
     for(int a=0,b;a<64;a=b){
      uint32_t c=banks[a].allowed;
      for(b=a+1;b<64&&banks[b].side==banks[a].side;b++)c&=banks[b].allowed;
      if(!c)return false;
      if(b==a+1)continue;
      const U subset=banks[a].side;
      const int u=pc(subset),l=countr_zero(c),h=31-countl_zero(c);
      if(!h)drop|=subset;
      if(l==u)add|=subset;
      if(l==need)drop|=avail^subset;
      if(h==need-left+u)add|=avail^subset;
      for(int j=a;j<b;j++){
       const int i=banks[j].index,fixed=pc(cuts[i].neg&in);
       masks[i]=(banks[j].reversed?reflect(c):c)<<fixed;
      }
     }
     if(add&drop)return false;
    }
'''
assert s.count(marker)==1
s=s.replace(marker,marker+patch)
print(s,end="")
