#!/usr/bin/env python3
"""Replay explicitly provided zero-pair local keys without rediscovering them."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
needle=' for(int p=0;p<=k;p++){\n  if(modeP>=0&&p!=modeP)continue;'
patch=r'''
 if(getenv("R7_DIRECT_KEYS")){
  assert(cap==0&&!limitSites.empty()&&shardN==1&&modeP<0&&npre==0&&!listPos&&needJ<0);
  for(const auto &key:limitSites){
   assert(int(key.size())==k&&is_sorted(key.begin(),key.end()));
   U in=0;
   Row correction{};
   positive.clear();
   for(int x:key){
    assert(0<=x&&x<128&&a[x]!=0&&correction[x]==0);
    correction[x]=a[x];
    if(a[x]*chi(x,peak)==1)positive.push_back(x);
    else{assert(negAt[x]>=0);in|=U(1)<<negAt[x];}
   }
   quota=pc(in);npa=0;
   assert(int(positive.size())+quota==k&&setupPhase());
   H(correction);
   for(int y=0;y<128;y++){
    int z=2*A[y]-6*correction[y];
    assert(pal(z)||pal(-z));
   }
   const auto oldBudget=pBudget[0];
   result(in);
   assert(pBudget[0]==oldBudget+1); // an exact advertised terminal key, not a silent miss
  }
 }else
'''
assert s.count(needle)==1
s=s.replace(needle,patch+needle)
print(s,end="")
