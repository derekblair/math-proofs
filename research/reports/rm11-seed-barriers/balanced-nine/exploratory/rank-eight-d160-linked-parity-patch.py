#!/usr/bin/env python3
"""Link the cubic orientation equations to opposite subset selection bits."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
marker="  auto rec=[&](auto&& self,U in,U avail)->bool{"
patch=r'''
  // Each cubic coefficient of eta times the unknown affine bit is linear in
  // the xor of the chosen projected sites. Couple those bits to the subset.
  array<U,64> choiceColumns{};
  if(!p)for(unsigned t=0;t<64;t++)if(popcount(t)>=3){
   fixedRhs[t]=((mob(eta,t)-target[t])/2)&1;
   if(popcount(t)!=3)continue;
   int coef=0;
   for(int b=0;b<6;b++)if(t>>b&1){
    U character=0;
    for(unsigned i=0;i<64;i++)if(i>>b&1)character|=U(1)<<i;
    coef|=(mob(eta&character,t)&1)<<b;
   }
   for(unsigned i=0;i<L.size();i++)
    if(popcount(unsigned(coef & proj(L[i])))&1)choiceColumns[t]|=U(1)<<i;
  }
  auto linkedOK=[&](U in,U avail,U free,int need,const array<uint32_t,64>& masks,U& add,U& drop){
   array<U,128> basis{};
   array<int,128> rhs{};
   auto insert=[&](U row,int b){
    while(row){
     const auto high=uint64_t(row>>64);
     const int k=high?127-countl_zero(high):63-countl_zero(uint64_t(row));
     if(!basis[k]){basis[k]=row;rhs[k]=b;return true;}
     row^=basis[k];b^=rhs[k];
    }
    return !b;
   };
   for(unsigned t=0;t<64;t++)if(popcount(t)>=3){
    const U col=choiceColumns[t];
    if(!insert(((face[t]&free)<<64)|(col&avail),fixedRhs[t]^(pc(in&col)&1)))return false;
   }
   if(!insert(avail,need&1))return false;
   for(unsigned i=0;i<64;i++){
    const auto mask=masks[i];
    const U neg=cuts[i].neg;
    const int even=bool(mask&0x55555555u),odd=bool(mask&0xaaaaaaaau);
    if(even!=odd&&!insert(neg&avail,odd^(pc(neg&in)&1)))return false;
   }
   // Traverse low selection pivots from smallest to largest. Previously
   // forced variables reduce later rows; all other equations stay relaxed.
   for(unsigned i=0;i<64;i++)if(basis[i]){
    const U pivot=U(1)<<i;
    if(!(basis[i]&~(pivot|add|drop))){
     if((pc(basis[i]&add)&1)^rhs[i])add|=pivot;else drop|=pivot;
    }
   }
   return true;
  };
'''
assert s.count(marker)==1
s=s.replace(marker,patch+marker)
a='    if(!p&&pc(possibleOrientation)<=46&&!linearOK(possibleOrientation,0,false))return false;'
b='    if(!p&&pc(possibleOrientation)<=49&&!linkedOK(in,avail,possibleOrientation,need,masks,add,drop))return false;\n    if(add&drop)return false;'
assert s.count(a)==1
s=s.replace(a,b)
s=s.replace('if((pc(basis[i]&add)&1)^rhs[i])add|=pivot;else drop|=pivot;',
'''if(add&pivot){if((pc(basis[i]&add)&1)!=rhs[i])return false;}
     else if(drop&pivot){if((pc(basis[i]&add)&1)!=rhs[i])return false;}
     else if((pc(basis[i]&add)&1)^rhs[i])add|=pivot;else drop|=pivot;''')
print(s,end="")
