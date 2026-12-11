#!/usr/bin/env python3
"""Apply the ambient minimum side size to each opposite spectral hyperplane."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
a="long long nodes,scalar,rank6,pin,budget,means;"
assert s.count(a)==1
s=s.replace(a,a+"\nvector<int> spectralSites;\nint ambientMinimum=0;")
a=' allPins=env("R7_KEEP_ALL_PINS",0);'
assert s.count(a)==1
s=s.replace(a,a+'\n ambientMinimum=env("R7_AMBIENT_MINIMUM",0);')
# At this point v is the signed spectral mask, not its inverse.
a=' H(v);'
if s.count(a)!=1:
    a=' H(v);'
assert s.count(a)==1
s=s.replace(a,' for(int x=0;x<128;x++)if(v[x])spectralSites.push_back(x);\n'+a)
a='  auto rec=[&](auto&& self,U in,U avail)->bool{'
assert s.count(a)==1
s=s.replace(a,r'''
  vector<pair<U,int>> occupancyCuts;
  if(ambientMinimum)for(int d=1;d<128;d++){
   if(chi(radical,d)<0)continue; // both members of each frequency pair in same cell
   int a=0;
   for(int x:spectralSites)a+=chi(x,d)<0;
   a=min(a,SIZ-a);
   int bound=ambientMinimum-a;
   if(bound<=0)continue;
   U b=0;
   for(int i=0;i<64;i++)if(chi(ys[i],d)<0)b|=U(1)<<i;
   assert(pc(b)==32);
   occupancyCuts.emplace_back(b,bound);
  }
  auto geometryOK=[&](U one,U two,U forced){
   constexpr U full=(U(1)<<64)-1;
   for(auto [side,bound]:occupancyCuts){
    const int hi=pc(side&one)+pc(side&two),lo=pc(side&forced);
    const int hi2=pc((full^side)&one)+pc((full^side)&two),lo2=pc((full^side)&forced);
    if(hi<bound||hi2<bound||lo>m-bound||lo2>m-bound||hi+hi2<m||lo+lo2>m)return false;
   }
   return true;
  };
'''+a)
a='     U allowedOrientation=0,actualParity=0;int bi=0;'
assert s.count(a)==1
s=s.replace(a,a+'\n     U gOne=0,gTwo=0,gForced=0;')
a='      const auto bit=1u<<n;'
assert s.count(a)==1
s=s.replace(a,a+'''
      const U geo=U(1)<<(bi-1);
      if((c.possibleOne|c.possibleTwo)&bit)gOne|=geo;
      if(c.possibleTwo&bit)gTwo|=geo;
      if(!(c.optionalZero&bit))gForced|=geo;
''')
a='return hi>=m&&enHi>=hTarget&&js==J&&occ.test(m)&&'
assert s.count(a)==1
s=s.replace(a,a+'geometryOK(gOne,gTwo,gForced)&&')
a='array<uint32_t,64> masks{};int ci=0; U possibleOrientation=0;'
assert s.count(a)==1
s=s.replace(a,a+'\n    U gOne=0,gTwo=0,gForced=0;')
a='     masks[ci++]=mask;'
assert s.count(a)==1
s=s.replace(a,a+'''
     const U geo=U(1)<<(ci-1);
     if((c.possibleOne|c.possibleTwo)&mask)gOne|=geo;
     if(c.possibleTwo&mask)gTwo|=geo;
     if(!(c.optionalZero&mask))gForced|=geo;
''')
a='    if(!moment)return false;'
assert s.count(a)==1
s=s.replace(a,a+'\n    if(!geometryOK(gOne,gTwo,gForced))return false;')
print(s,end="")
