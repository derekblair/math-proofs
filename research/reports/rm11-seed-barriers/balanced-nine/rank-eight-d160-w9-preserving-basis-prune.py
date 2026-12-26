#!/usr/bin/env python3
"""Force the five opposite correction cosets to be a quotient basis."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
a='  auto rec=[&](auto&& self,U in,U avail)->bool{'
assert s.count(a)==1
s=s.replace(a,r'''
  auto extendBasis=[](array<int,7>& R,int x){
   while(x){
    const int j=31-countl_zero(unsigned(x));
    if(!R[j]){R[j]=x;return true;}
    x^=R[j];
   }
   return false;
  };
  auto basisChoices=[&](U in,U& avail,int need,int corr){
   assert(projectedRankMode==7&&freeCorr==5);
   array<int,7> R{};
   const int origin=X[0];
   extendBasis(R,X[1]^origin);
   extendBasis(R,X[2]^origin);
   for(U p=in&ordinarySites;p;p&=p-1)
    if(!extendBasis(R,P[tz(p)]^origin))return false;
   U keep=avail&~ordinarySites;
   for(U p=avail&ordinarySites;p;p&=p-1){
    auto B=R;
    if(extendBasis(B,P[tz(p)]^origin))keep|=p&-p;
   }
   avail=keep;
   if(5-corr<0||5-corr>need||5-corr>pc(keep&ordinarySites)
      ||need-(5-corr)>pc(keep&~ordinarySites))return false;
   int reached=2+corr;
   for(U p=keep&ordinarySites;p;p&=p-1)reached+=extendBasis(R,P[tz(p)]^origin);
   return reached==7;
  };
'''+a)
a='    if(need<0||need>left||corr>freeCorr)return false;'
assert s.count(a)==1
s=s.replace(a,a+r'''
    if(projectedRankMode==7){
     U keep=avail;
     if(!basisChoices(in,keep,need,corr)){++circuitPrune;return false;}
     const int slots=5-corr, reverse=need-slots;
     const U own=keep&ordinarySites, other=keep&~ordinarySites;
     const U force=(slots==pc(own)?own:0)|(reverse==pc(other)?other:0);
     const U forbid=(!slots?own:0)|(!reverse?other:0);
     if(keep!=avail||force||forbid){in|=force;avail=keep&~(force|forbid);continue;}
    }
''')
a='    if(corrMin>corrMax)return false;'
assert s.count(a)==1
s=s.replace(a,'    if(projectedRankMode==7){corrMin=max(corrMin,5);corrMax=min(corrMax,5);}\n'+a)
print(s,end='')
