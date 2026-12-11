#!/usr/bin/env python3
"""Use all doubled-cut directions as soon as two independent relations are forced."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
a='    const U possible=need?(in|avail):in;'
assert s.count(a)==1
s=s.replace(a,r'''
    if(!rankSixFeasible(in)&&corr==5){++circuitPrune;return false;}
    {
     U used=rankSixKnown;
     for(U q=in&ordinarySites;q;q&=q-1)used|=U(1)<<P[tz(q)];
     if(affineRankProjected(used)+5-corr<6){++circuitPrune;return false;}
    }
'''+a)
a='   if(!rankSixNormal||pc(in&ordinarySites)!=5)return true;'
b=r'''
   if(!rankSixNormal)return true;
   const int corr=pc(in&ordinarySites);
   U used=rankSixKnown;
   for(U r=in&ordinarySites;r;r&=r-1)used|=U(1)<<P[tz(r)];
   if(affineRankProjected(used)>corr+1)return true;
'''
assert s.count(a)==1
s=s.replace(a,b)
print(s,end='')
