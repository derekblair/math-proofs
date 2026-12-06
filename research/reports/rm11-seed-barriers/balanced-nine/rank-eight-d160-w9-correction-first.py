#!/usr/bin/env python3
"""Reorder exhaustive search to fix projected basis choices first."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
def replace(a,b):
 global s
 assert s.count(a)==1,a
 s=s.replace(a,b)
replace('int projectedRankMode=0;', '''int projectedRankMode=0;
bool correctionsFirst=false, fullLinkedParity=false;
''')
replace(' projectedRankMode=env("R9_PROJECTED_RANK_MODE",0);', r'''
 projectedRankMode=env("R9_PROJECTED_RANK_MODE",0);
 correctionsFirst=env("R9_PRESERVING_CORRECTIONS_FIRST",0);
 fullLinkedParity=env("R9_PRESERVING_FULL_LINKED",0);
 if(correctionsFirst||fullLinkedParity)assert(projectedRankMode==7);
''')
replace('    if(!p&&pc(possibleOrientation)<=49&&!linkedOK(in,avail,possibleOrientation,need,masks,add,drop))return false;',r'''
    if(!p&&(fullLinkedParity||pc(possibleOrientation)<=49)&&
        !linkedOK(in,avail,possibleOrientation,need,masks,add,drop))return false;''')
replace('    U b=best&-best;',r'''
    if(correctionsFirst&&(avail&ordinarySites)){
     const U hard=best&avail&ordinarySites;
     best=hard?hard:(avail&ordinarySites);
    }
    U b=best&-best;''')
print(s,end='')
