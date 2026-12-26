#!/usr/bin/env python3
"""Relax the rank-seven one-circuit plane filter for rank six with one circuit."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
def one(a,b):
 global s
 assert s.count(a)==1,a
 s=s.replace(a,b)
one('int planeRepresentative=-1;','int planeRepresentative=-1, oneCircuitMinimum=6;')
one(' originalRankSeven=env("R9_ORIGINAL_RANK_SEVEN",0);',''' originalRankSeven=env("R9_ORIGINAL_RANK_SEVEN",0);
 if(env("R9_ORIGINAL_RANK_SIX_ONE_CIRCUIT",0)){
   assert(!originalRankSeven);
   originalRankSeven=true; // same one-circuit geometry, with lower projected rank
   oneCircuitMinimum=5;
 }''')
one(' if(projectedRankMode){',' if(projectedRankMode){\n  assert(oneCircuitMinimum==6);')
one('affineRankProjected(allowed)<(projectedRankMode==7?7:6)','affineRankProjected(allowed)<(projectedRankMode==7?7:oneCircuitMinimum)')
one('const int minRank=originalRankSeven?(projectedRankMode==7?7:6):0;','const int minRank=originalRankSeven?(projectedRankMode==7?7:oneCircuitMinimum):0;')
print(s,end='')
