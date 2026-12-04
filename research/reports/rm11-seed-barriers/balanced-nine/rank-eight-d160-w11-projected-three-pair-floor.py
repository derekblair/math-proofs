#!/usr/bin/env python3
"""Size nine needs three pairs: lift a projected-unweighted pair ceiling."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
def one(a,b):
 global s
 assert s.count(a)==1,a
 s=s.replace(a,b)
one('int projectedRankMode=0;',r'''
int projectedRankMode=0;
bool w11ThreePairFloor=false;
U w11KnownProjected=0;''')
one('   int bound=localMinimum-a;',r'''
   if(w11ThreePairFloor){
    assert(TOTAL==11&&(SIZ==10||SIZ==11)&&p<=1);
    int knownPairs=0;
    for(U rem=w11KnownProjected;rem;rem&=rem-1){
     const int u=tz(rem);
     if(u<(u^d)&&(w11KnownProjected>>(u^d)&1))++knownPairs;
    }
    // Each nonzero projected difference uses disjoint projected pairs.
    // Even with one double fiber, a projected pair contributes at most
    // one original pair to a specified lift of this d.
    if(knownPairs+TOTAL-p-k<3)localMinimum=max(localMinimum,10);
   }
   int bound=localMinimum-a;''')
one('   if(meanScreen(sigma,q,C,up,p,smallpaired)){',r'''
   if(w11ThreePairFloor){
    w11KnownProjected=0;
    for(int x:X)w11KnownProjected|=U(1)<<x;
    assert(pc(w11KnownProjected)==k&&TOTAL-p>=k);
   }
   if(meanScreen(sigma,q,C,up,p,smallpaired)){''')
one(' ambientMinimum=env("R7_AMBIENT_MINIMUM",0);',r'''
 ambientMinimum=env("R7_AMBIENT_MINIMUM",0);
 w11ThreePairFloor=env("R11_PROJECTED_THREE_PAIR_FLOOR",0);''')
one(' if(needOriginalCircuit)assert(TOTAL==9&&SIZ==12&&cap==0);',r'''
 if(needOriginalCircuit)assert(TOTAL==9&&SIZ==12&&cap==0);
 if(w11ThreePairFloor)assert(TOTAL==11&&(SIZ==10||SIZ==11)&&cap<=1);''')
print(s,end='')
