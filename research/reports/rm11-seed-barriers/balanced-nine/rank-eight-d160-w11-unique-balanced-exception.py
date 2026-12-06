#!/usr/bin/env python3
"""At most one 5/5 local direction may force an exceptional 4/15 opposite cut."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
def one(a,b):
 global s
 assert s.count(a)==1,a
 s=s.replace(a,b)
one('  vector<pair<U,int>> occupancyCuts;', '  vector<pair<U,int>> occupancyCuts;\n  vector<U> w11BalancedExceptions;')
one('   occupancyCuts.emplace_back(b,bound);',r'''
   occupancyCuts.emplace_back(b,bound);
   if(w11ThreePairFloor&&SIZ==10&&p==1&&a==5&&bound<5)
     w11BalancedExceptions.push_back(b);''')
one('   constexpr U full=(U(1)<<64)-1;\n   for(auto [side,bound]:occupancyCuts){',r'''
   constexpr U full=(U(1)<<64)-1;
   int forcedExceptions=0;
   for(U side:w11BalancedExceptions){
    const int hi=pc(side&one)+pc(side&two),lo=pc(side&forced);
    const int hi2=pc((full^side)&one)+pc((full^side)&two),lo2=pc((full^side)&forced);
    if(hi<5||hi2<5||lo>m-5||lo2>m-5)
      if(++forcedExceptions>1)return false;
   }
   for(auto [side,bound]:occupancyCuts){''')
print(s,end='')
