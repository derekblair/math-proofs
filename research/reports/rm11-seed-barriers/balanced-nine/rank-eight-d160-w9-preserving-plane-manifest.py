#!/usr/bin/env python3
"""Enumerate or selectively replay the common rank-preserving plane budget."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
def one(a,b):
 global s
 assert s.count(a)==1,a
 s=s.replace(a,b)
one('#include <set>','#include <set>\n#include <fstream>')
one('int projectedRankMode=0;','''int projectedRankMode=0;
bool onlyPlaneBudget=false,filterPlaneKeys=false;
set<array<int,4>> allowedPlaneKeys,printedPlaneKeys;
''')
one('   ++pBudget[p];',r'''
   if(onlyPlaneBudget||filterPlaneKeys){
    assert(projectedRankMode==7&&p==0&&X.size()==4);
    array<int,4> key{};
    copy(X.begin(),X.end(),key.begin());sort(key.begin(),key.end());
    if(filterPlaneKeys&&!allowedPlaneKeys.contains(key))continue;
    if(onlyPlaneBudget){
     printf("BUDGET p=0 up=%d pos=%d size=4",up,int(positive.size()));
     for(int x:X)printf(" %d:%d",x,f[x]);
     puts("");++pBudget[p];continue;
    }
    if(printedPlaneKeys.insert(key).second){
     printf("FILTERED p=0");
     for(int x:key)printf(" %d",x);
     puts("");fflush(stdout);
    }
   }
   ++pBudget[p];''')
one(' projectedRankMode=env("R9_PROJECTED_RANK_MODE",0);',r'''
 projectedRankMode=env("R9_PROJECTED_RANK_MODE",0);
 onlyPlaneBudget=env("R9_PRESERVING_BUDGET_ONLY",0);
 if(const char* path=getenv("R9_PRESERVING_KEY_FILE")){
  filterPlaneKeys=true;
  ifstream in(path);
  assert(in);
  array<int,4> key{};
  while(in>>key[0]>>key[1]>>key[2]>>key[3]){
   assert(is_sorted(key.begin(),key.end())&&adjacent_find(key.begin(),key.end())==key.end());
   assert(allowedPlaneKeys.insert(key).second);
  }
  assert(in.eof()&&!allowedPlaneKeys.empty());
 }
 if(onlyPlaneBudget||filterPlaneKeys)assert(projectedRankMode==7);''')
print(s,end='')
