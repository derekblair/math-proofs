#!/usr/bin/env python3
"""Advertise or restrict W11 projected placement keys for zero pairs only."""
from pathlib import Path
import sys
s=Path(sys.argv[1]).read_text()
def one(a,b):
 global s
 assert s.count(a)==1,a
 s=s.replace(a,b)
one('bool w11ThreePairFloor=false;',r'''
bool w11ThreePairFloor=false, w11BudgetOnly=false, w11UseKeys=false, w11ZeroOnly=false;
set<vector<int>> w11Keys,w11Seen;''')
one('   ++pBudget[p];',r'''
   if(w11ZeroOnly&&p)continue;
   if(w11BudgetOnly||w11UseKeys){
    assert(TOTAL==11&&p==0&&smallpaired==0&&X.size()==size_t(k));
    vector<int> key=X;sort(key.begin(),key.end());
    if(w11UseKeys&&!w11Keys.contains(key))continue;
    if(w11BudgetOnly){
     printf("BUDGET p=0 up=%d pos=%d size=%d",up,int(positive.size()),k);
     for(int v:X)printf(" %d:%d",v,f[v]);
     puts("");++pBudget[p];continue;
    }
    if(w11Seen.insert(key).second){
     printf("FILTERED p=0");
     for(int x:key)printf(" %d",x);
     puts("");fflush(stdout);
    }
   }
   ++pBudget[p];''')
one(' w11ThreePairFloor=env("R11_PROJECTED_THREE_PAIR_FLOOR",0);',r'''
 w11ThreePairFloor=env("R11_PROJECTED_THREE_PAIR_FLOOR",0);
 w11BudgetOnly=env("R11_UNPAIRED_BUDGET_ONLY",0);
 const char* w11File=getenv("R11_UNPAIRED_KEY_FILE");
 w11UseKeys=w11File;
 w11ZeroOnly=w11UseKeys||w11BudgetOnly||env("R11_ZERO_ONLY",0);
 if(w11ZeroOnly)printf("W11 zero-pair-only mode\n");''')
one(' if(SIZ==9)ex2=0;',r'''
 if(SIZ==9)ex2=0;
 if(w11ZeroOnly)assert(TOTAL==11&&(SIZ==10||SIZ==11));
 if(w11UseKeys){
   ifstream in(w11File);assert(in);
   vector<int>key(k);
   while(in>>key[0]){
    for(int i=1;i<k;i++)assert(bool(in>>key[i]));
    assert(is_sorted(key.begin(),key.end())&&adjacent_find(key.begin(),key.end())==key.end());
    assert(w11Keys.insert(key).second);
   }
   assert(in.eof()&&!w11Keys.empty());
 }''')
print(s,end='')
