#!/usr/bin/env python3
"""Cross-check every median model independently; construct alternate deadline checks."""
from itertools import combinations
from pathlib import Path
from collections import Counter
import sys
D=Path(sys.argv[1])
def model(h):
    pairs=list(combinations(range(h),2))
    for w in range(1<<len(pairs)):
        B=[0]*h
        for b,(x,y) in enumerate(pairs):
            if (w>>b)&1:B[x]|=1<<y
            else:B[y]|=1<<x
        dp=[0]*(1<<h)
        for s in range(1,1<<h):
            dp[s]=max(dp[s^(1<<v)]+(B[v]&s).bit_count() for v in range(h) if (s>>v)&1)
        if dp[-1]==w.bit_count():yield (h,w)
Ws=[v for h in (4,5,6) for v in model(h)]
assert Ws==[tuple(map(int,s.split())) for s in Path('WORDS456.txt').read_text().splitlines()]
assert Counter(h for h,w in Ws)=={4:4,5:17,6:108}
print('Independent all-words DP: exact median model words 4/17/108',flush=True)
p=Path('fork-support.cpp');S=p.read_text()
a=S.index('   vector<int> p;')
b=S.index('   if(good)',a)
S=S[:a]+'''   int count[6]={},high=0;bool good=true;
   for(int j=0;j<5;j++)if(s>>j&1)++count[C[j]];
   for(int q=5;q>=0;q--)if(count[q]){
     high+=count[q];
     if(2*high>2*c+e+1-q)good=false;
   }
'''+S[b:]
(D/p.name).write_text(S)
p=Path('fork-target.cpp');S=p.read_text()
a=S.index('     vector<pair<int,int>> jobs;')
b=S.index('     if(yes)',a)
S=S[:a]+'''     int leaf[6]={};
     for(int k=0;k<5;k++)leaf[C[k]]+=X[k];
     int cumulative=0;bool yes=true;
     for(int credit=5;credit>=0;credit--)if(leaf[credit]){
       cumulative+=leaf[credit];
       if(2*cumulative>2*B+excess+1-credit)yes=false;
     }
'''+S[b:]
(D/p.name).write_text(S)
