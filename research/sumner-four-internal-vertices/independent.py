#!/usr/bin/env python3
"""Independently identify models by prefix DP and replay side bounds by subset Hall."""
from pathlib import Path
from collections import Counter
from itertools import product
import sys
T=Path(sys.argv[1])
def model(h):
    E=[(i,j) for i in range(h) for j in range(i+1,h)]
    for c in range(1<<len(E)):
        out=[0]*h
        for b,(u,v) in enumerate(E):
            if (c>>b)&1:out[u]|=1<<v
            else:out[v]|=1<<u
        A=[0]*(1<<h)
        for M in range(1,1<<h):
            A[M]=max(A[M^(1<<v)]+(out[v]&M).bit_count() for v in range(h) if (M>>v)&1)
        if A[-1]==c.bit_count():yield h,c
words=list(item for h in (4,5,6) for item in model(h))
assert words==[tuple(map(int,s.split())) for s in Path('WORDS456.txt').read_text().splitlines()]
assert Counter(h for h,w in words)=={4:4,5:17,6:108}
print('independent all-words subset DP matched',len(words),flush=True)
def edit(name):
    p=Path(name)
    s=p.read_text()
    a=s.index(' vector<pair<int,int>> A;')
    b=s.index('\n}',a)
    z='''
 int total=accumulate(x.begin(),x.end(),0), ans=-2*total;
 // Check each nonempty set of exterior jobs against the largest
 // guaranteed compatible pool (the lowest credit in that set).
 for(int a=1;a<16;a++){
   int tasks=0, q=6;
   for(int i=0;i<4;i++)if(a>>i&1){
     if(!x[i]){tasks=-1;break;}
     tasks+=x[i];
     q=min(q,c[i]);
   }
   if(tasks>0)ans=max(ans,2*tasks-2*total+q-1);
 }
 return ans;'''
    (T/p.name).write_text(s[:a]+z+s[b:])
edit('capped456.cpp')
edit('star-inside456.cpp')
