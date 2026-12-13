#!/usr/bin/env python3
"""Literal triangle-port checks; inputs are toy cycles, not counterexamples."""
from itertools import product

# incoming/outgoing ports 0=center, 1 and 2=slots. -1 ordinary.
types=[(-1,-1),(0,0),(0,1),(1,0),(1,2)]
checks=0
for k in (4,5,6):
    for code in product(types,repeat=k):
        # A real external edge is never slot--slot.
        if any(code[i][1]>0 and code[(i+1)%k][0]>0 for i in range(k)):
            continue
        A={}
        for i,(a,b) in enumerate(code):
            if a==-1:A[i,-1]=set()
            else:
                for p in range(3):A[i,p]={(i,q) for q in range(3) if p!=q}
        for i,(_,b) in enumerate(code):
            j=(i+1)%k
            a=code[j][0]
            A[i,b].add((j,a));A[j,a].add((i,b))
        def paths(i,a,b):
            def dfs(path):
                if path[-1]==(i,b):
                    yield path
                else:
                    for w in A[path[-1]]:
                        if w[0]==i and w not in path:
                            yield from dfs(path+[w])
            yield from dfs([(i,a)])
        q=sum(a!=b for a,b in code)
        mixed=sum((a>0) != (b>0) for a,b in code)
        lengths=set()
        for parts in product(*(paths(i,a,b) for i,(a,b) in enumerate(code))):
            C=sum(parts,[])
            assert len(C)==len(set(C))
            assert all(v in A[u] for u,v in zip(C,C[1:]+C[:1]))
            lengths.add(len(C))
        assert lengths==set(range(k+q,k+2*q+1))
        good=sum(u>0 for ab in code for u in ab)
        assert good==2*q-mixed
        if k in (4,8) and k not in lengths and 2*k not in lengths:
            assert 1<=q<k//2 and k-good>=mixed+2
        checks+=1
print(checks,'literal compatible port cycles')
