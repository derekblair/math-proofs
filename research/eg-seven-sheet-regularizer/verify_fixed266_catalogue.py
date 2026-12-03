#!/usr/bin/env python3
"""Independent gain enumeration for one 266-vertex weighted K4 family."""
from itertools import combinations, permutations, product
from pathlib import Path
import json

WEIGHTS=(1,1,6,2,7,23)
E=list(combinations(range(4),2))
target={4,8,16,32}

def valid(g):
    A=[[] for _ in range(28)]
    for (u,v),w,h in zip(E,WEIGHTS,(0,0,0)+tuple(g)):
        for x in range(7):
            a=7*u+x;b=7*v+(x+h)%7
            A[a].append((b,w));A[b].append((a,w))
    def dfs(root,u,m,L,depth):
        for v,w in A[u]:
            S=L+w
            if S>32 or v<root: continue
            if v==root:
                if depth>=3 and S in target:return False
            elif not (m>>v)&1:
                if not dfs(root,v,m|(1<<v),S,depth+1):return False
        return True
    return all(dfs(i,i,1<<i,0,1) for i in range(28))

def catalogue():
    wt=dict(zip(E,WEIGHTS))
    assert [p for p in permutations(range(4)) if all(wt[tuple(sorted((p[x],p[y])))]==wt[x,y] for x,y in E)]==[tuple(range(4))]
    # The tree edges incident to vertex 0 are gauge-fixed to zero. A global
    # nonzero rescaling is fixed by choosing the first nonzero gain to be 1.
    G=[g for g in product(range(7),repeat=3) if next((x for x in g if x),1)==1]
    assert len(G)==58 # 57 nonzero projective triples and the zero presentation
    return [(list(WEIGHTS),list(g)) for g in G if valid(g)]

if __name__=="__main__":
    import sys
    actual=[json.loads(l) for l in Path(sys.argv[1]).read_text().splitlines()]
    calc=[[w,g] for w,g in catalogue()]
    assert calc==actual,(calc,actual)
    print("Exact catalogue: all",len(calc),"gain classes, with all 58 normalized triples examined")
