#!/usr/bin/env python3
"""Classify the minimum-total-weight cyclic seven-sheet examples."""
from itertools import combinations,permutations,product
from smallest_seven import compact_types
from verify_five_seven import C,ES,W,Z,dot,dy

def canonical(w,g):
    z=(0,0,0)+g
    def renumber(p):
        G=[]
        Q=[]
        for u,v in ES:
            a,b=p[u],p[v]
            j=ES.index(tuple(sorted((a,b))))
            G.append(z[j]*(1 if a<b else -1))
            Q.append(w[j])
        P=[0]+G[:3]
        H=tuple((G[i]+P[u]-P[v])%7 for i,(u,v)in enumerate(ES)if u)
        t=pow(next(x for x in H if x),-1,7)
        return tuple(Q),tuple(t*x%7 for x in H)
    return min(renumber(p)for p in permutations(range(4)))

def go(total):
    G=[g for g in product(range(7),repeat=3)
       if next((x for x in g if x),0)==1]
    cache={}
    buckets={}
    for q in combinations(range(1,total),5):
        w=tuple(v-u for u,v in zip((0,)+q,q+(total,)))
        goods=[i for i,c in enumerate(W) if dy(dot(w,c))]
        if len(goods)<5:continue
        for g in G:
            if any(dot(Z[i][3:],g)%7==0 for i in goods):continue
            if g not in cache:cache[g]=compact_types(g)
            if any(dy(dot(w,x))for x in cache[g]):continue
            t=canonical(w,g)
            buckets[t]=buckets.get(t,0)+1
    return buckets

if __name__=="__main__":
    import sys
    total=int(sys.argv[1]) if len(sys.argv)>1 else 36
    b=go(total)
    if total==36:
        assert b=={((1,1,2,2,1,29),(1,1,3)):12,
                   ((1,1,2,2,1,29),(1,1,5)):12}
    print(len(b),sum(b.values()),flush=True)
    for t,n in sorted(b.items()):print(t,n,flush=True)
