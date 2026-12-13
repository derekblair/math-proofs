#!/usr/bin/env python3
"""Independent re-check of Lemma 7A with a different algorithm (bitmask DP over vertex subsets; enumerates all 2^21 edge sets)."""
import itertools
V=range(7); P=list(itertools.combinations(V,2))
def analyse(adj):
    reach=[[0]*7 for _ in range(1<<7)]
    for v in V: reach[1<<v][v]=1<<v
    for mask in range(1,1<<7):
        for v in V:
            r=reach[mask][v]
            if not r: continue
            for w in V:
                if adj[v]>>w&1 and not mask>>w&1:
                    reach[mask|1<<w][w]|=r
    ham=set(); p6=set()
    for mask in range(1<<7):
        c=bin(mask).count('1')
        if c not in (6,7): continue
        for v in V:
            r=reach[mask][v]
            for s in V:
                if r>>s&1 and s!=v:
                    (ham if c==7 else p6).add(frozenset((s,v)))
    return ham,p6
cnt=0; pend=0
for bits in range(1<<21):
    ne=bin(bits).count('1')
    if ne<16: continue
    adj=[0]*7
    for i,(a,b) in enumerate(P):
        if bits>>i&1: adj[a]|=1<<b; adj[b]|=1<<a
    cnt+=1
    ham,p6=analyse(adj)
    degs=[bin(x).count('1') for x in adj]
    if 1 in degs:
        pend+=1; v=degs.index(1); c=adj[v].bit_length()-1
        assert {frozenset(p) for p in P}-p6=={frozenset((v,c))}; continue
    assert len(p6)==21
    if ne>=18: assert len(ham)==21
    for S in itertools.combinations(V,4):
        assert any(frozenset(pr) in ham for pr in itertools.combinations(S,2))
print("OK(dp)",cnt,pend)
