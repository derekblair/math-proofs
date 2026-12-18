from itertools import combinations
from importlib.machinery import SourceFileLoader
from pathlib import Path
from math import comb
from collections import Counter
from random import Random
J=SourceFileLoader('jump',str(Path(__file__).with_name('jump-assignment-reference.py'))).load_module()

def count(n,E,first=None):
    G=J.tc(n,E)
    P=[sum(1<<j for j in range(n) if G[j]>>i&1) for i in range(n)]
    ways=[0]*(1<<n)
    mask=0 if first is None else 1<<first
    if first is not None and P[first]:return 0
    ways[mask]=1
    for I in range(1<<n):
        if not ways[I]:continue
        for j in range(n):
            if not (I>>j&1) and P[j]&~I==0:ways[I|1<<j]+=ways[I]
    return ways[-1]

def inverse(M):
    H=[sum((-1)**(s-b)*comb(s,b)*M[s] for s in range(b,len(M))) for b in range(len(M))]
    assert min(H)>=0
    return H

def audit(n,E,S0):
    H=J.hasse(n,E);G=J.tc(n,H)
    r=max(n,1);want=[[0]*r for _ in range(n+1)];M=[[0]*r for _ in range(n+1)]
    for L in J.ext(n,H):
        b=len(J.bump_set(G,L));want[n][b]+=1
        if n:want[L[0]][b]+=1
    feasible=0
    for S in J.subsets(H):
        X=J.compress(n,H,S)
        if X is None:continue
        blocks,Q=X;feasible+=1
        new_anchors={i for i,B in enumerate(blocks) if any(x in S0 for x in B)}
        # Hasse edges of the quotient occur in the literal residual graph Q.
        assert set(J.hasse(len(blocks),Q))<=Q
        assert len(new_anchors)<=len(S0)
        M[n][len(S)]+=count(len(blocks),Q)
        for i,B in enumerate(blocks):
            M[B[0]][len(S)]+=count(len(blocks),Q,i)
    for f in range(n+1):
        assert inverse(M[f])==want[f],(n,H,S0,f,M[f],want[f])
        assert all(M[f][s]==sum(comb(b,s)*want[f][b] for b in range(s,r)) for s in range(r))
    return feasible

total=counts=conditioned=0
for n in range(6):
    inputs={J.hasse(n,E) for E in J.subsets(tuple(combinations(range(n),2)))}
    for E in inputs:
        counts+=audit(n,E,{i for i in range(n) if i%3==0});total+=1;conditioned+=n
R=Random(80919)
for n in range(6,10):
    for _ in range(35):
        W=list(range(n));R.shuffle(W)
        E=[(i,j) for i,j in combinations(W,2) if R.randrange(4)==0]
        counts+=audit(n,E,set(R.sample(W,R.randrange(0,4))));total+=1;conditioned+=n
print(total,'literal posets;',counts,'feasible selected subsets;',conditioned,'first-label histograms')
