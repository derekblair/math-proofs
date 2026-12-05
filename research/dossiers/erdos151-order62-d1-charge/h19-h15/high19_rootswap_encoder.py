"""Require co-owner hit counts from clean swaps retaining the center."""
from high19_upgraded_encoder import enc as base
from data import J
from functools import cache
@cache
def independent(S):
    return [b for b in range(1,512)
            if all(not(S[v]&b) for v in range(9) if b>>v&1)]
def enc(r,D,h,s):
    F,V,bits,rows,lo,hi=base(r,D,h,s)
    S=tuple(J[r]['S'][:9])
    L=[[] for _ in range(12)]
    for v,G in zip(V,bits):
        if v[0]=='D':H=v[1:]
        elif v[0]=='X':H=v[1]
        else:continue
        mask=sum(1<<i for i in H)
        for u in H:L[u].append((mask,G))
    for b in independent(S):
      for u in range(12):
        d=S[u].bit_count() if u<9 else 0
        q=b.bit_count()-d
        if b>>u&1 or q<=0:continue
        G=[i for m,T in L[u] if m&b for i in T]
        F.add(F.ge(tuple(G),q))
    return F,V,bits,rows,lo,hi
