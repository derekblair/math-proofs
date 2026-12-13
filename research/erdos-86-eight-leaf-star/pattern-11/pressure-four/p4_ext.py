"""Saturation by an exact pressure-four anchored core and pressure-four exterior."""
from component import components,group,L,N
from near_origin import cases
from bridges import pressure
from itertools import combinations
from functools import lru_cache
@lru_cache(None)
def cores(i):return tuple(W for W,p in components(i) if p==4)
def complete(i,j):
    roots=cases(11)[1][i][0]
    W=cores(i)[j]
    V=tuple(x for x in L if x not in W and all((x^y).bit_count()>=4 for y in W))
    idx={x:j for j,x in enumerate(V)}
    B=(1<<len(V))-1
    OK=[sum(1<<j for j,y in enumerate(V) if (x^y).bit_count()>=4) for x in V]
    vv=set(V)
    E=[(x,y) for x in V for y in N[x]&vv if x<y]
    Zs={tuple(sorted(set(a+b))) for a,b in combinations(E,2)}
    Wset=set(W)
    S=[g for g in group(roots) if {g[x] for x in W}==Wset]
    reps=[];n=0;visited=set()
    def en(U,k,Z):
        if k==0:
            yield tuple(sorted(Z));return
        while U.bit_count()>=k:
            b=U&-U;U^=b;h=b.bit_length()-1
            yield from en(U&OK[h],k-1,(*Z,V[h]))
    for Z in sorted(Zs):
        if pressure(Z)!=4:continue
        U=B
        for x in Z:U&=OK[idx[x]]
        for T in en(U,13-len(W)-len(Z),Z):
            n+=1
            if T in visited:continue
            orb={tuple(sorted(g[x] for x in T)) for g in S}
            assert not visited.intersection(orb)
            visited|=orb
            reps.append(tuple(sorted((*W,*T))))
    assert n==len(visited)
    return sorted(reps),n,W
