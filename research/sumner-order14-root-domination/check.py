from itertools import combinations_with_replacement
from math import comb

def need(k):
    return max(1,2*k-2)

def fits(parts,N,u=need,start_max=False):
    order=sorted(parts,reverse=True) if start_max else parts
    for k in order:
        if N<u(k):return False
        N-=k
    return True

def part(n,lenmin=0,lower=1):
    if n==0:
        if lenmin<=0:yield ()
        return
    for k in range(lower,n+1):
        for u in part(n-k,lenmin-1,k):yield (k,*u)

# |B|=7 border for opposite degree 9: no cross exceptions
for s in range(1,5):
    incoming=list(part(13-s,9))
    assert all(max(u)<=4 for u in incoming)
    if s<=3:
        assert [1,2,5,7][s]<=7 # Ai--Lian for p plus outgoing side
        # Can reserve all other incoming places and still use the Ai--Lian size bound.
        assert all(fits(u,19,lambda k:[0,1,2,5,7][k]) for u in incoming)
    else:
        assert incoming==[(1,)*9]
        assert all(fits(u,7,lambda k:[0,1,2,5,7][k]) for u in part(4,0))

# Opposite degree 8: B has 7,8,9; total B->X arcs respectively 7,4,0.
for b in (7,8,9):
    X=26-b
    exc=4*b-comb(b,2)
    assert exc=={7:7,8:4,9:0}[b]
    # s<=3 all in-forest components fit after deleting at most one bad X seat.
    for s in (1,2,3):
        assert all(max(u)<=5 and fits(u,X-1) for u in part(13-s,8))
        assert need(s+1)<=b
    # s=4 |B|>=8 can choose p inside B; B7 needs p in X instead.
    assert all(fits(u,X-1) for u in part(9,8))
    if b>=8:assert need(5)<=b
    else:
        assert (X-1)*8+(X-1)<comb(X,2) # at least 2 X vertices of indegree>=9
        assert exc//2==3
        assert all(fits(u,b-3,start_max=True) for u in part(4) if 1 in u)
    # s=5 select X parent with >=8 predecessors and >=6 B successors.
    t={7:4,8:3,9:1}[b]
    assert (X-(t-1))*7+(t-1)*(X-1)<comb(X,2)
    assert b-exc//t>=6
    assert all(fits(u,6,start_max=True) for u in part(5) if 1 in u)
print("exact forest seat and near-sink degree checks passed")
