from itertools import combinations

def scope(lo,hi,base,width):
    if base>=hi or base+width<=lo: return []
    if lo<=base and base+width<=hi:return [(base,width)]
    return scope(lo,hi,base,width//2)+scope(lo,hi,base+width//2,width//2)

def full_cover(allowed,base,width):
    if all(i in allowed for i in range(base,base+width)): return {(base,width)}
    if width==1: return set()
    return full_cover(allowed,base,width//2)|full_cover(allowed,base+width//2,width//2)

intervals=0
for d in range(1,9):
    n=2**d
    for lo,hi in combinations(range(n+1),2):
        S=scope(lo,hi,0,n)
        assert set().union(*(set(range(a,a+w)) for a,w in S))==set(range(lo,hi))
        assert len(S)<=2*d
        intervals+=1
    if d>=2: assert len(scope(1,n-1,0,n))==2*d-2

# Exhaust all 256 allowed subsets at depth 3 and prove any contained
# subtree lives under one unique maximal node.
M=8
nodes={(start,w) for w in (1,2,4,8) for start in range(0,M,w)}
for mask in range(1<<M):
    I={i for i in range(M) if mask>>i&1}
    R=full_cover(I,0,M)
    contained={(a,w) for a,w in nodes if all(i in I for i in range(a,a+w))}
    assert R=={(a,w) for a,w in contained if not any(b<=a<a+w<=b+v and w<v for b,v in contained)}
    assert all(sum(b<=a<a+w<=b+v for b,v in R)==1 for a,w in contained)
    for x in I:
        after=full_cover(I-{x},0,M)
        new=set()
        for a,w in R:
            if not a<=x<a+w:new.add((a,w))
            else:
                while w>1:
                    w//=2
                    if x<a+w:new.add((a+w,w))
                    else:new.add((a,w));a+=w
        assert new==after
print(f"PASS: {intervals} exact interval scopes, 256 arbitrary scope antichains, 1024 erasure frontiers")

# Lazily sample two independent child bits per expansion. The strategy
# decides what subtree to delegate from actual earlier visible seed(s).
# Both eligible finalized keys remain exactly uniform given the full view.
from collections import Counter
from itertools import product
rows=Counter()
for a,b,c,d,e,f in product(range(2), repeat=6):
    # root -> A=a,B=b; delegate A first, then split B -> C=c,D=d.
    # delegate one child of B based on a; split the other -> E=e,F=f.
    # finalize both grandchildren without returning their values.
    side=a
    delegated=(c,d)[side]
    rows[(a,side,delegated),(e,f)] += 1
assert all(rows[v,k]==4 for v,k in rows)
print('PASS: 64 adaptive causal no-return histories (joint protected keys)')
