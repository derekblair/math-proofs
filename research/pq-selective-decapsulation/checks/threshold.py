"""Exact pure-math controls for a threshold combiner; no crypto/network I/O."""
from itertools import product,combinations
from collections import Counter,defaultdict
from math import prod


def field(q):
    if q == 4:
        def add(x,y): return x^y
        sub=add
        def mul(x,y):
            s=0
            while y:
                if y&1: s^=x
                y >>= 1
                x <<= 1
                if x&4:x^=7
            return s
    else:
        def add(x,y):return (x+y)%q
        def sub(x,y):return (x-y)%q
        def mul(x,y):return (x*y)%q
    def ev(P,x):
        v=0
        for a in reversed(P): v=add(mul(v,x),a)
        return v
    return add,sub,ev


def trial(q,n,t,f,external):
    add,sub,ev=field(q)
    T=tuple(range(q))
    polys=list(product(T,repeat=t))
    pivot=len(range(f if external else t))
    use=tuple(combinations(range(n),t))
    compromised=tuple(combinations(range(n),f))
    maps={S:{tuple(ev(P,u) for u in S):P for P in polys} for S in use}
    assert all(len(m)==q**t for m in maps.values())
    pivots=dict()
    for P in polys:
        key=P[f:]
        code=tuple(ev(P,j) for j in range(pivot))
        index=(code,key) if external else code
        assert index not in pivots
        pivots[index]=P

    seen=Counter()
    pools=defaultdict(Counter)
    for x in product(T,repeat=n):
        for Kext in (product(T,repeat=t-f) if external else [None]):
            P=pivots[(x[:pivot],Kext) if external else x[:pivot]]
            K=P[f:]
            if external: assert K==Kext
            B=tuple(0 if i<pivot else sub(x[i],ev(P,i)) for i in range(n))
            assert all(x[i]==add(ev(P,i),B[i]) for i in range(n))
            seen[P,B]+=1
            for S in use:
                Q=maps[S][tuple(sub(x[i],B[i]) for i in S)]
                assert Q[f:]==K
            for F in compromised:
                pools[F,B,tuple(x[i] for i in F)][K]+=1
    assert set(seen.values())=={1}
    assert len(seen)==q**(t+n-pivot)
    assert all(len(p)==q**(t-f) and len(set(p.values()))==1 for p in pools.values())
    assert (n-t)*(t-f) == ((n-f)-(t-f))*(t-f)
    return len(seen),len(pools)

fixtures=cases=privacy=0
for q in (2,3,4,5):
    for n in range(1,q+1):
        for t in range(1,n+1):
            for f in range(t):
                states,pc=trial(q,n,t,f,False)
                fixtures+=1; cases+=states; privacy+=pc
                if n <= 4:
                    states,pc=trial(q,n,t,f,True)
                    fixtures+=1; cases+=states; privacy+=pc

# The following evaluates the affine-decapsulation facts of the ROM proof
# on a tiny abstract fixture. The underlying black-box secret outputs are
# just constants or independent toy field evaluations, never real keys.
q,n,t,f=5,4,3,1
mask=tuple(range(1 << n))
add,sub,ev=field(q)
Cset=tuple(combinations(range(n),t))
tab={S:{tuple(ev(P,j) for j in S):P
        for P in product(range(q),repeat=t)} for S in Cset}
# Coordinate 3 is public/exposed. Choose the low coefficient to match
# the given constant at 3; remaining high coefficients are independent.
coords=tuple(product(range(q),repeat=t-f))
P={R:(sub(3,ev((0,)+R,3)),)+R for R in coords}
def maps(changed, rB, override):
    out=[]
    for S in Cset:
        def eval_map(R):
            y=[sub(ev(P[R],i) if changed&(1 << i)==0 else override[i],
                   rB if i==3 else 0) for i in S]
            return tab[S][tuple(y)][f:]
        out.append(tuple(eval_map(R) for R in coords))
    return tuple(out)

ranks=Counter()
pair_cases=0
for m,b,k in product(mask,range(q),range(q)):
    if m == 0 and b == 0: continue # identical immutable challenge
    fs=maps(m,b,tuple((k+i)%q for i in range(n)))
    for A in fs:
        img=Counter(A)
        assert len(img) in (1,q,q*q) and len(set(img.values()))==1
        ranks[len(img)]+=1
    for A,B in combinations(fs,2):
        hits=sum(x==y for x,y in zip(A,B))
        assert hits <= q or A==B
        pair_cases+=1
assert all(ranks[r] for r in (1,q,q*q))

assert 4*1088+32==4384
assert ((4-3)*256,(4-1)*256,(3-1)*256)==(256,768,512)
print('PASS',fixtures,'parameter profiles,',cases,'perfect inverse/all-subset checks,',
      privacy,'conditional secrecy views; exact ROM affine ranks',dict(sorted(ranks.items())),
      'and',pair_cases,'same-transcript affine pair controls')

# Pointwise coverage control for a fixed list of QROM program maps, now
# including one repeated affine map (cached) and the exact challenge map.
# Every reserved point is a pair (canonical transcript, high coefficients).
fixed=tuple((C,A) for C,(m,b,k) in enumerate(((1,0,2),(2,1,0),(3,2,1)))
            for A in maps(m,b,tuple((k+i)%q for i in range(n))) if len(set(A))>1)
iC=10
count=Counter()
for j,R in enumerate(coords):
    hits={(C,A[j]) for C,A in fixed}
    hits.add((iC,R))
    for x in hits:
        count[x]+=1
assert max(count.values()) <= len(fixed)*q + 1
assert all(count[iC,R]==1 for R in coords)
print('PASS fixed quantum-program set pointwise coverage control',len(fixed),'nonconstant affine maps')
