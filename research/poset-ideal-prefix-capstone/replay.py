#!/usr/bin/env python3
"""Exact finite controls for the ideal-prefix product. Not a proof of an unbounded claim."""
from itertools import combinations, permutations, product
def posets(n):
    pairs=list(combinations(range(n),2))
    for mask in range(1<<len(pairs)):
        rel={e for i,e in enumerate(pairs) if mask>>i&1}
        if all((a,c) in rel for a,b,c in combinations(range(n),3)
               if (a,b) in rel and (b,c) in rel):
            yield rel
def ext(labels, rel):
    return [s for s in permutations(labels) if all(
        s.index(a)<s.index(b) for a,b in rel if a in labels and b in labels)]
def finite():
    np=nc=nf=nw=0
    for n in range(6):
        V=tuple(range(n))
        for rel in posets(n):
            np+=1
            E=ext(V,rel)
            for k in range(n+1):
                A,B=V[:k],V[k:]
                D=max((sum((a,b) not in rel for b in B) for a in A),default=0)
                for h in range(D,len(B)+2):
                    nc+=1
                    q=min(h,len(B))
                    allset=set()
                    for t in combinations(B,q):
                        if any(a in B and b in t and a not in t for a,b in rel): continue
                        T=set(t)
                        S=tuple(sorted(set(A)|T))
                        O=tuple(b for b in B if b not in T)
                        pre,post=ext(S,rel),ext(O,rel)
                        exact={w for w in E if set(x for x in w if x in B and
                               sum(z in B for z in w[:w.index(x)])<q)==T}
                        made={u+v for u,v in product(pre,post)}
                        assert exact==made and not (allset&made)
                        nf+=1
                        for a,b in combinations(S,2):
                            l=sum(w.index(b)<w.index(a) for w in exact)
                            r=sum(u.index(b)<u.index(a) for u in pre)*len(post)
                            assert l==r
                            nw+=1
                        allset |= made
                    assert allset==set(E)
    print(f'{np=} {nc=} {nf=} {nw=}')
    # If the cap is below the bound, the literal-prefix conclusion can fail.
    assert (1,0) in ext((0,1),set())
    assert set((1,0)[:1])!={0}
if __name__=='__main__': finite()
