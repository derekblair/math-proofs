#!/usr/bin/env python3
"""Exact rejection of all canonical four-label bad-majority profiles.

Only Python integers are trusted. The saved nonnegative vectors are certificates,
not values from or assumptions about any numerical optimizer.
"""
from itertools import combinations, permutations, product
from collections import Counter
from pathlib import Path
from fractions import Fraction
import json

T=tuple(range(4)); PAIRS=tuple(combinations(T,2)); ORDERS=tuple(permutations(T))
SIG={w:tuple(1 if w.index(a)<w.index(b) else -1 for a,b in PAIRS) for w in ORDERS}
DUAL=(
  (0,0,0,0,0,1),(0,0,0,0,1,0),(0,0,0,1,0,0),(0,0,0,1,0,2),
  (0,0,0,2,0,1),(0,0,1,0,0,0),(0,1,0,0,0,0),(0,1,0,0,0,2),
  (0,1,0,1,0,1),(0,2,0,0,0,1),(1,0,0,0,0,0),(1,0,0,0,2,0),
  (1,0,0,2,0,0),(2,0,0,0,1,0),(2,0,0,1,0,0))

def matchings(xs):
    if not xs:
        yield ()
        return
    a,*b=xs
    yield from matchings(b)
    for j,x in enumerate(b):
        for m in matchings(b[:j]+b[j+1:]):
            yield ((a,x),)+m

def cohorts(m):
    joined={a for e in m for a in e}
    return (*m,*((x,) for x in T if x not in joined))

def cells(m,n):
    # The first positional-mode cell has no excursion on either side.
    gs=(cohorts(m),cohorts(n))
    def modes(E):
        return ((-1,0),*((i,r) for i,s in enumerate(E) for r in range(1,len(s)+1)))
    def permits(w,g,mode):
        i,r=mode
        if not r:
            return True
        return all(x in g[i] for x in w[:r])
    ms=tuple(modes(g) for g in gs)
    desc=[]; case=[]
    for a,b in product(*ms):
        W=[w for w in ORDERS if permits(w,gs[0],a) and permits(w[::-1],gs[1],b)]
        if not W:
            continue   # Ghost cell, dropped only from synthetic lower bounds.
        desc.append((a,b))
        case.append((len(W),tuple(sum(SIG[w][i] for w in W) for i in range(6))))
    assert desc[0]==((-1,0),(-1,0))
    return gs,ms,desc,case

def solve_with_exact_tree(m,n,tree):
    gs,ms,desc,case=cells(m,n)
    rows=tuple(tuple(u-3*s[j] for u,s in case) for j in range(6))
    out=Counter(); min_baseline=None; ratio=None
    def walk(t,rows,depth):
        nonlocal min_baseline,ratio
        out['max depth']=max(out['max depth'],depth)
        if all(isinstance(x,int) for x in t):
            assert len(t)==len(rows) and all(x>=0 for x in t)
            coeff=[sum(x*y for x,y in zip(t,col)) for col in zip(*rows)]
            assert coeff[0]>0 and all(c>=0 for c in coeff)
            min_baseline=coeff[0] if min_baseline is None else min(min_baseline,coeff[0])
            m=sum(t[:6]); assert m>0
            r=Fraction(coeff[0],m)
            ratio=r if ratio is None else min(ratio,r)
            out['leaves']+=1
            return
        assert len(t)==4
        (kind,side,v,h,I),(p,q,r,s),a,b=t
        assert side in (0,1) and (v,h) in ms[1-side]
        assert I and len(I)==len(set(I)) and set(I)<set(range(len(gs[side])))
        assert all(isinstance(x,int) and x>0 for x in (p,q,r,s))
        if kind==1:
            assert p*r>=q*s  # both branches failing would violate XY<=C^2
        else:
            assert kind==2 and h<=1 and (p,q,r,s)==(4,1,4,1)
        left=[]; right=[]
        for z in desc:
            k,d=z[side]; l,e=z[1-side]
            opp=e==0 or l==v and e<=h
            C=int(opp and d==0)
            is_exc=opp and (d==1 if kind==1 else d>0)
            Icoef=int(is_exc and k in I)
            Jcoef=int(is_exc and k not in I)
            if kind==2:
                Icoef+=C;Jcoef+=C
            left.append(q*Icoef-p*C)
            right.append(s*Jcoef-r*C)
        out['rank '+str(kind)]+=1
        walk(a,rows+(tuple(left),),depth+1)
        walk(b,rows+(tuple(right),),depth+1)
    walk(tree,rows,0)
    assert min_baseline is not None
    return out,min_baseline,ratio

def main():
    path=Path(__file__).with_name("balance-four-disjoint-competition-data.json")
    M=list(matchings(T))
    fallback={}
    for m,n,t in json.loads(path.read_text()):
        key=(tuple(tuple(e) for e in m),tuple(tuple(e) for e in n))
        assert key not in fallback
        fallback[key]=t
    out=Counter(); depth=0; cmin=None; ratio=None
    for m,n in product(M,repeat=2):
        *_,cases=cells(m,n)
        if any(all(3*sum(a*b for a,b in zip(w,v))<=u*sum(w) for u,v in cases) for w in DUAL):
            out['dual profiles']+=1
            continue
        c,cm,r=solve_with_exact_tree(m,n,fallback.pop((m,n)))
        depth=max(depth,c.pop('max depth'))
        cmin=cm if cmin is None else min(cmin,cm)
        ratio=r if ratio is None else min(ratio,r)
        out+=c
        out['branching profiles']+=1
    assert not fallback
    assert out=={'dual profiles':85,'branching profiles':15,'leaves':136,'rank 1':119,'rank 2':2}
    assert depth==9 and cmin==24 and ratio==8
    print(out,"max depth",depth,"minimum positive baseline coefficient",cmin,"minimum coefficient-to-majority ratio",ratio)
if __name__=='__main__':
    main()
