"""Exact cap-sensitive census and small geometric closures for matching size five."""
import itertools
import sys
from collections import Counter
from pathlib import Path

N = 10
ALL = (1 << N) - 1

def bits(m):
    return (i for i in range(m.bit_length()) if (m >> i) & 1)

def path(g, x, y, length):
    def visit(v, rem, need):
        if need == 1:
            return (g[v] >> y) & 1
        return any(visit(z, rem ^ (1 << z), need - 1) for z in bits(g[v] & rem))
    return visit(x, ((1 << len(g)) - 1) & ~(1 << x | 1 << y), length)

def c8pair(g, a, b):
    h = [g[i] | (((a >> i) & 1) << N) | (((b >> i) & 1) << (N + 1))
         for i in range(N)] + [a, b]
    return path(h, N + 1, N + 1, 8)

def hits(mask):
    return all(mask & (3 << i) for i in range(0, N, 2))

def candidate_edges(g):
    return [(i,j) for i,j in itertools.combinations(range(N), 2)
            if (g[i] >> j) & 1 and hits(g[i] | g[j] | (1 << i) | (1 << j))]

def relevant_masks(g):
    forbidden = [(1 << i) | (1 << j) for i,j in itertools.combinations(range(N), 2)
                 if path(g, i, j, 6)]
    degrees = list(map(int.bit_count,g))
    for a in range(1,ALL+1):
        if any(a & u == u for u in forbidden):
            continue
        p = sum(1 << i for i in bits(a) if hits(a | g[i] | (1 << i)))
        if p:
            base = max(a.bit_count(), *(degrees[i]+1 for i in bits(a)))
            yield a,p,base

def basic_cost(z,cap,w,b):
    return z + sum(cap[i] for i in bits(w)) + sum(cap[i] for i in bits(b))

def deficit(t, w, b=0):
    a,p=t
    return p.bit_count()-(a&w).bit_count()-(a&b).bit_count()

def witness(z, cap, bound, ty):
    for w,b in WEIGHTS:
        if basic_cost(z,cap,w,b) <= bound and all(deficit(t,w,b)<=0 for t in ty):
            return w,b

def charge_geometry_295(g, z, cap, ty):
    # No maximal-clique enumeration. Start with stock at roots 0, 2, 4, 6.
    w=85
    assert basic_cost(z,cap,w,0)==23
    assert len(ty)==64
    positive=[t for t in ty if deficit(t,w)>0]
    hard=[t for t in positive if not c8pair(g,t[0],t[0])]
    assert hard==[(336,336),(517,517)]
    assert c8pair(g,336,517)
    for a,b in [(336,16),(517,4)]:
        assert basic_cost(z,cap,w,b)==25
        # An active type a rules out all distinct incompatible masks. Its own
        # type is allowed to repeat, so we also check it explicitly here.
        assert all(deficit(t,w,b)<=0 for t in ty
                   if t[0]==a or not c8pair(g,a,t[0]))
    # Neither hard type occurs. At most one of these charges can occur at all,
    # since each clashes with itself as well as every other positive type.
    soft=[t for t in positive if t not in hard]
    assert len(soft)==13 and max(deficit(t,w) for t in soft)==2
    assert all(c8pair(g,a,b)
               for (a,_),(b,_) in itertools.combinations_with_replacement(soft,2))
    return 23+2

WEIGHTS=[(m,b) for m in range(ALL+1) if m.bit_count() <= 7 for b in
         ([0]+[1 << i for i in bits(m)] if m.bit_count()<7 else [0])]

def geometry(row, g, d, z, delta, bound, ty):
    # The arguments below use only exact contacts in these domains.
    union=0
    for a,p in ty:
        union|=p
    if row in (31,54):
        targets={31:[(3,5,[3,0,2,4,6,5])],
                 54:[(2,5,[2,0,3,6,4,5]),(3,4,[3,0,2,6,5,4])]}[row]
        roots=[i for a,b,_ in targets for i in (a,b)]
        assert len(set(roots))==len(roots)
        for a,b,p in targets:
            assert d[a]==d[b]==5 and not (g[a] >> b) & 1
            assert len(set(p)) == 6 and p[0]==a and p[-1]==b
            assert all((g[x] >> y) & 1 for x,y in zip(p,p[1:]))
            # No cross contact; the two exterior edges force the exterior bridge.
            for A,P in ty:
                if P & ((1 << a) | (1 << b)):
                    assert A == P and P in {1<<a,1<<b}
            assert (union >> a) & 1 and (union >> b) & 1
        assert basic_cost(z,[delta-x for x in d],union,0) - len(targets)*(delta-5) <= bound
    else:
        assert row==467 and delta in (6,7) and z==17
        assert union==sum(1 << i for i in [0,2,5,7,8])
        assert d[2]==d[8]==4 and not (g[2]>>8)&1
        assert {(a,p) for a,p in ty if p & ((1<<2)|(1<<8))} == {(516,4),(264,256)}
        # X={root 2, contact 9}, Y={root 8, contact 3}.
        # Two X and two Y force every X–Y bridge. The cycle is
        # x1–2–x2–y1–8–9–3–y2–x1.
        assert (g[8]>>9)&1 and (g[9]>>3)&1 and delta-4>=2
        assert basic_cost(z,[delta-x for x in d],union,0) == bound+1

rows=Path(sys.argv[1]).read_text().splitlines()
assert len(rows)==471
report=Counter()
seen=set()
for row,line in enumerate(rows):
    left=line.split(';')[0].split()
    g=list(map(int,left[2:])); assert len(g)==N
    z=len(candidate_edges(g)); d=list(map(int.bit_count,g))
    if row==0:
        assert all(g[2*i] == ((0b0101010101 & ~(1 << (2*i))) | (1 << (2*i+1)))
                   and g[2*i+1] == 1 << (2*i) for i in range(5))
    all_masks=list(relevant_masks(g))
    for delta in range(max(6,max(d)),18):
        report['feasible']+=1
        bound=23 if delta==6 else 7*delta-21
        ty=[(a,p) for a,p,m in all_masks if m<=delta]
        cap=[delta-x for x in d]; w=0
        for a,p in ty:
            w |= p
        if basic_cost(z,cap,w,0)<=bound:
            report['pointwise']+=1
            continue
        report['pointwise residual']+=1
        if row==0:
            assert 5*delta-9<=bound
            report['hairy geometry']+=1
            continue
        if witness(z,cap,bound,ty) is not None:
            report['fixed dual']+=1
            continue
        if row==295 and delta==7:
            assert charge_geometry_295(g,z,cap,ty)==25<=bound
            report['charge geometry']+=1
        else:
            seen.add((row,delta))
            geometry(row,g,d,z,delta,bound,ty)
            report['other geometry']+=1

assert seen=={(r,d) for r in (31,54) for d in range(7,18)}|{(467,6),(467,7)}
assert report['pointwise residual']==60
assert report['hairy geometry']==12
assert report['fixed dual']==23
assert report['charge geometry']==1
assert report['other geometry']==24
for key,value in report.items():
    print(f'{key}: {value}')
print('Matching-five simplified census and geometry passed.')
