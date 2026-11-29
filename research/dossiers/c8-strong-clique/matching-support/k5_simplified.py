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

def cliques(adj):
    def visit(R, P, X):
        if not (P | X):
            yield R
            return
        u = next(bits(P | X))
        for i in bits(P & ~adj[u]):
            b = 1 << i
            yield from visit(R | b, P & adj[i], X & adj[i])
            P &= ~b
            X |= b
    yield from visit(0,(1 << len(adj))-1,0)

def basic_cost(z,cap,w,b):
    return z + sum(cap[i] for i in bits(w)) + sum(cap[i] for i in bits(b))

def witness(z, cap, bound, ty, singles):
    for w,b in WEIGHTS:
        cost = basic_cost(z,cap,w,b)
        if cost > bound:
            continue
        for i,(a,p) in enumerate(ty):
            d = p.bit_count()-(a&w).bit_count()-(a&b).bit_count()
            if d>0:
                if i not in singles:
                    break
                cost += d
                if cost > bound:
                    break
        else:
            return w,b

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
        if witness(z,cap,bound,ty,set()) is not None:
            report['fixed dual']+=1
            continue
        report['compatibility cap scopes']+=1
        graph=[0]*len(ty)
        for i,j in itertools.combinations(range(len(ty)),2):
            if not c8pair(g,ty[i][0],ty[j][0]):
                graph[i]|=1<<j; graph[j]|=1<<i
        for dom in cliques(graph):
            report['compatible type cliques']+=1
            sub=[ty[i] for i in bits(dom)]
            single={i for i,(a,p) in enumerate(sub) if c8pair(g,a,a)}
            if witness(z,cap,bound,sub,single) is not None:
                report['compatibility dual']+=1
                continue
            seen.add((row,delta))
            geometry(row,g,d,z,delta,bound,sub)
            report['other geometry']+=1

assert seen=={(r,d) for r in (31,54) for d in range(7,18)}|{(467,6),(467,7)}
assert report['pointwise residual']==60
assert report['hairy geometry']==12
assert report['fixed dual']==23
assert report['compatibility cap scopes']==25
assert report['compatible type cliques']==74
assert report['compatibility dual']==50
assert report['other geometry']==24
for key,value in report.items():
    print(f'{key}: {value}')
print('Matching-five simplified census and geometry passed.')
