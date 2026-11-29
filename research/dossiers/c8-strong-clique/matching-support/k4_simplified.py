"""Solver-free paired-stock upper replay for matching size four."""
import itertools
import sys
from collections import Counter
from pathlib import Path

N = 8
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

WEIGHTS=[(m,b) for m in range(ALL+1) if m.bit_count() <= 7 for b in
         ([0]+[1 << i for i in bits(m)] if m.bit_count()<7 else [0])]

def pair_budget(z, cap, domain):
    use = 0
    for _, pot in domain:
        use |= pot
    room = [cap[i] if use >> i & 1 else 0 for i in range(N)]
    return z + sum(max(room[i], room[i+1],
                       2 if any(pot & (3 << i) == (3 << i) for _, pot in domain) else 0)
                   for i in range(0, N, 2))

def maximal_domains(adjacency):
    def visit(current, possible, excluded):
        if not (possible | excluded):
            yield current
            return
        pivot = max(bits(possible | excluded), key=lambda i: (adjacency[i] & possible).bit_count())
        for i in bits(possible & ~adjacency[pivot]):
            bit = 1 << i
            yield from visit(current | bit, possible & adjacency[i], excluded & adjacency[i])
            possible &= ~bit
            excluded |= bit
    return visit(0, (1 << len(adjacency)) - 1, 0)

def with_charge(z, cap, bound, decomp, singleton):
    for w,b in WEIGHTS:
        cost = basic_cost(z, cap, w, b)
        if cost > bound:
            continue
        deficits = [(t[0], deficit(t,w,b)) for t in decomp if deficit(t,w,b) > 0]
        if all(a in singleton for a,_ in deficits) and cost + sum(v for _,v in deficits) <= bound:
            return True
    return False

def forced_singleton_bound(g,z,cap,domain):
    assert all(a == p and a.bit_count() == 1 for a,p in domain)
    roots = [next(bits(a)) for a,_ in domain]
    # Nonadjacent active roots must create a bridge between their exterior
    # vertices. The five-edge core path closes an eight-cycle with that bridge.
    for x,y in itertools.combinations(roots,2):
        if not (g[x] >> y & 1):
            assert path(g,x,y,5)
    return z + max(sum(cap[i] for i in part) for n in range(len(roots)+1)
        for part in itertools.combinations(roots,n)
        if all(g[i] >> j & 1 for i,j in itertools.combinations(part,2)))

rows = Path(sys.argv[1]).read_text().splitlines()
assert len(rows) == 2637
stat = Counter()
for j,line in enumerate(rows):
    g = list(map(int,line.split(';')[0].split()[2:]))
    assert len(g) == N
    degrees = list(map(int.bit_count,g))
    z = len(candidate_edges(g))
    options = list(relevant_masks(g))
    for delta in range(max(6,max(degrees)),11):
        stat['feasible'] += 1
        bound = 23 if delta == 6 else 7*delta-21
        domain = [(a,p) for a,p,b in options if b <= delta]
        cap = [delta-x for x in degrees]
        if pair_budget(z,cap,domain) <= bound:
            stat['paired'] += 1
            continue
        if witness(z,cap,bound,domain) is not None:
            stat['direct dual'] += 1
            continue
        if j == 0:
            assert all(g[2*i] == ((85 ^ (1 << (2*i))) | (1 << (2*i+1))) and g[2*i+1] == 1 << (2*i)
                       for i in range(4))
            assert 4*delta-6 <= bound
            stat['hairy'] += 1
            continue
        stat['compatibility scopes'] += 1
        adjacency = [0]*len(domain)
        for a,b in itertools.combinations(range(len(domain)),2):
            if not c8pair(g,domain[a][0],domain[b][0]):
                adjacency[a] |= 1 << b
                adjacency[b] |= 1 << a
        single = {a for a,_ in domain if c8pair(g,a,a)}
        for C in maximal_domains(adjacency):
            sub = [domain[i] for i in bits(C)]
            stat['compatibility domains'] += 1
            if pair_budget(z,cap,sub) <= bound:
                stat['domain paired'] += 1
            elif with_charge(z,cap,bound,sub,single):
                stat['domain charge'] += 1
            else:
                assert j == 286 and delta == 6
                assert forced_singleton_bound(g,z,cap,sub) <= bound
                stat['forced singleton'] += 1
assert stat == {'feasible':13004,'paired':12968,'direct dual':1,'hairy':3,'compatibility scopes':32,
                'compatibility domains':2471,'domain paired':2460,'domain charge':10,'forced singleton':1}
for key,value in stat.items():
    print(f'{key}: {value}')
print('Matching-four simplified proof checks passed.')
