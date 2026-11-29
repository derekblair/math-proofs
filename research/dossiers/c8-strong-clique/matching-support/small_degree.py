"""Exact small-degree upper replay by matching support, no third-party solver."""
import sys
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path

from exact_forced import bits, solve_case

sys.setrecursionlimit(10000)
CAP = int(sys.argv[2])
TARGET, EXPECTED = {
    3: (11, {3:(20,4,2,0,173),4:(2,0,0,0,0),5:(0,0,0,0,0)}),
    4: (15, {3:(72,37,15,0,20239),4:(237,4,2,0,370),5:(1,0,0,0,0)}),
    5: (19, {3:(111,91,72,0,260042),4:(1424,8,7,0,498176),5:(73,1,0,1,3)})
}[CAP]

def bound(g, ty):
    room = tuple(CAP - x.bit_count() for x in g)
    options = [(a,p.bit_count()) for a,p in ty
               if a.bit_count() <= CAP and all(room[i] > 0 for i in bits(a))]
    choices = [(tuple(bits(a)),w) for a,w in options
               if not any(a != b and b & a == b and ww >= w for b,ww in options)]
    @lru_cache(None)
    def search(r):
        best = 0
        for S,w in choices:
            if all(r[i] for i in S):
                nr = list(r)
                for i in S:
                    nr[i] -= 1
                best = max(best, w + search(tuple(nr)))
        return best
    return search(room)

def cap_five_rigidity(g):
    """The sole support row reaching 19 forces the entire extremal pair."""
    assert len(g)==10
    def cycle_with(spokes):
        def visit(v, seen, more):
            if more==1:
                return bool(spokes[v] >> 10 & 1)
            return any(visit(w,seen | 1<<w,more-1) for w in bits(spokes[v] & ~seen))
        return visit(10,1<<10,8)
    options=[]
    for a in range(1,1<<10):
        if a.bit_count()>5 or any(g[x].bit_count()>=5 for x in bits(a)):
            continue
        spokes=[r | ((a>>i&1)<<10) for i,r in enumerate(g)]+[a]
        if cycle_with(spokes):
            continue
        roots=[u for u in bits(a) if all((a | g[u] | 1<<u) & (3<<i) for i in range(0,10,2))]
        if roots:
            options.append((a,roots))
    assert options==[(264,[8]),(516,[2])]
    assert g[2].bit_count()==g[8].bit_count()==4
    assert not (g[2]>>8&1 or 264>>2&1 or 516>>8&1)
    E=lambda a: {(i,j) for i,j in combinations(range(len(a)),2) if a[i]>>j&1}
    inside={(u,v) for u,v in E(g) if all((g[u]|g[v]|1<<u|1<<v)&(3<<i) for i in range(0,10,2))}
    assert len(inside)==17
    # Equality uses both exterior types and every inside edge. A missing
    # cross-contact in both directions and distinct nonadjacent roots force 10–11.
    host=[r|((264>>i&1)<<10)|((516>>i&1)<<11) for i,r in enumerate(g)]+[264|1<<11,516|1<<10]
    true=inside|{(8,10),(2,11)}
    witness=[2054,1697,1033,2724,672,346,672,346,672,346,2054,1033]
    original=E(witness)-{(0,2),(0,11),(2,10),(10,11)}
    perm=[5,4,1,0,6,7,8,9,3,2,11,10]
    assert sorted(perm)==list(range(12))
    def via(edges):
        return {tuple(sorted((perm[i],perm[j]))) for i,j in edges}
    assert via(E(host))==E(witness) and via(true)==original
    assert len(E(host))==23 and len(true)==19
    print('Degree-five rigidity: one induced host/edge-set pair up to isomorphism.',flush=True)


banks = [list(map(int,s.split())) for s in Path(sys.argv[1]).read_text().splitlines()]
six = [r[1:] for r in banks if r[0] == 6]
assert len(six) == 3 and all(len(r) == 12 and max(map(int.bit_count,r)) == 6 for r in six)
for k, expected in EXPECTED.items():
    rows = Path(f'c8supportUnique{k}.data').read_text().splitlines()
    stages = Counter()
    kept = []
    for idx,line in enumerate(rows):
        head,tail = line.split(';')
        g = list(map(int,head.split()[2:]))
        assert len(g) == 2*k
        if any(v.bit_count() > CAP for v in g):
            continue
        stages['charts'] += 1
        z = sum(bool(g[u] >> v & 1) and all((g[u]|g[v]|1<<u|1<<v) & (3<<i)
                for i in range(0,2*k,2)) for u,v in combinations(range(2*k),2))
        ty = [tuple(map(int,s.split(':'))) for s in tail.split()]
        score = z + bound(g,ty)
        if score < TARGET:
            continue
        stages['relax_target'] += 1
        stages['relax_target_plus_one'] += (score >= TARGET + 1)
        ty = [(a,p) for a,p in ty if a.bit_count() <= CAP]
        yes,calls,_ = solve_case(g,ty,CAP,0,target=TARGET)
        stages['calls'] += calls
        stages['exact_target'] += (yes is not None)
        if yes is not None:
            kept.append((idx,score,z,g))
    keys = ['charts','relax_target','relax_target_plus_one','exact_target','calls']
    assert tuple(stages[key] for key in keys) == expected, (k,stages)
    if CAP == 5 and k == 5:
        assert len(kept) == 1 and kept[0][1] == 19
        cap_five_rigidity(kept[0][3])
    else:
        assert not kept
    print(k,{key:stages[key] for key in keys},kept,flush=True)
print(f'Degree-{CAP} exact upper replay passed.')
