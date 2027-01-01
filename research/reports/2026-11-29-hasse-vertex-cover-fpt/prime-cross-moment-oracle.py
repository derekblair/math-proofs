"""Exact cross-bump moments via marker contractions and #187 gap coefficients."""
from collections import Counter, defaultdict
from functools import lru_cache
from importlib.util import spec_from_file_location, module_from_spec
from itertools import combinations
from math import comb, factorial, prod
from pathlib import Path
from random import Random

_s = spec_from_file_location("coeff", Path(__file__).with_name("le-vertex-cover-fpt.py"))
_co = module_from_spec(_s)
_s.loader.exec_module(_co)

def count_gap(D, N, log):
    """Factor the row/column incidence graph before exact CoMoM."""
    if not N:
        return 1
    rowsets = [frozenset(c for c, d in enumerate(row) if d) for row in D]
    if not set.union(set(), *rowsets) == set(range(len(N))):
        return 0
    unvisited = set(range(len(N)))
    result = 1
    while unvisited:
        cs = {min(unvisited)}
        while True:
            rs = [r for r, U in enumerate(rowsets) if U & cs]
            new = cs.union(*(rowsets[r] for r in rs))
            if new == cs:
                break
            cs = new
        unvisited -= cs
        cs = sorted(cs)
        pop = tuple(N[c] for c in cs)
        if len(cs) == 1:
            result *= comb(pop[0] + len(rs)-1, len(rs)-1)
            log["single_type"] += 1
        elif len(rs) == 1:
            result *= factorial(sum(pop)) // prod(factorial(v) for v in pop)
            log["single_gap"] += 1
        else:
            result *= raw_coeff(tuple(tuple(D[r][c] for c in cs) for r in rs), pop)
            log["CoMoM"] += 1
    return result

@lru_cache(None)
def raw_coeff(D, pop):
    answer = _co.degenerate_coefficient(D, pop)
    assert answer.denominator == 1 and answer >= 0
    return int(answer)

class Oracle:
    def __init__(self, pred, m, log=None):
        self.pred, self.m = tuple(pred), tuple(m)
        assert len(pred) == len(m) and all(n > 0 for n in m)
        self.log = Counter() if log is None else log
        self.w = w = len(m)
        self.first = {i: 2*i for i in range(w)}
        self.last = {i: 2*i+(m[i]>1) for i in range(w)}
        self.marker = set(self.first.values()) | set(self.last.values())
        self.rels = {(self.first[i],self.last[i]) for i in range(w) if m[i]>1}
        self.rels |= {(self.last[i],self.first[j]) for j in range(w)
                      for i in range(w) if pred[j]>>i&1}
        self.edges = tuple(_co.hasse(pred))

    def forced_count(self, S, first=None):
        E = tuple((self.last[i],self.first[j]) for i,j in S)
        nxt, prv = dict(E), {v:u for u,v in E}
        if len(nxt) != len(E) or len(prv) != len(E):
            return 0
        components = []
        for v in sorted(self.marker - prv.keys()):
            path = [v]
            while path[-1] in nxt:
                path.append(nxt[path[-1]])
            components.append(path)
        component = {v:i for i,p in enumerate(components) for v in p}
        if len(component) != len(self.marker):      # forced cycle
            return 0
        ord_in = {v:j for p in components for j,v in enumerate(p)}
        preds = [0]*len(components)
        for u,v in self.rels:
            x,y = component[u],component[v]
            if x == y and ord_in[u] >= ord_in[v]:
                return 0
            if x != y:
                preds[y] |= 1<<x
        start = None
        if first is not None:
            want = self.first[first]
            start = component[want]
            if components[start][0] != want or preds[start]:
                return 0
        return self._sum_skeletons(components,preds,start,nxt)

    def _sum_skeletons(self, blocks, preds, start, nxt):
        capacities = [m-2 for m in self.m if m>2]
        types = [i for i,m in enumerate(self.m) if m>2]
        full = (1<<len(blocks))-1
        def visit(mask,order):
            if mask == full:
                at = {v:i for i,v in enumerate(order)}
                D = [tuple(int(at[self.first[i]] < p <= at[self.last[i]]) for i in types)
                     for p in range(1,len(order)) if nxt.get(order[p-1]) != order[p]]
                self.log["skeletons"] += 1
                return count_gap(D,capacities,self.log)
            return sum(visit(mask|1<<i, order + blocks[i]) for i in range(len(blocks))
                       if not (mask>>i&1) and not (preds[i]&~mask))
        return visit(0,[]) if start is None else visit(1<<start,blocks[start])

    def histogram(self, first=None):
        M = [0]*(len(self.edges)+1)
        for r in range(len(M)):
            for S in combinations(self.edges,r):
                M[r] += self.forced_count(S,first)
        H = [0]*len(M)
        for r in reversed(range(len(M))):
            H[r] = M[r]-sum(comb(c,r)*H[c] for c in range(r+1,len(H)))
        assert all(h>=0 for h in H)
        return tuple(H)

def literal(P, sizes):
    """Independent tiny ground truth; never used inside the numerator oracle."""
    hist = defaultdict(Counter)
    eventsets = defaultdict(Counter)
    def visit(m,w):
        if not any(m):
            S = frozenset((u,v) for u,v in zip(w,w[1:]) if P[v]>>u&1)
            hist[None][len(S)] += 1
            eventsets[None][S] += 1
            if w:
                hist[w[0]][len(S)] += 1
                eventsets[w[0]][S] += 1
            return
        for i,d in enumerate(m):
            if d and not any(P[i]>>j&1 and m[j] for j in range(len(P))):
                visit(m[:i]+(d-1,)+m[i+1:],w+(i,))
    visit(tuple(sizes),())
    return hist,eventsets

def run():
    rng = Random(933417)
    log = Counter()
    trials = hist_checks = subset_checks = 0
    for w in range(1,6):
        poss = [(u,v) for v in range(w) for u in range(v)]
        cases = [[e for j,e in enumerate(poss) if s>>j&1] for s in range(1<<len(poss))] \
          if w<=4 else [[e for e in poss if rng.randrange(2)] for _ in range(42)]
        for E in cases:
            P = _co.closed(w,E)
            for _ in range(2):
                m = tuple(rng.randrange(1,4) for i in range(w))
                if sum(m) > 10 or sum(n > 2 for n in m) > 2:
                    continue
                oracle = Oracle(P,m,log)
                H,Es = literal(P,m)
                for first in (None,*range(w)):
                    got = oracle.histogram(first)
                    assert got == tuple(H[first][c] for c in range(len(got))), (P,m,first,got,H)
                    hist_checks += 1
                    for r in range(len(oracle.edges)+1):
                        for S in combinations(oracle.edges,r):
                            got = oracle.forced_count(S,first)
                            want = sum(n for Z,n in Es[first].items() if set(S)<=Z)
                            assert got == want, (P,m,first,S,got,want)
                            subset_checks += 1
                trials += 1
    # Size scaling: complete series of three internally forced monochromatic runs;
    # number of length-2350 words is 1, but this still exercises marker gaps.
    chain = Oracle(_co.closed(3,[(0,1),(1,2)]),(700,800,850),log)
    assert chain.histogram() == (0,0,1)
    assert chain.histogram(0) == (0,0,1)
    assert chain.histogram(1) == (0,0,0)
    # Many competing words, count exactly without constructing any actual words.
    # Across two incomparable types there are no quotient-cover events.
    p,q = 21, 5
    large = Oracle(_co.closed(2,[]),(p,q),log)
    assert large.histogram() == (comb(p+q,p),)
    assert large.histogram(0) == (comb(p+q-1,p-1),)
    assert large.histogram(1) == (comb(p+q-1,p),)
    assert log["CoMoM"] > 0 and raw_coeff.cache_info().currsize > 0
    print(f"{trials} weighted posets; {hist_checks} exact histograms (including first-label); "
          f"{subset_checks} exact forced-subset checks; 6 scale checks; "
          f"oracle stats {dict(log)}; distinct CoMoM inputs {raw_coeff.cache_info().currsize}")

if __name__ == "__main__":
    run()
