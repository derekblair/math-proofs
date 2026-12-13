"""Exact antichain triple checks for the outer-pair threshold and cut case."""
from collections import Counter
from itertools import combinations, permutations
from math import comb
from comparable_triple import close


def replay():
    nt = cut = reached = 0
    for n in range(3, 7):
        edges = list(combinations(range(n), 2))
        poses = {close(n, [p for i,p in enumerate(edges) if mask >> i & 1])
                 for mask in range(1 << len(edges))}
        for up in poses:
            down = [sum(1 << x for x in range(n) if up[x] >> i & 1) for i in range(n)]
            I = [set(x for x in range(n) if x != i and not ((up[i] | down[i]) >> x & 1)) for i in range(n)]
            D = max(map(len, I))
            triples = [(a,b,c) for a,b,c in permutations(range(n),3)
                       if b in I[a] and c in I[a] and c in I[b]]
            if not triples:
                continue
            ext = Counter()
            pair = Counter()
            total = 0
            rel = [(a,b) for a,b in edges if up[a] >> b & 1]
            for L in permutations(range(n)):
                p = {x:i for i,x in enumerate(L)}
                if all(p[a]<p[b] for a,b in rel):
                    total += 1
                    pair.update(combinations(L,2))
                    ext.update(combinations(L,3))
            for a,b,c in triples:
                target, outer = ext[a,b,c], pair[a,c]
                envelope = comb(2*D-2,D-1)+D-1
                assert target and target*envelope >= outer
                nt += 1
                if outer*comb(2*D,D) >= total*envelope:
                    reached += 1
                    assert target*comb(2*D,D) >= total
                if len(I[b]) == 2:
                    cut += 1
                    assert target*(len(I[a])*len(I[c])+2) >= total
    # With L < b < U, a after L and c before U, base extension unique.
    # Slot sets have sizes p and q and overlap precisely beside b.
    sharp=0
    for p in range(2,65):
        for q in range(2,65):
            b=q-2
            A=range(b,b+p); C=range(q)
            assert len(set(A)&set(C))==2
            assert sum(aa<=b<cc for aa in A for cc in C)==1
            sharp += 1
    print(f"PASS {nt} antichain ordered triples; {reached} meet the outer threshold; {cut} have middle degree two; {sharp} sharp slot models")


if __name__ == "__main__":
    replay()
