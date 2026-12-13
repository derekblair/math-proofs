"""Replay the disjoint repair bound on all naturally labelled posets through 6."""
from collections import Counter
from itertools import combinations, permutations
from math import comb


def close(n, edges):
    up = [0] * n
    for a, b in edges:
        up[a] |= 1 << b
    for k in range(n):
        for i in range(n):
            if up[i] >> k & 1:
                up[i] |= up[k]
    return tuple(up)


def blocker(up, a, b):
    n = len(up)
    inc_a = lambda x: x != a and not ((up[a] >> x | up[x] >> a) & 1)
    inc_b = lambda x: x != b and not ((up[b] >> x | up[x] >> b) & 1)
    A = {x for x in range(n) if (x == a or up[x] >> a & 1) and inc_b(x)}
    B = {x for x in range(n) if (x == b or up[b] >> x & 1) and inc_a(x)}
    return A, B


def repair(word, A, B):
    selected = iter([x for x in word if x in A] + [x for x in word if x in B])
    return tuple(next(selected) if x in A or x in B else x for x in word)


def check():
    total_posets = triples = images = 0
    for n in range(3, 7):
        edges = list(combinations(range(n), 2))
        poses = {close(n, [p for i,p in enumerate(edges) if mask >> i & 1])
                 for mask in range(1 << len(edges))}
        for up in poses:
            total_posets += 1
            rel = [(a,b) for a,b in edges if up[a] >> b & 1]
            D = max(n-1-up[i].bit_count()-sum((x >> i)&1 for x in up) for i in range(n))
            ext = []
            for L in permutations(range(n)):
                pos = {x:i for i,x in enumerate(L)}
                if all(pos[a] < pos[b] for a,b in rel):
                    ext.append((L,pos))
            words = {L for L,_ in ext}
            for a,c in rel:
                for b in range(n):
                    if b in (a,c) or ((up[a] >> b | up[b] >> a | up[b] >> c | up[c] >> b) & 1):
                        continue
                    E = {L for L,p in ext if p[a]<p[b]<p[c]}
                    assert E
                    A,B = blocker(up,a,b)
                    C,F = blocker(up,b,c)
                    assert A.isdisjoint(F) and len(A)+len(F)<=D
                    lower, upper = Counter(), Counter()
                    for L,p in ext:
                        if p[b]<p[c]:
                            out = repair(L,A,B)
                            assert out in words and out in E
                            lower[out] += 1
                            images += 1
                        if p[a]<p[b]:
                            out = repair(L,C,F)
                            assert out in words and out in E
                            upper[out] += 1
                            images += 1
                    fe, fl = comb(len(A)+len(B),len(A)), comb(len(C)+len(F),len(F))
                    assert max(lower.values())<=fe and max(upper.values())<=fl
                    assert len(ext) <= len(E)*(fe+fl-1) <= len(E)*comb(2*D,D)
                    triples += 1
    print(f"PASS {total_posets} naturally labelled posets, {triples} outer-comparable triples, {images} individual stable repairs")


if __name__ == "__main__":
    check()
