#!/usr/bin/env python3
"""Seeded finite control of six quotas; not a proof or a Lean audit."""
from functools import cache
from random import Random

rng = Random(271)

def random_order(n):
    out = [0] * n
    for u in range(n):
        for v in range(u):
            p, q = (u, v) if rng.randrange(2) else (v, u)
            out[p] |= 1 << q

    @cache
    def best(S):
        if not S:
            return (0, -1)
        return max((((out[v] & S).bit_count() + best(S ^ (1 << v))[0], v)
            for v in range(n) if (S >> v) & 1))

    S = (1 << n) - 1
    order = []
    while S:
        v = best(S)[1]
        order.append(v)
        S ^= 1 << v
    return order, lambda u, v: bool(out[u] & (1 << v))


def select(w, yes, a):
    picked = []
    for i in range(a):
        options = [u for u in w[:2*i+1] if yes(u) and u not in picked]
        assert options
        picked.append(rng.choice(options))
    return picked


counts = [0] * 6
for a in range(1, 4):
    for b in range(1, 4):
        for I in range(3):
            for O in range(3):
                n = 2*(a+b+I+O)
                if n > 12:
                    continue
                for _ in range(25):
                    order, arc = random_order(n)
                    p = 2*I+2*a-1
                    c = order[p]
                    bef = order[2*I:p]
                    aft = order[p+1:p+1+2*b]
                    src = select(bef[::-1], lambda u: arc(u, c), a)
                    snk = select(aft, lambda u: arc(c, u), b)
                    L = set(order[:p]) - set(src)
                    R = set(order[p+1:]) - set(snk)
                    assert not L & R and c not in L | R
                    assert not (set(src) | set(snk)) & (L | R)
                    inc = lambda u: sum(arc(v,u) for v in L)
                    out = lambda u: sum(arc(u,v) for v in R)
                    groups = [[inc(c)>=I], [out(c)>=O],
                              [inc(u)>=I for u in src], [out(u)>=O for u in snk],
                              [out(u)+i>=O for i,u in enumerate(src)],
                              [inc(u)+i+1>=I for i,u in enumerate(snk)]]
                    for j, group in enumerate(groups):
                        assert all(group), (j,a,b,I,O,order,src,snk,group)
                        counts[j] += len(group)
print('passed per quota:', counts, 'total', sum(counts))
