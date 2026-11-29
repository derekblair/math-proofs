#!/usr/bin/env python3
"""Exact checks of modular jump replacement and cover preservation."""
import importlib.util
from functools import lru_cache
from itertools import product
from pathlib import Path
from random import Random

q = Path(__file__).with_name("modular-quotient-markers.py")
spec = importlib.util.spec_from_file_location("modular_words", q)
mw = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mw)
base = mw.counter


def brute_bumps(P):
    n = len(P)
    full = (1 << n) - 1

    @lru_cache(None)
    def solve(done, last):
        if done == full:
            return 0
        return max(solve(done | (1 << j), j) +
                   int(last >= 0 and bool(p & (1 << last)))
                   for j,p in enumerate(P) if not done >> j & 1 and not p & ~done)
    return solve(0,-1)


def jump_replacement(P, children):
    m = [len(Q) for Q in children]
    b = [brute_bumps(Q) for Q in children]
    sizes = [1 if bi + 1 == mi else 2 for mi,bi in zip(m,b)]
    gadget = mw.substitution(P, [[0]*s for s in sizes])
    C = mw.exact_cover(P)
    take = set()
    offset = 0
    for i, s in enumerate(sizes):
        if i in C:
            take.update(range(offset,offset+s))
        offset += s
    assert len(take) <= 2*len(C)
    assert all(u in take or v in take for u,v in base.hasse(gadget))
    return sum(b) + brute_bumps(gadget), sizes


def run():
    rng = Random(45429)
    exact = strict = 0
    first_gap = None
    for n in range(1,7):
        pairs = [(u,v) for v in range(n) for u in range(v)]
        if n <= 4:
            cases = [[(u,v) for i,(u,v) in enumerate(pairs) if s >> i & 1]
                     for s in range(1<<len(pairs))]
        else:
            cases = [[(u,v) for u,v in pairs if rng.randrange(3)==0] for _ in range(95)]
        for arcs in cases:
            P = base.closed(n,arcs)
            for trial in range(4):
                children = []
                for i in range(n):
                    m = (1 + rng.randrange(3)) if trial else 2
                    children.append(base.closed(m,[(u,v) for v in range(m) for u in range(v)
                                                   if trial and rng.randrange(2)]))
                total = sum(map(len,children))
                if total > 14:
                    continue
                opt,sizes = jump_replacement(P,children)
                actual = brute_bumps(mw.substitution(P,children))
                assert opt == actual
                exact += 1
                collapsed = brute_bumps(P) + sum(map(brute_bumps,children))
                if opt > collapsed:
                    strict += 1
                    if first_gap is None:
                        first_gap = (P,sizes,opt,collapsed)
    assert strict
    print(f"{exact} exact modular jump optimizations; {strict} strict gains over contiguous modules")
    print(f"First strict witness (predecessor masks, gadget sizes, optimum, contiguous): {first_gap}")


if __name__ == "__main__":
    run()
