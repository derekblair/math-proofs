#!/usr/bin/env python3
"""Extremal markers for weighted prime modular quotients, exactly replayed."""
import importlib.util
from functools import lru_cache
from itertools import permutations, product
from math import factorial, prod
from pathlib import Path
from random import Random

module_path = Path(__file__).with_name("le-vertex-cover-fpt.py")
spec = importlib.util.spec_from_file_location("cover_counter", module_path)
counter = importlib.util.module_from_spec(spec)
spec.loader.exec_module(counter)


def exact_cover(P):
    n = len(P)
    H = counter.hasse(P)
    return {v for v in range(n) if (s >> v) & 1} if (
        s := min((s for s in range(1 << n) if all(
            (s >> u) & 1 or (s >> v) & 1 for u, v in H)), key=int.bit_count)
    ) else set()


def by_markers(P, sizes, C, coefficient, distinguished=None, t=1):
    """Count quotient words. Mark absolute first and last of each core type."""
    n = len(P)
    assert all(m > 0 for m in sizes)
    assert all(u in C or v in C for u, v in counter.hasse(P))
    markers = tuple((v, p) for v in sorted(C) for p in range(1 + (sizes[v] > 1)))
    dependency = [(u, v) for u in C for v in C if P[v] >> u & 1]
    total = 0
    if distinguished is not None:
        assert distinguished in C and sizes[distinguished] == 1
    for order in permutations(markers):
        position = {a: i for i, a in enumerate(order)}
        left = {v: position[v, 0] for v in C}
        right = {v: position[v, int(sizes[v] > 1)] for v in C}
        if any(left[v] > right[v] for v in C) or any(right[u] >= left[v] for u, v in dependency):
            continue
        early = position[distinguished, 0] if distinguished is not None else -1
        intervals = {}
        for v, m in enumerate(sizes):
            if v in C:
                m -= 1 + (m > 1)
                a, b = left[v] + 1, right[v]
            else:
                a = max((right[u] + 1 for u in C if P[v] >> u & 1), default=0)
                b = min((left[u] for u in C if P[u] >> v & 1), default=len(markers))
            if not m:
                continue
            if a > b:
                break
            intervals.setdefault((a, b), []).append(m)
        else:
            N = tuple(map(sum, intervals.values()))
            if not N:
                total += t**max(early,0)
                continue
            D = [[(t if i <= early else 1)*int(a <= i <= b) for a, b in intervals]
                 for i in range(1 + len(markers))]
            D = [row for row in D if any(row)]
            if not D:
                continue
            scale = prod(factorial(sum(ms)) // prod(map(factorial, ms))
                         for ms in intervals.values())
            total += t**max(early,0) * scale * coefficient(D, N)
    assert int(total) == total
    return int(total)


def direct_word_count(P, sizes):
    @lru_cache(None)
    def visit(remaining):
        if not any(remaining):
            return 1
        return sum(visit(tuple(v - (i == j) for j, v in enumerate(remaining)))
                   for i, v in enumerate(remaining) if v and all(
                       not remaining[j] for j in range(len(P)) if P[i] >> j & 1))
    return visit(tuple(sizes))


def substitution(P, modules):
    """Literal labelled substitution reference."""
    offset = []
    preds = []
    for i, mod in enumerate(modules):
        offset.append(len(preds))
        before = sum(((1 << len(modules[j])) - 1) << offset[j]
                     for j in range(i) if P[i] >> j & 1)
        preds.extend(before | (p << offset[-1]) for p in mod)
    return preds


def brute_node(P, modules):
    return counter.brute(substitution(P, modules))


def restrict(P, alive):
    return [sum(((P[v] >> u) & 1) << i for i, u in enumerate(alive))
            for v in alive]


def from_tree(T, coefficient, forbidden=frozenset()):
    if isinstance(T, int):
        return (0, 1) if T in forbidden else (1, 1)
    P, children = T
    reduced = [from_tree(a, coefficient, forbidden) for a in children]
    live = [i for i, (m, _) in enumerate(reduced) if m]
    C = exact_cover(P)
    Q = restrict(P, live)
    D = {i for i, u in enumerate(live) if u in C}
    assert all(u in D or v in D for u, v in counter.hasse(Q))
    sizes = [reduced[i][0] for i in live]
    return sum(sizes), prod(reduced[i][1] for i in live) * by_markers(Q, sizes, D, coefficient)


def literal_tree(T):
    if isinstance(T, int):
        return [0]
    P, children = T
    return substitution(P, [literal_tree(a) for a in children])


def lex(T, P, coefficient, rank):
    prefix = set()
    order = []
    for _ in P:
        choices = [v for v, pred in enumerate(P)
                   if v not in prefix and all(u in prefix for u in range(len(P)) if pred >> u & 1)]
        for v in choices:
            _, count = from_tree(T, coefficient, prefix | {v})
            if rank < count:
                prefix.add(v)
                order.append(v)
                break
            rank -= count
        else:
            raise ValueError("rank out of range")
    return order


def literal_lex(P, rank):
    order = []
    alive = list(range(len(P)))
    while alive:
        for v in alive:
            if any(P[v] >> u & 1 for u in alive):
                continue
            tail = [u for u in alive if u != v]
            count = counter.brute(restrict(P, tail))
            if rank < count:
                order.append(v)
                alive = tail
                break
            rank -= count
        else:
            raise ValueError("rank out of range")
    return order


def run():
    powers = lambda D, N: counter.reference(D, N, [1] * len(D))
    rng = Random(94831)
    words = true_counter = labelled = 0
    for n in range(6):
        pairs = [(u, v) for v in range(n) for u in range(v)]
        if n <= 4:
            cases = [[(u, v) for i, (u, v) in enumerate(pairs) if s >> i & 1]
                     for s in range(1 << len(pairs))]
        else:
            cases = [[(u, v) for u, v in pairs if rng.randrange(3) == 0] for _ in range(65)]
        for idx, arcs in enumerate(cases):
            P = counter.closed(n, arcs)
            C = exact_cover(P)
            for trial in range(3):
                sizes = tuple(1 + rng.randrange(3) for _ in P)
                want = direct_word_count(P, sizes)
                assert by_markers(P, sizes, C, powers) == want
                words += 1
                if idx % 7 == trial and (n <= 2 or (len(C) <= 1 and n <= 4)):
                    assert by_markers(P, sizes, C, counter.degenerate_coefficient) == want
                    true_counter += 1
                if sum(sizes) <= 11:
                    children = [counter.closed(m,[(u,v) for v in range(m) for u in range(v)
                                                  if rng.randrange(2)]) for m in sizes]
                    assert brute_node(P,children) == want * prod(map(counter.brute,children))
                    labelled += 1
    trees = queries = 0
    label = 0
    def tree(depth):
        nonlocal label
        if not depth or rng.randrange(3) == 0:
            x = label
            label += 1
            return x
        n = 2 + rng.randrange(2)
        P = counter.closed(n,[(u,v) for v in range(n) for u in range(v) if rng.randrange(2)])
        return P, [tree(depth-1) for _ in P]
    for _ in range(70):
        label = 0
        T = tree(3)
        if label > 12:
            continue
        P = literal_tree(T)
        n, ans = from_tree(T, powers)
        assert n == label == len(P) and ans == counter.brute(P)
        for r in {0, ans//2, ans-1}:
            assert lex(T, P, powers, r) == literal_lex(P,r)
            queries += 1
        trees += 1
    print(f"{words} quotient-word comparisons, {true_counter} exact CoMoM integrations, "
          f"{labelled} literal labelled substitutions, {trees} recursive trees, "
          f"{queries} exact rank queries")


if __name__ == "__main__":
    run()
