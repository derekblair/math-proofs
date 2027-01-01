#!/usr/bin/env python3
"""Exact nice-tree-decomposition minimum jump algorithm and independent tests."""
from collections import defaultdict
from itertools import combinations, permutations
from random import Random


def hasse(n, arcs):
    rel = set(arcs)
    for k in range(n):
        rel |= {(i, j) for i in range(n) for j in range(n)
                if (i, k) in rel and (k, j) in rel}
    assert all((v, v) not in rel for v in range(n))
    return sorted((u, v) for u, v in rel
                  if not any((u, a) in rel and (a, v) in rel for a in range(n)))


def compact(ranks):
    ix = {r: k for k, r in enumerate(sorted(set(ranks)))}
    return tuple(ix[r] for r in ranks)


def keep(table, state, witness):
    if state not in table or witness[0] > table[state][0]:
        table[state] = witness


def align(src, dst, table):
    """Convert a child bag to the parent bag by forgetting then introducing."""
    current = tuple(src)
    for v in sorted(set(src) - set(dst)):
        at = current.index(v)
        ids = [i for i in range(len(current)) if i != at]
        nxt = {}
        for (r, a, b), witness in table.items():
            keep(nxt, (compact([r[i] for i in ids]), tuple(a[i] for i in ids),
                       tuple(b[i] for i in ids)), witness)
        current = tuple(current[i] for i in ids)
        table = nxt
    for v in sorted(set(dst) - set(src)):
        at = sum(u < v for u in current)
        current = current[:at] + (v,) + current[at:]
        nxt = {}
        for (r, a, b), witness in table.items():
            levels = max(r, default=-1) + 1
            aa, bb = a[:at] + (0,) + a[at:], b[:at] + (0,) + b[at:]
            for j in range(2 * levels + 1):
                d = tuple(2 * x + 1 for x in r)
                keep(nxt, (compact(d[:at] + (j,) + d[at:]), aa, bb), witness)
        table = nxt
    assert current == tuple(dst)
    return table


def join(a, b):
    by_order = defaultdict(list)
    for (r, di, do), witness in b.items():
        by_order[r].append((di, do, witness))
    out = {}
    for (r, i, o), (score, chosen) in a.items():
        for ii, oo, (score2, chosen2) in by_order[r]:
            ni = tuple(map(sum, zip(i, ii)))
            no = tuple(map(sum, zip(o, oo)))
            if max(ni + no, default=0) <= 1:
                keep(out, (r, ni, no), (score + score2, chosen | chosen2))
    return out


def edge_step(table, bag, u, v, w):
    x, y = bag.index(u), bag.index(v)
    out = {}
    for (r, i, o), (score, chosen) in table.items():
        if r[x] < r[y]:
            keep(out, (r, i, o), (score, chosen))
        if r[x] == r[y] and i[y] == o[x] == 0:
            ni, no = i[:y] + (1,) + i[y + 1:], o[:x] + (1,) + o[x + 1:]
            keep(out, (r, ni, no), (score + w, chosen | {(u, v)}))
    return out


def decomposition(n, edges, order):
    pos = {u: i for i, u in enumerate(order)}
    bag, child, own = {None: ()}, defaultdict(list), defaultdict(list)
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
        own[min((u, v), key=pos.get)].append((u, v))
    for u in order:
        later = {v for v in adj[u] if pos[u] < pos[v]}
        bag[u] = tuple(sorted(later | {u}))
        parent = min(later, key=pos.get) if later else None
        child[parent].append(u)
        for a, b in combinations(later, 2):
            adj[a].add(b)
            adj[b].add(a)
    return bag, child, own


def optimal(n, weights, order):
    assert sorted(order) == list(range(n)) and all(w >= 0 for w in weights.values())
    bag, child, own = decomposition(n, weights, order)
    tables = {}
    neutral = {((), (), ()): (0, frozenset())}
    for u in [*order, None]:
        dest = bag[u]
        if child[u]:
            tab = None
            for c in child[u]:
                branch = align(bag[c], dest, tables.pop(c))
                tab = branch if tab is None else join(tab, branch)
        else:
            tab = align((), dest, neutral)
        for x, y in own[u]:
            tab = edge_step(tab, dest, x, y, weights[x, y])
        tables[u] = tab
    score, chosen = tables[None][(), (), ()]
    pred = {v for u, v in chosen}
    succ = dict(chosen)
    block = {}
    paths = {}
    for u in range(n):
        if u not in pred:
            v, path = u, []
            while v is not None:
                block[v] = u
                path.append(v)
                v = succ.get(v)
            paths[u] = path
    deps = {u: set() for u in paths}
    for u, v in weights:
        if block[u] != block[v]:
            deps[block[v]].add(block[u])
    placed, witness = set(), []
    while len(placed) < len(paths):
        u = next(x for x in paths if x not in placed and deps[x] <= placed)
        placed.add(u)
        witness.extend(paths[u])
    return score, witness


def brute(n, weights):
    pred = [0] * n
    for u, v in weights:
        pred[v] |= 1 << u
    best = -1
    count = 0

    def go(mask, last, score):
        nonlocal best, count
        if mask.bit_count() == n:
            if score > best:
                best, count = score, 0
            if score == best:
                count += 1
            return
        for u in range(n):
            if not ((1 << u) & mask) and pred[u] & ~mask == 0:
                go(mask | (1 << u), u, score + weights.get((last, u), 0))
    go(0, None, 0)
    return best, count


def height_two_dfvs(n, arcs):
    """Six-cycle per loopless input arc, edge directions min to max."""
    edges = {(2*v, 2*v+1) for v in range(n)}
    for i, (u, v) in enumerate(arcs):
        a, b, c, d = range(2*n+4*i, 2*n+4*i+4)
        edges.update([(2*u, 2*v+1), (2*u, c), (a, c), (a, d), (b, d), (b, 2*v+1)])
    return 2*n+4*len(arcs), {e: 1 for e in edges}


def max_acyclic(n, arcs):
    for k in range(n, -1, -1):
        for ss in combinations(range(n), k):
            s = set(ss)
            while s:
                ready = {v for v in s if not any(b == v and a in s for a, b in arcs)}
                if not ready:
                    break
                s -= ready
            if not s:
                return k
    raise AssertionError


def check(n, weights, order):
    score, extension = optimal(n, weights, order)
    p = {u: i for i, u in enumerate(extension)}
    assert len(extension) == len(p) == n
    assert all(p[u] < p[v] for u, v in weights)
    assert score == sum(weights.get(e, 0) for e in zip(extension, extension[1:]))
    assert score == brute(n, weights)[0]
    return score


def main():
    rng = Random(1690344)
    ordinary = 0
    for n in range(6):
        possible = list(combinations(range(n), 2))
        for mask in range(1 << len(possible)):
            e = hasse(n, [p for i, p in enumerate(possible) if mask >> i & 1])
            order = list(range(n))
            rng.shuffle(order)
            w = {a: rng.choice((0,1,2,1<<99)) for a in e}
            check(n, w, order)
            check(n, dict.fromkeys(e, 1), order[::-1])
            ordinary += 2
    for _ in range(80):
        n = rng.randrange(6,9)
        labels = list(range(n))
        rng.shuffle(labels)
        e = hasse(n, [(labels[u], labels[v]) for u, v in combinations(range(n), 2)
                     if rng.random() < 0.32])
        order = list(range(n))
        rng.shuffle(order)
        check(n, {a: rng.randrange(12) for a in e}, order)
        ordinary += 1
    gadgets = 0
    for n in range(4):
        ar = [(u,v) for u in range(n) for v in range(n) if u != v]
        for mask in range(1 << len(ar)):
            arcs = [e for i, e in enumerate(ar) if mask >> i & 1]
            m, w = height_two_dfvs(n, arcs)
            order = [*range(2*n,m),*range(2*n)]
            value, extension = optimal(m, w, order)
            assert value == 2 * len(arcs) + max_acyclic(n, arcs)
            assert value == sum(w.get(e,0) for e in zip(extension, extension[1:]))
            gadgets += 1
    pair_count = 0
    for n in range(5):
        possible = list(combinations(range(n), 2))
        for mask in range(1 << len(possible)):
            q = hasse(n, [p for i, p in enumerate(possible) if mask >> i & 1])
            lift = {(2*u, 2*v+1): 1 for u,v in [*q, *((v,v) for v in range(n))]}
            assert brute(2*n, lift) == (n, brute(n, dict.fromkeys(q,0))[1])
            pair_count += 1
    print(f'{ordinary} weighted/unweighted DP-to-literal checks; {gadgets} height-two gadget checks; {pair_count} literal pair-lift count checks')


if __name__ == '__main__':
    main()
