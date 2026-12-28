"""Guard exact component search by a budget on directed order profiles.

Compare both branches against literal palette search through four vertices
and literal two-colour recognition through five. Larger lower bounds use
an induced four-vertex path and separate three-colour witnesses.
"""

from collections import Counter
from itertools import permutations
from random import Random

from jump_assembly_replay import groups, least, target
from jump_band_replay import layered, sweep
from jump_expression_search_replay import clean, interpret
from jump_profiles_replay import covers, directed_rows, inflate, orders, quotient, rename, shortest


def induced(names, edges):
    return frozenset((i, j) for i, x in enumerate(names) for j, y in enumerate(names)
                     if (x, y) in edges)


def path(n, g):
    adj = [{y for y in range(n) if (x, y) in g or (y, x) in g} for x in range(n)]
    for b, c in g:
        assert adj[b].isdisjoint(adj[c])   # Hasse triangles are impossible.
        for a in adj[b]-{c}:
            for d in adj[c]-{b}:
                if d not in adj[a]:
                    return a, b, c, d
    return None


def assemble(blocks, directed):
    palette = 1
    tape = []
    for names, (labels, roots, _, edges) in blocks:
        k, local = least(len(roots), directed, target(edges, directed))
        palette = max(k, palette)
        tape.extend((op, c, names[j] if op == 1 else j)
                    for op, c, j in inflate(labels, local))
    tape.append((0, 0, 0))
    tape.extend([(2, 0, 0)]*len(blocks))
    return palette, tuple(tape)


def read(tape, n, k, directed, graph):
    assert clean(tape)
    colours, edges = interpret(tape, n, k, directed)
    assert -1 not in colours and edges == graph


def ceiling(r):
    return (r+2)**r * 2**((r+1)**2)


def allowed(n, peak, cap, degree):
    budget = ceiling(cap)*(n+1)**degree
    left = budget
    for _ in range(peak):
        left //= peak+2
    for _ in range((peak+1)**2):
        left //= 2
    assert (left >= 1) == (ceiling(peak) <= budget)
    if degree == 0:
        assert (left >= 1) == (peak <= cap)
    return left >= 1


def check(n, rel, cap, stats, witness=None, degree=0):
    assert cap >= 4
    g = covers(n, rel)
    blocks = [(names, quotient(len(names), induced(names, rel), Counter()))
              for names in groups(n, g)]
    peak = max((len(q[1]) for _, q in blocks), default=0)
    labels, roots, _, h = quotient(n, rel, Counter())
    band = max((abs(x-y) for x, y in h), default=0)
    p = path(n, g)
    if p is None:
        assert peak <= 4
        for names, _ in blocks:
            rows = directed_rows(len(names), induced(names, g))
            assert len({tuple(a or b for a, b in zip(f, t)) for f, t in rows}) <= 2
    else:
        assert target(induced(p, g), False) == target(frozenset([(0, 1), (1, 2), (2, 3)]), False)
        for directed in (False, True):
            assert shortest(4, 2, directed, target(induced(p, g), directed)) is None
    stats['orders'] += 1
    stats['induced paths'] += p is not None
    stats['largest'] = max(n, stats['largest'])
    stats['at cap'] += peak == cap

    exact_search = allowed(n, peak, cap, degree)
    stats['above cap accepted'] += exact_search and peak > cap
    if not exact_search:
        assert p is not None
        b, reduced, _ = sweep(len(roots), h)
        assert b == band
        fallback = b+2, inflate(labels, reduced)
        stats['fallback'] += 1
    else:
        stats['assembly'] += 1
    result = []
    for directed in (False, True):
        graph = target(g, directed)
        k, tape = assemble(blocks, directed) if exact_search else fallback
        read(tape, n, k, directed, graph)
        result.append(k)
        stats['readings'] += 1
        if n <= 4 or (n == 5 and cap > 4):
            exact, _ = least(n, directed, graph)
            cutoff = min(3, exact)
            stats['full minima'] += 1
        elif witness is not None:
            assert p is not None
            read(witness, n, 3, directed, graph)
            exact = cutoff = 3
            stats['three-colour witnesses'] += 1
        elif n == 5:
            # The one-colour case is exactly the edgeless graph.
            cutoff = 1 if not g else 2 if shortest(n, 2, directed, graph) else 3
            exact = cutoff if cutoff < 3 else None
            stats['capped minima'] += 1
        else:
            # The only larger path-free controls are disjoint edges.
            assert p is None and g and all(sum(x in e for e in g) <= 1 for x in range(n))
            exact = cutoff = 2
        assert min(k, 3) == cutoff
        assert not p or cutoff == 3
        if exact_search or band <= 1:
            # An emitted 3-colour tape certifies the upper bound when
            # the independent two-colour search only gave a lower bound.
            assert k == (exact if exact is not None else cutoff)
            stats['exact by branch or band'] += 1
        if exact is not None:
            assert exact <= k
            stats['known strict excess'] += k > exact
    stats['path-free directed excess'] += p is None and result[1] > result[0]
    return tuple(result)


def layers(ids, cap, stats, degree=0):
    # Independently introduce the layers in increasing order, even if
    # first appearances make the band sweep use more than three colours.
    r = max(ids)+1
    assert r >= 4 and set(ids) == set(range(r))
    _, local, _ = sweep(r, frozenset((i, i+1) for i in range(r-1)))
    return check(len(ids), layered(ids), cap, stats, inflate(ids, local), degree)


def controls(stats):
    rng = Random(75196)
    for n in (5, 6, 12, 32, 64):
        assert layers(list(range(n)), 4, stats) == (3, 3)
        assert layers([0, *range(2, n), 1], 4, stats) == (n+1, n+1)
        for _ in range(3):
            names = list(range(n))
            rng.shuffle(names)
            layers(names, 4, stats)
    for n in (3, 8, 32):
        assert check(2*n, frozenset((i, n+i) for i in range(n)), 4, stats) == (2, 2)
    for cap in (5, 6):
        assert layers([0, 2, 3, 4, 1], cap, stats) == (3, 3)
        ids = [0, 2, 3, 4, 1]*4
        assert layers(ids, cap, stats) == (3, 3)
        assert layers([0, *range(2, cap+1), 1], cap, stats) == (cap+2, cap+2)
    # A positive degree permits exact synthesis on some larger quotients.
    for copies, degree in ((1, 6), (4, 4)):
        ids = [0, 2, 3, 4, 1]*copies
        assert layers(ids, 4, stats, degree-1) == (6, 6)
        assert layers(ids, 4, stats, degree) == (3, 3)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    small = Counter()
    for n in range(6):
        for rel in {rename(r, p) for r in orders(n) for p in permutations(range(n))}:
            check(n, rel, 4, small)
    assert small['orders'] == 4474 and small['full minima'] == 486
    assert small['path-free directed excess'] and small['at cap'] and small['fallback']
    print('labelled', dict(sorted(small.items())))
    big = Counter()
    controls(big)
    assert big['orders'] == 38 and big['known strict excess'] and big['above cap accepted'] == 2
    print('controls', dict(sorted(big.items())))
