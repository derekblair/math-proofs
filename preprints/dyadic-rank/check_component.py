"""Compare weak-component ticket densities with the unsplit writer.

Run with python3 -B and assertions enabled. Use undirected flood fill to
check all names. Compute the five counts from scratch on each distinct
padded restriction. The large staircase examples use integer arithmetic.
"""
from collections import Counter
from itertools import product
from random import Random

from check_islands import separate, stairs
from check_joint import literal
from check_peel import colour, hosts, pins
from check_rank_scale import scale
from check_sides import measure
from check_tickets import panel
from check_twins import augment


def components(raw, stats):
    n = len(raw)
    name = list(range(n))
    buckets = [[x] for x in name]
    moves = [0]*n
    arcs = joins = 0
    for x, row in enumerate(raw):
        for y in row:
            arcs += 1
            a, b = name[x], name[y]
            if a == b:
                continue
            if len(buckets[a]) > len(buckets[b]):
                a, b = b, a
            joins += 1
            buckets[b] = buckets[a]+buckets[b]
            for z in buckets[a]:
                assert name[z] == a
                name[z] = b
                moves[z] += 1
                assert 1 << moves[z] <= len(buckets[b]) <= n
            buckets[a] = []
    assert arcs == sum(map(len, raw)) and joins == n-len(set(name))
    assert n+sum(moves) <= n*n.bit_length()

    # Compare partitions irrespective of the choice of representative.
    _, out, inc = augment(raw, [False]*n)
    unseen = set(range(n))
    while unseen:
        todo = [next(iter(unseen))]
        found = set()
        while todo:
            x = todo.pop()
            if x not in found:
                found.add(x)
                todo.extend(out[x] | inc[x])
        a = name[x]
        assert a in found <= unseen and found == set(buckets[a])
        assert len(found) == len(buckets[a]) and all(name[y] == a for y in found)
        unseen.difference_update(found)
    stats.update(hosts=1, arcs=arcs, joins=joins, components=n-joins,
                 moves=sum(moves), repeated_moves=max(moves, default=0) >= 2)
    return name


def census(raw, name):
    _, out, inc = augment(raw, [False]*len(raw))
    left, right = panel(raw, True)[2:]
    tickets, arcs = Counter(), Counter()
    for a, xs, ys in zip(name, inc, out, strict=True):
        l = len({left[x] for x in xs})
        r = len({right[y] for y in ys})
        tickets[a] += l*r+len(xs)*r+len(ys)*l
        arcs[a] += len(ys)
    assert all(tickets[a] <= 3*len(raw)*arcs[a] for a in tickets)
    return tickets, arcs


def check(raw, order, weights, stats, exhaustive=False):
    n, e = len(raw), sum(map(len, raw))
    name = components(raw, stats)
    tickets, arcs = census(raw, name)
    E = sum(arcs.values())
    assert E == sum(len(set(row)) for row in raw) <= e
    cache = {}

    def counts(graph):
        active = tuple(x for x, row in enumerate(graph) if row)
        if active not in cache:
            nums, kept, _ = measure(graph, order, weights, stats, False)
            assert nums[0] == sum(tickets[a] for a in {name[x] for x in active})
            cache[active] = nums
            stats.update(measurements=1, pruned=kept != graph)
        return cache[active]

    original = counts(raw)
    base = n+1+e+min(original)
    assert sum(tickets.values()) == original[0]
    stats.update(repeated=e > E, tickets=original[0], distinct=E)

    # Scan the entire trial range, retaining the first winner on ties.
    best, winner = base, -1
    trials = []
    for j in range(n.bit_length()+1):
        limit = 3 << j
        f = tuple(tickets[a] > limit*arcs[a] for a in name)
        left, right = separate(raw, f)
        L, R = counts(left), counts(right)
        assert L[0] <= limit*sum(len(set(row)) for row in left)
        assert L[0]+R[0] == original[0] and L[3]+R[3] == original[3]
        both = any(left) and any(right)
        split = 2*(n+1)+e+min(L)+min(R)
        z = split if both else base
        assert z <= split
        stats.update(trials=1, live=both, strict=z < base, live_ties=both and z == base)
        if z < best:
            best, winner = z, j
        trials.append((z, j, f, R))
    assert not any(trials[-1][2])
    assert (best, winner) == min([(base, -1)]+[(z, j) for z, j, _, _ in trials])
    assert best <= base
    stats.update(wins=winner >= 0, later=winner > 0,
                 tied_wins=best < base and sum(z == best for z, *_ in trials) > 1)

    # Enumerate vertex colourings on the small inputs to test closure.
    if exhaustive:
        witnesses = product((False, True), repeat=n)
    elif len(tickets) <= 3:
        index = {a: i for i, a in enumerate(tickets)}
        witnesses = (tuple(bits[index[a]] for a in name)
                     for bits in product((False, True), repeat=len(tickets)))
    else:
        witnesses = {f for _, _, f, _ in trials} | {(True,)*n}
    for g in witnesses:
        halves = separate(raw, g)
        stats['colourings'] += 1
        assert (halves is not None) == all(g[x] == g[a] for x, a in enumerate(name))
        if halves is None:
            continue
        T = counts(halves[1])
        stats['closed'] += 1
        for z, j, f, R in trials:
            limit = 3 << j
            if any(not g[a] and tickets[a] > limit*arcs[a] for a in tickets):
                continue
            assert all(not f[x] or g[x] for x in range(n))
            assert all(x <= y for x, y in zip(R, T, strict=True))
            assert best <= z <= 2*(n+1)+e+limit*E+min(T)
            stats.update(bounds=1, different=f != g, smaller=min(R) < min(T))
    return base, best, winner, trials[winner][2] if winner >= 0 else None


def grid(stats):
    rng = Random(182890)
    for limit, symmetric in ((4, False), (5, True)):
        for raw in hosts(limit, symmetric, rng):
            n = len(raw)
            order = rng.sample(range(n), n)
            weights = [[rng.choice((-2, 0, 1, 3)) for _ in order] for _ in range(rng.randint(3, 5))]
            check(raw, order, weights, stats, exhaustive=True)
    assert stats['repeated_moves'] and stats['smaller']


def examples(stats):
    # A clique and a path. Ten extra isolates make a positive tie.
    for m in (0, 10):
        raw = [[y for y in range(5) if x != y] for x in range(5)]
        raw.extend([[6], [5, 7], [6, 8], [7]] + [[] for _ in range(m)])
        order = tuple(range(len(raw)))
        weights = [[-1 if x < 5 else 1 for x in order]]+[[1]*len(raw)]*2
        base, best, j, f = check(raw, order, weights, stats)
        assert (base-best, j) == ((0, -1) if m else (15, 0))
        if not m:
            signed = Counter()
            pins(raw, f, order, weights, literal, signed)
            stats.update(pins=signed['pins'], negative=signed['negative'])
    assert stats['live_ties'] and stats['negative']


def directed(stats):
    # Three weak components. Include repeated and one-way arcs in two of them.
    rng = Random(182891)
    for _ in range(160):
        sizes = [rng.randint(6, 15), rng.randint(4, 11), rng.randint(2, 7)]
        triple = rng.randrange(2)
        n = sum(sizes)
        order = rng.sample(range(n), n)
        raw = [[] for _ in order]
        start = 0
        for i, size in enumerate(sizes):
            group = range(start, start+size)
            for x in group:
                for y in group:
                    if i == 0:
                        keep = x % 3 != y % 3 if triple else x != y
                    else:
                        keep = x != y and (y == x+1 or (x != y+1 and rng.randrange(2)))
                    if keep:
                        raw[x].extend([y]*rng.randint(1, 3))
                rng.shuffle(raw[x])
            start += size
        weights = [[rng.choice((-2, 0, 1, 3)) for x in order] for _ in range(rng.randint(3, 5))]
        check(raw, order, weights, stats)
    assert stats['closed'] == 8*stats['hosts'] and stats['wins'] and stats['later']


def swapped(stats):
    for r, t in product((2, 4), (2, 4, 8)):
        s, n = 4*t, 16*r*t
        raw = [list(range((x//s ^ r)*s, (1+(x//s ^ r))*s)) for x in range(n//2)]
        for start in range(n//2, n, 2*s):
            raw.extend([start+y for y in row] for row in stairs(s))
        order = tuple(x for j in (0, 2, 1, 3) for x in range(j*n//4, (j+1)*n//4))
        weights = [[1]*n]*5
        for triple in (False, True):
            if triple:
                for x in range(n//4):
                    a = (x//(s//2) ^ 1)*(s//2)
                    raw[x].extend(range(a, a+s//2))
                assert all(colour(raw))
            base, best, j, f = check(raw, order, weights, stats)
            if (r, t) == (2, 8):
                assert (base-best, j) == ((8142, 1) if triple else (1638, 0))
                assert f == (False,)*(n//2)+(True,)*(n//2)
            else:
                assert base == best and j == -1
    assert stats['tied_wins'] and stats['later']


def arithmetic(stats):
    # Use component totals in the three-part family without allocating it.
    for power in range(3, 51):
        r = 1 << power
        s = 8*r**3
        n, t, e = 4*r*s, s//4, 4*r*s*(7*r**3+1)
        i, a = 8*s+10*s*s, 5*s*s//2
        j, b = 72*t*(t+1)*(2*t+1)//6, 16*t*(t+1)
        assert r*(a+b) == e and 3*a < i <= 6*a and 6*b < j
        quota = e*r+(n+1)*scale(r, 3)
        for z in (2, 6):
            bound = 2*(n+1)+e+6*e+n//2*(1+(z+1)**14)
            stats.update(bounds=1, paid=bound <= e*r)
            if power >= 23:
                assert bound <= e*r < quota
                assert r*quota <= 8*n*r**5 < n*(2*r+1)**5 <= 3**14*n*r**5 < n*r**6
                stats['gaps'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for test in (grid, directed, examples, swapped, arithmetic):
        totals = Counter()
        test(totals)
        print(test.__name__, dict(totals))
