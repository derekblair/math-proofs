"""Seven endpoint masks on a separator of arbitrary size. Run with python3 -B.

Check each signed call by literal injections and merge the biased words.
On the larger graphs measure all seven coefficients without enumerating pins.
"""
from collections import Counter
from itertools import permutations, product
from math import prod
from random import Random

from check_component import census, components
from check_islands import stairs
from check_joint import literal
from check_joint_split import merge
from check_peel import hosts, ranks
from check_sides import measure
from check_tickets import panel
from check_trace import degree

L, R, S = range(3)
# (graph, allowed source colours, allowed sink colours)
BOXES = ((S, {S}, {S}), (L, {S}, {L}), (R, {S}, {R}),
         (S, {L}, {R}), (L, {L}, {L, S}),
         (S, {R}, {L}), (R, {R}, {R, S}))


def closed(raw, colour):
    return all(S in (colour[x], colour[y]) or colour[x] == colour[y]
               for x, row in enumerate(raw) for y in row)


def graphs(raw, colour):
    sides = [[[y for y in row if colour[x] != b and colour[y] != b]
              for x, row in enumerate(raw)] for b in (R, L)]
    star = [[y for y in row if S in (colour[x], colour[y])]
            for x, row in enumerate(raw)]
    return (*sides, star)


def calls(raw, colour, weights):
    bank = graphs(raw, colour)
    for g, sources, sinks in BOXES:
        rows = [[v if a in keep else 0 for a, v in zip(colour, row, strict=True)]
                for keep, row in ((sources, weights[0]), (sinks, weights[1]))]
        yield bank[g], rows+weights[2:]


def premium(raw, colour, leaves):
    """Count each occurrence independently, including repetitions and internal arcs."""
    assert closed(raw, colour)
    n, e = len(raw), sum(map(len, raw))
    a = sum(S in (colour[x], colour[y]) for x, row in enumerate(raw) for y in row)
    c = sum(colour[x] == colour[y] == S for x, row in enumerate(raw) for y in row)
    extra = 6*(n+1)+e+3*a+2*c
    assert sum(n+1+sum(map(len, g)) for g, _ in leaves) == n+1+e+extra
    return extra


def masked(graph, order, rows):
    """Enumerate only the distinct common middles of a live endpoint pair."""
    total, pins = 0, Counter()
    for x in order:
        if not rows[0][x]:
            continue
        for y in order:
            if x == y or not rows[1][y]:
                continue
            options = [z for z in order if z != x and z != y
                       and z in graph[x] and y in graph[z]]
            for middle in permutations(options, len(rows)-2):
                assignment = (x, y, *middle)
                value = prod(row[z] for row, z in zip(rows, assignment, strict=True))
                total += value
                for pin in enumerate(assignment):
                    pins[pin] += value
    return total, pins


def profiles(raw, order, weights, labels, stats):
    n, k = len(raw), len(weights)
    bound = max([1]+[abs(x) for row in weights for x in row])
    radius = (n*bound)**k
    b = radius.bit_length()
    total, expected = literal(raw, order, weights)
    stats.update(hosts=1, repeated=any(len(set(row)) < len(row) for row in raw))
    for colour in labels:
        stats['labels'] += 1
        if not closed(raw, colour):
            continue
        leaves = list(calls(raw, colour, weights))
        premium(raw, colour, leaves)
        answers = [masked(g, order, rows) for g, rows in leaves]
        assert sum(x for x, _ in answers) == total
        stats.update(closed=1, large=colour.count(S) >= k-2,
                     live=L in colour and R in colour, calls=len(answers))
        for pin in product(range(k), range(n)):
            terms = [a[pin] for _, a in answers]
            ss, sl, sr, lr, li, rl, ri = terms
            # Partition first by source. At an ordinary source
            # combine the two allowed target sets in its branch.
            sa = merge(b, sl, sr)
            sh = merge(b, ss, sa)
            left, right = merge(b, li, lr), merge(b, ri, rl)
            away = merge(b, left, right)
            acc = merge(b, sh, away)
            assert max(map(abs, (sa, sh, left, right, away, acc))) <= radius
            assert acc == expected[pin]
            stats['pins'] += 1
            stats['negative'] += acc < 0
            stats['cancel'] += bool(any(terms) and not acc)
            stats['cross'] += bool(terms[3] or terms[5])
            stats['shared'] += bool(terms[0])


def discovery(raw):
    n = len(raw)
    hubs = {x for x, row in enumerate(raw) if len(set(row)) == n-1}
    erased = [[y for y in row if y not in hubs] if x not in hubs else []
              for x, row in enumerate(raw)]
    name = components(erased, Counter())
    tickets, arcs = census(erased, name)
    result = tuple(S if x in hubs else int(tickets[a] > 6*arcs[a])
                   for x, a in enumerate(name))
    assert closed(raw, result)
    return result


def clique(raw, colour):
    star = graphs(raw, colour)[S]
    hubs = {i for i, a in enumerate(colour) if a == S}
    for i, row in enumerate(star):
        assert set(row) == (set(range(len(raw)))-{i} if i in hubs else hubs)
    left, right = panel(star, True)[2:]
    assert len(set(left)) == len(set(right)) <= 2
    return len(set(left))


def exhaustive(stats):
    rng = Random(182911)
    for limit, symmetric in ((4, False), (5, True)):
        for raw in hosts(limit, symmetric, rng):
            n = len(raw)
            order = rng.sample(range(n), n)
            weights = [[rng.choice((-2, 0, 1, 3)) for _ in raw] for _ in range(4)]
            automatic = discovery(raw)
            if symmetric:
                stats['clique'] += 1
                stats['tight'] += clique(raw, automatic) == 2
            profiles(raw, order, weights, product((L, R, S), repeat=n), stats)
    assert stats['labels'] > stats['closed'] > stats['large'] > 0
    assert stats['negative'] and stats['cancel'] and stats['cross'] and stats['tight']


def signed(stats):
    rng = Random(182912)
    for p, size, trial in product(range(5), range(5), range(4)):
        n = 8
        order = rng.sample(range(n), n)
        colour = [S if x < size else x % 2 for x in range(n)]
        raw = [[] for _ in colour]
        for x in range(n):
            for y in range(x):
                if colour[x] != colour[y] and S not in (colour[x], colour[y]):
                    continue
                if trial == 0 or rng.randrange(4):
                    raw[x].extend([y]*rng.randint(1, 3))
                    if trial % 2 == 0 or rng.randrange(2):
                        raw[y].extend([x]*rng.randint(1, 3))
        for row in raw:
            rng.shuffle(row)
        weights = [[rng.choice((-2, -1, 0, 1, 3)) for _ in raw] for _ in range(p+2)]
        if not trial:
            weights = [[1]*n]*len(weights)
        profiles(raw, order, weights, [colour], stats)
        stats['directed'] += any(x not in raw[y] for x, row in enumerate(raw) for y in row)
    assert stats['cross'] and stats['shared'] and stats['cancel'] and stats['directed']


def failures():
    for a, b in product((L, R, S), repeat=2):
        assert sum(a in xs and b in ys for _, xs, ys in BOXES) == 1
    # Three middles on the left reach a right endpoint across an illegal cut.
    raw = [[1, 2, 3], [4], [4], [4], []]
    colour = (L, L, L, L, R)
    weights = [[1]*5]*5
    assert not closed(raw, colour)
    assert literal(raw, range(5), weights)[0] == 6
    assert sum(literal(g, range(5), rows)[0] for g, rows in calls(raw, colour, weights)) == 0
    # All three middles may belong to S. Dropping the L,R star would lose six.
    colour = (L, S, S, S, R)
    assert closed(raw, colour)
    assert [literal(g, range(5), rows)[0] for g, rows in calls(raw, colour, weights)] == [
        0, 0, 0, 6, 0, 0, 0]


def obstruction(r, t):
    s, n = 4*t, 16*r*t
    half = n//2
    part = [x//(s//2) % 2 if x < n//4 else 2 for x in range(half)]
    raw = [[y for y in range(half) if x//s % r == y//s % r and part[x] != part[y]]
           for x in range(half)]
    for start in range(half, n, 2*s):
        raw.extend([start+y for y in row] for row in stairs(s))
    for u in (0, 1):
        for x, row in enumerate(raw):
            if x != u and x not in raw[u]:
                raw[u].append(x)
                row.append(u)
    order = [x for j in (0, 2, 1, 3) for x in range(j*n//4, (j+1)*n//4)]
    return raw, order


def compare(raw, order, colour, stats):
    n = len(raw)
    weights = [[1]*n]*5
    assert clique(raw, colour) == 2

    def units(graph, rows):
        counts = measure(graph, order, rows, stats, False)[0]
        return n+1+sum(map(len, graph))+min(counts)

    old = units(raw, weights)
    proposal = []
    leaves = list(calls(raw, colour, weights))
    extra = premium(raw, colour, leaves)
    for (g, _, _), (graph, rows) in zip(BOXES, leaves, strict=True):
        amount = units(graph, rows)
        if g == S:
            assert amount <= 5*(n+1)+sum(map(len, graph))
        proposal.append(amount)
    new = sum(proposal)
    base = n+1+sum(map(len, raw))
    scores = sum(q-(n+1+sum(map(len, g))) for q, (g, _) in zip(proposal, leaves, strict=True))
    assert (new < old) == (extra+scores < old-base)
    assert base <= min(old, new)
    stats.update(hosts=1, vertices=n, recovered=R in colour, before=old,
                 seven=new, lower=new < old, minimum=min(old, new))
    print(n, old, new, proposal)
    return new < old


def universal(stats):
    for r, t in product((2, 4), (2, 4, 8)):
        raw, order = obstruction(r, t)
        n = len(raw)
        colour = discovery(raw)
        assert colour == (S, S)+(L,)*(n//2-2)+((R if t >= 4 else L),)*(n//2)
        if t >= 4:
            left, right, _ = graphs(raw, colour)
            assert max(ranks(right, order)) <= 3
            assert max(len({frozenset(left[y]) for y in row}) for row in left[2:]) <= 4
            assert all(len(set(names)) <= 3*r+2 for names in panel(left, True)[2:])
        assert not compare(raw, order, colour, stats)


def multipartite(stats):
    # Universal clique, matching of 4m edges, complete ten-partite with
    # m vertices per part. Interleave the ten parts in the given order.
    for h, m in product((2, 3, 4), (2, 4, 6, 8, 10)):
        cut, n = h+8*m, h+18*m

        def adjacent(x, y):
            if min(x, y) < h:
                return x != y
            if min(x, y) < cut:
                return (x-h)//2 == (y-h)//2 and x != y
            return x % 10 != y % 10

        raw = [[y for y in range(n) if adjacent(x, y)] for x in range(n)]
        colour = discovery(raw)
        assert colour == (S,)*h+(L,)*(8*m)+(R,)*(10*m)
        assert compare(raw, range(n), colour, stats) == (m >= 4)


def scales(stats):
    factor = (6*(2**3-1)+1)**degree(5)
    assert factor == 43**14
    for power in range(40, 65):
        r = 1 << power
        n = 32*r**4
        height = (n-1).bit_length()
        assert 2**height == n
        floor = 7*n*r**3
        actual = floor+n+2*(n-1-12*r**3)+2*(n-2-12*r**3)
        assert floor <= actual <= 8*n*r**3
        extra = 3*4*(n+1)+2*(3*r+2)**2*(n+1)+2*2**height*factor
        for e in (floor, actual):
            assert 7*(n+1+e)+extra <= 8*e < 16*n*r**5
            stats['checks'] += 1
        stats['powers'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    failures()
    for test in (scales, universal, multipartite, signed, exhaustive):
        counts = Counter()
        test(counts)
        print(test.__name__, dict(counts))
