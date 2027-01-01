"""Bounded checks of the capped survey before syntax expansion. Run with python3 -B."""
from collections import Counter
from itertools import permutations
from math import perm
from random import Random

from check_archive import c
from check_levels import addresses, directory_price, pack_price, paint_fee
from check_local import visit
from check_prune import masks, scan
from check_rank_scale import scale
from check_shores import literal, paths
from check_twins import intern, transpose
from check_walk_tail import census

bits = int.bit_length


def choose(raw, order, rows, stats):
    n, k, e = len(raw), len(rows), sum(map(len, raw))
    graph = scan(raw, masks(raw, rows))[0]
    f, arcs, walks, degrees = census(graph)
    t = sum(i*j for i, j in degrees)
    h, d = bits(n), c(n)
    assert t == walks <= n**3 and bits(t) <= 3*h and arcs <= f <= e
    width = 1+k*(h+1)+6*h
    cap, _, _, step = directory_price(n, f, h)
    books, directory = [], 0
    for j in range(d):
        code = addresses(order, j+1)
        panel = [[y for y in row if code[x][:-1] == code[y][:-1] and code[x] != code[y]]
                 for x, row in enumerate(graph)]
        work = Counter()
        ids = intern(transpose(transpose(panel, work), work), work)
        books.append([a if panel[x] else None for x, a in enumerate(ids)])
        directory += paint_fee(n, j)*(2*h+1)+(n+f)*step+pack_price(n, sum(map(len, panel)), h)
    assert directory <= cap

    def table(vs, j):
        if j == d:
            assert len(vs) <= 1
            return [min(t, 1)]*(k+1), 1, len(vs)+1
        x, nx, vx = table(vs[:len(vs)//2], j+1)
        y, ny, vy = table(vs[len(vs)//2:], j+1)
        b = len({None, *(books[j][z] for z in vs)})
        assert 1 <= b <= n+1
        out = []
        for a in range(k+1):
            prev = max(a-1, 0)
            power = b**(a if prev else 0)
            product = power*(x[prev]+y[prev])
            assert max(map(bits, (power, product, x[a]+y[a]))) <= width
            out.append(min(t, max(x[a]+y[a], product)))
            stats['products'] += 1
        return out, nx+ny+1, vx+vy+3*len(vs)+4*b+1

    clipped, nodes, visits = table(order, 0)
    exact = visit(graph, order, d, k, Counter())[0]
    assert clipped == [min(t, v) for v in exact]
    assert nodes+1 == 2 << d and nodes <= 4*(n+1)
    # Compare the combined survey allowance with the measured shape.
    port = 2*h+1
    survey = (n+f)*(3*(h+1)+1)+n*(h+2)+n*(3*port+h+2)+f*(3*port+2*h+1)
    rate = ((k+1)*2*(width+1)*(2*width+1)
            +10*(h+bits(k+1)+3+width+1)+12*(width+1))
    setup = (n+1+3*n*d+visits)*(2*h+3)
    setup_cap = (n+1+3*n*h+(7*h+1)*n+20*(n+1))*(2*h+3)
    charge = survey+directory+setup+(nodes*(k+1)+n+1)*rate
    assert charge <= survey+cap+setup_cap+(4*(n+1)*(k+1)+n+1)*rate
    walk = clipped[k] == t
    assert walk == (walks <= exact[k])
    units = n+1+e+(walks if walk else exact[k])
    assert units == n+1+e+min(walks, exact[k]) == n+1+e+clipped[k]
    stats.update(jobs=1, walk=walk, keyed=not walk, ties=walks == exact[k],
                 zero=t == 0, filtered=f < e, entries_checked=k+1)
    return graph, walk, t, exact[k], units


def small(stats):
    rng = Random(182840)
    for n in range(5):
        order = tuple(reversed(range(n)))
        arcs = list(permutations(order, 2))
        for mask in range(1 << len(arcs)):
            graph = [[] for _ in order]
            for i, (x, y) in enumerate(arcs):
                if mask >> i & 1:
                    graph[x].extend([y]*(1+i % 2))
            rows = [[rng.choice((-2, 0, 1, 3)) for _ in order] for _ in range(5)]
            choose(graph, order, rows, stats)


def families(stats):
    # Crossing matching complements, including jobs with nonzero pins.
    for r in range(3, 19):
        n = 2*r
        order = tuple(range(n))
        raw = [[y for y in order if y != x and y != (x+r) % n] for x in order]
        for p in range(3, min(n-2, 7)+1):
            rows = [[1]*n for _ in range(p+2)]
            kept, walk, w, mass, units = choose(raw, order, rows, stats)
            assert kept == raw and walk and w == n*(n-2)**2
            quota = n*(n-2)*r+(n+1)*scale(r, p)
            assert r*quota < (n+1)**(2+p) <= mass and units <= 4*quota
            count = n*(perm(n-2, p)+(n-2)*perm(n-4, p))
            if n <= 8 and p == 3:
                value, pins = literal(kept, order, paths(p), [set(order)]*(p+2), rows)
                assert value == count and all(v*n == count for v in pins)
                stats['literal_pins'] += len(pins)
            stats.update(bypasses=1, dense_injections=count)

    # Complete bipartite blocks with isolates. Width 36 gives an exact tie at p=4.
    for n, p, side in ((64, 3, 32), (128, 4, 35), (128, 4, 36), (128, 4, 37)):
        order = tuple(range(n))
        left, right = order[:side], order[n//2:n//2+side]
        graph = [list(right if x in left else left if x in right else ()) for x in order]
        rows = [[1]*n for _ in range(2+p)]
        kept, walk, w, mass, _ = choose(graph, order, rows, stats)
        assert kept == graph and mass == n*3**(2+p) and w == 2*side**3
        assert walk == (p == 4 and side <= 36)
        assert (w == mass) == (side == 36)
        count = sum(perm(sum(y in kept[z] for z in kept[x]), p) for x, y in permutations(order, 2))
        assert count == 2*side*(side-1)*perm(side, p) > 0
        stats['walk_block_injections' if walk else 'keyed_block_injections'] += count


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    counts = Counter()
    small(counts)
    families(counts)
    print('capped survey', dict(counts))
