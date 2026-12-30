"""Equal numerical tests can leave both answers to a width question.

Enumerate the actual incidence graph, retained vertices, all clique cuts
and exact widths on small pairs. On large pairs check only the formulas
for the code size, retained count and guard, without building the graph.
"""

from collections import Counter
from itertools import product

from jump_district_replay import shrink
from jump_growth_replay import lift, order_size, symmetric
from jump_pairs_replay import omitted
from jump_width_incidence_replay import incidence


def parameters(i, m):
    assert i >= 2 and m >= i+2
    s = i+m+1
    edges = i*m+i
    return s+s*s, s+2*edges, i+2+order_size(s+s*s, s*s+2*edges)


def pair(i, m):
    # The last vertex is isolated in each preceding prefix.
    r = i+m
    base = frozenset(product(range(i), range(i, r)))
    positive = base | {(x, r) for x in range(i)}
    negative = (base - {(0, r-1)}) | {(x, r) for x in range(i, i+i+1)}
    assert len(positive) == len(negative)
    return positive, negative


def check(i, m, edges, answer, counts):
    s = i+m+1
    assert all(0 <= x < y < s for x, y in edges)
    left = set(range(i))
    if not answer:
        left.add(s-1)
    assert all((x in left) != (y in left) for x, y in edges)
    # Orient all edges from the left class. Either orientation has
    # the same symmetric incidence matrix.
    old = frozenset((x, y) for x, y in edges if y < s-1)
    assert lift(s, old)[0] == i
    actual, size = lift(s, edges)
    assert actual == i+int(not answer)
    n, a, code = parameters(i, m)
    rows = incidence(s, symmetric(edges))
    assert len(rows) == n and size+i+2 == code
    ns = [{y for y in range(n) if mask >> y & 1} for mask in rows]
    live = set(range(n)) - omitted(ns, i)
    assert live == set(range(s)) | {x for x in range(s, n) if len(ns[x]) == 2}
    assert len(live) == a
    cuts = [set()] + [{v} for v in range(n)] + [
        {v, w} for v in range(s) for w in ns[v]]
    # A height-two incidence graph has no larger clique. Test all
    # remaining retained names, including surviving edge vertices.
    for cut in cuts:
        todo = [min(live-cut)]
        seen = set(todo)
        while todo:
            x = todo.pop()
            more = ns[x] - cut - seen
            seen.update(more)
            todo.extend(more)
        if not live-cut <= seen:
            # At i=2 the endpoint of the missing edge has degree one
            # in the source. Its remaining neighbour separates it.
            assert i == 2 and not answer and 1 in cut
            counts['separating cuts'] += 1
    counts['cuts'] += len(cuts)
    counts['retained'] += len(live)
    counts['widths'] += 2
    return n, len(live), size+i+2


def residual(k, i, n, a):
    guard = shrink((n+2)**(k+3), a+2, i+1)
    external = i > k+2 and a+2 > (i+6)**(k+3) and not guard
    assert external == (i >= k+3 and a+2 > (i+6)**(k+3)
                        and (a+2)**(i+1) > (n+2)**(k+3))
    return external


def run():
    small = Counter()
    for i in range(3, 6):
        for m in range(i+2, i+5):
            yes, no = pair(i, m)
            y = check(i, m, yes, True, small)
            z = check(i, m, no, False, small)
            assert y == z
            small['pairs'] += 1
    print('explicit incidence pairs', dict(sorted(small.items())))
    control = Counter()
    check(2, 4, pair(2, 4)[1], False, control)
    assert control['separating cuts']
    print('excluded width two', dict(sorted(control.items())))
    stats = Counter()
    for k in range(9):
        for i in range(2, 3*k+20):
            # Find the first m with the strict alphabet inequality.
            unit = 2*i+1
            bound = (i+6)**(k+3)
            first = (bound-3*i-3)//unit+1
            assert parameters(i, first-1)[1]+2 <= bound < parameters(i, first)[1]+2
            for m in (i+2, first-1, first, bound, bound**2):
                n, a, _ = parameters(i, m)
                call = residual(k, i, n, a)
                stats['arithmetic pairs'] += 1
                stats['external pairs'] += int(call)
                if i >= 2*k+6 and m >= first:
                    assert call
                    stats['guaranteed pairs'] += 1
                if m < first or i < k+3:
                    assert not call
                if m >= first and i >= k+3 and not call:
                    stats['power only'] += 1
    assert stats['guaranteed pairs'] and stats['power only']
    print('arithmetic only', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    run()
