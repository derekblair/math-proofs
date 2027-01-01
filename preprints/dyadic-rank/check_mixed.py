"""Check the mixed diagonal on loopless hosts with symmetric support."""
from collections import Counter
from itertools import combinations, product

from check_joint import literal
from check_prune import masks, scan, verify
from check_rank_scale import scale
from check_twins import TwinSchedule, augment, automatic, compare
from check_walk_tail import census


def mixed(graph, stats):
    n = len(graph)
    h = n.bit_length()
    closed, cols = automatic(augment(graph, [True]*n), Counter())
    assert closed == cols
    flags, fee = [], 0
    for x, row in enumerate(graph):
        label = closed[x]
        fee += h+h+1
        found = False
        for y in row:
            assert y != x and x in graph[y]
            found |= label == closed[y]
            fee += h + (h+h+1) + h + 3
        flags.append(found)
        fee += 1+h+1 + 1
    e = sum(map(len, graph))
    assert fee == n*(3*h+4) + e*(4*h+4)
    data = augment(graph, flags)
    left, right = automatic(data, Counter())
    assert left == right
    stats.update(hosts=1, raw=e, marks=sum(flags), mark_fee=fee)
    return flags, left, data


def exhaustive():
    """Check retention of each attainable equality, even with asymmetric repeats."""
    stats = Counter()
    for n in range(6):
        edges = list(combinations(range(n), 2))
        for key in range(1 << len(edges)):
            graph = [[] for _ in range(n)]
            for k, (x, y) in enumerate(reversed(edges)):
                if key >> k & 1:
                    graph[x].extend([y]*(1+k % 2))
                    graph[y].append(x)
            flags, labels, _ = mixed(graph, stats)
            count = len(set(labels))
            signatures = [frozenset(row) for row in graph]
            sizes = {}
            for d in product((False, True), repeat=n):
                rows = [s | {x} if d[x] else s for x, s in enumerate(signatures)]
                sizes[d] = len(set(rows))
                for x, y in edges:
                    if rows[x] == rows[y]:
                        assert d[x] == flags[x] == flags[y] == d[y]
                        assert labels[x] == labels[y]
                        stats['equal_pairs'] += 1
                stats['diagonals'] += 1
            assert sizes[tuple(flags)] == min(sizes.values()) == count
            stats['beats_both'] += count < min(sizes[(False,)*n], sizes[(True,)*n])
            e, arcs, walks, _ = census(graph)
            for r in (1, 2, 3, 10):
                t = scale(r, 3)
                if count**2 <= t:
                    cap = 2*e*r+n*t
                    if t <= 2*e*r:
                        assert (n+1)*count**2 <= cap
                        stats['covered_by_arcs'] += 1
                    else:
                        assert arcs <= t and walks <= n*t <= cap
                        stats['covered_by_walks'] += 1
    assert stats['beats_both'] and stats['covered_by_arcs'] and stats['covered_by_walks']
    return stats


def paired(n):
    return [[y for y in range(n) if x//2 != y//2] for x in range(n)]


def obstruction():
    excess = {}
    for n in (8, 16, 32, 64, 128):
        graph = paired(n)
        flags, labels, _ = mixed(graph, Counter())
        assert not any(flags) and len(set(labels)) == n//2
        weights = [[1]*n for _ in range(5)]
        assert scan(graph, masks(graph, weights))[0] == graph
        e, _, walks, _ = census(graph)
        assert e == n*(n-2) and walks == n*(n-2)**2
        volume = (n+1)*(n//2)**2
        assert 2*e+n < volume < walks
        excess[n] = volume-(2*e+n)
    return excess


def signed():
    """Compare the selected route with literal signed injections on the raw graph."""
    split = [[y for y in range(6) if x != y and min(x, y) < 3] for x in range(6)]
    stats = Counter()
    for name, graph in [('split', split), ('sparse weights', split), ('paired', paired(8))]:
        n = len(graph)
        weights = [[(1, -2, 3, -1, 2)[(x+2*j) % 5] for x in range(n)] for j in range(5)]
        if name == 'sparse weights':
            for row, support in zip(weights, [{3}, {4}]+[{0, 1, 2}]*3, strict=True):
                for x in range(n):
                    if x not in support:
                        row[x] = 0
        flags, labels, data = mixed(graph, stats)
        volume = (n+1)*len(set(labels))**2
        uniform = [(n+1)*len(set(automatic(augment(graph, [d]*n), Counter())[0]))**2
                   for d in (False, True)]
        kept, _ = scan(graph, masks(graph, weights))
        walks = census(kept)[2]
        budget = 2*sum(map(len, graph))+n
        if graph is split:
            assert flags == [True]*3+[False]*3
            assert volume == 28 < budget == 54 < min(uniform) == 112
            assert walks == (102 if name == 'split' else 3)
        else:
            assert min(volume, walks) > budget
        total, exact = literal(graph, range(n), weights)
        assert total and all(sum(exact[j, x] for x in range(n)) == total for j in range(5))
        local = Counter()
        if volume <= walks:
            plan = TwinSchedule(data, labels, labels, 3, local)
            compare(plan, weights, (2, 17, 257, 65537), total, exact, local)
            stats['rectangles'] += 1
        else:
            verify(kept, weights, range(n), (total, exact), local)
            stats['pruned'] += 1
        stats.update(entries=5*n, sums=5, prime_sweeps=local['sweeps'])
        print(name, 'uniform, mixed, walks, allowance, total', uniform, volume, walks, budget, total)
    assert stats['rectangles'] and stats['pruned']
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print('diagonal census', dict(exhaustive()))
    print('signed', dict(signed()))
    print('paired excess', obstruction())
