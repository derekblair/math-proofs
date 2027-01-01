"""Further external filters for §879, with the same placement assumptions.

Keep both ends of each edge when pricing the row inequalities of §878.
Then require one triangle-free graph on the positive vertices to satisfy
all six inequalities together. Surviving graphs are only witnesses for
these necessary conditions. The search does not construct a passing layer.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from linked100 import MARKS, PAIRS, check, profiles


def graph_possible(labels, q, rows, low, budget, edges):
    """Try each subgraph of the disjointness graph, stopping at a witness.

    l[i] is the weight of the neighbors of i in Z. Every vertex of Z
    needs a neighbor there (§862). The excess over two outside Z is
    exactly budget - sum(l). Its private part must cover the sum of
    the six nonnegative shortfalls in §878. A disjoint nonedge with
    no common neighbor in Z needs one outside (§876). All disjoint
    doubles on such nonedges with the triple require an extra unit each.
    """
    z = range(len(q))
    nbr = [0]*len(q)
    load = [0]*len(q)
    # When vertex i is processed all its incident edges become fixed.
    active = [a for a in MARKS if low[a] > len(rows[a])]
    priority = [sum(i in rows[a] for a in active) for i in z]
    order = sorted(z, key=lambda i: (-priority[i], sum(i in e for e in edges)))
    later = {i: [j for j in order[k+1:] if not labels[i] & labels[j]]
             for k, i in enumerate(order)}

    # Each partial graph has fixed loads on the first k vertices.
    # For any subset of the rows, grant every positive contribution
    # from an undecided edge, even if it would create a triangle.
    bounds = [[] for _ in range(len(z))]
    for size in range(len(active), 0, -1):
        for subset in combinations(active, size):
            times = tuple(sum(i in rows[a] for a in subset) for i in z)
            need = sum(low[a] for a in subset)
            for k in range(len(z)):
                future = sum(max(0, (times[i]-1)*q[j]+(times[j]-1)*q[i])
                             for i in order[k:] for j in later[i])
                bounds[k].append((times, need-future))

    def search(k, left):
        if left < nbr.count(0):
            return False
        if k < len(order) and priority[order[k]] == 0:
            # Every active row has its final load. Only its shortfall
            # and the units required at isolated vertices still matter
            # for this lower bound on the remaining budget.
            need = sum(max(0, low[a]-sum(load[i] for i in rows[a])) for a in active)
            if left < need+nbr.count(0):
                return False
        if k == len(order):
            need = [max(0, low[a]-sum(load[i] for i in rows[a])) for a in MARKS]
            if sum(need) > left:
                return False
            if q[0] == 2:
                # A required double and the triple use five marks, so
                # their common neighbor must be blank or private on the
                # missing mark. Seeing r such doubles and the triple
                # costs at least r excess. For each mark a the private
                # excess must pay need[a], and every unsatisfied demand
                # costs one unit of blank excess. Thus the sum of the
                # maxima below cannot exceed the total excess.
                missing = [0]*6
                for i, j in edges:
                    if i == 0 and not (nbr[0] >> j & 1 or nbr[0] & nbr[j]):
                        mark = 63 ^ (labels[0] | labels[j])
                        assert mark.bit_count() == 1
                        missing[mark.bit_length()-1] += 1
                if sum(max(need[a], missing[a]) for a in MARKS) > left:
                    return False
            return True
        for times, need in bounds[k]:
            if left + sum(load[i]*times[i] for i in z) < need:
                return False
        # Every isolated vertex still needs at least one unit.
        # A row disjoint from this vertex cannot spend that unit.
        for a in active:
            if left + sum(load[i] for i in rows[a]) < low[a] + sum(
                    not nbr[i] and i not in rows[a] for i in z):
                return False
        i = order[k]
        choices = [j for j in later[i] if not nbr[i] & nbr[j]]
        # No two later vertices have an edge yet, so these additions
        # can create a triangle only with an earlier common neighbor.
        for size in range(int(nbr[i] == 0), min(len(choices), left//2)+1):
            for ys in combinations(choices, size):
                cost = size*q[i]+sum(q[j] for j in ys)
                if cost > left:
                    continue
                for j in ys:
                    nbr[i] |= 1 << j
                    nbr[j] |= 1 << i
                    load[i] += q[j]
                    load[j] += q[i]
                if search(k+1, left-cost):
                    return True
                for j in ys:
                    nbr[i] ^= 1 << j
                    nbr[j] ^= 1 << i
                    load[i] -= q[j]
                    load[j] -= q[i]
        return False

    return search(0, budget)


def refine(groups, labels, p, counts):
    old = Counter()
    check(groups, labels, p, old)
    if not old[1]+old[2]:
        return
    z = range(len(labels))
    q = [m.bit_count()-1 for m in labels]
    assert sum(q) == 10 and q.count(2) == p-21 and q == sorted(q, reverse=True)
    rows = [{i for i in z if labels[i] >> a & 1} for a in MARKS]
    length = [groups[a]+len(rows[a]) for a in MARKS]
    six = length.count(6)
    assert old[six] == 1
    counts['old', six] += 1
    gain = [0]*6
    for a, b in PAIRS:
        n = 38-length[a]-length[b]+len(rows[a] & rows[b])
        assert 22 <= n <= 28
        first = min(length[a], length[b])
        f = (4, 2, 2, 1+(first == 6), 2*(first == 6)-(first == 8), 1, 1)[n-22]
        gain[a] += f
        gain[b] += f
    low = [53+gain[a]-8*length[a]+sum(q[i] for i in rows[a])-2*groups[a] for a in MARKS]
    budget = 22-4*(p-21)
    edges = [(i, j) for i, j in combinations(z, 2) if not labels[i] & labels[j]]
    for size in range(1, 7):
        for subset in combinations(MARKS, size):
            # The inequality at each mark holds for every row length.
            # Subtract one copy of the load at each positive vertex.
            r = [sum(i in rows[a] for a in subset)-1 for i in z]
            upper = budget+sum(max(0, r[i]*q[j]+r[j]*q[i]) for i, j in edges)
            if sum(low[a] for a in subset) > upper:
                return
    counts['edge', six] += 1
    if graph_possible(labels, q, rows, low, budget, edges):
        counts['graph', six] += 1


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    print('private, then one six and two linked sixes after §879, edge bound, common graph')
    for p, expected in ((21, (245, 324, 245, 319, 245, 293)),
                        (22, (324, 174, 324, 151, 198, 74))):
        stats = Counter()
        sizes = (3,)*(p-21)+(2,)*(52-2*p)
        for groups in combinations_with_replacement(range(5), 6):
            if sum(groups) == p:
                for labels in profiles(groups, sizes):
                    refine(groups, labels, p, stats)
        values = tuple(stats[step, six] for step in ('old', 'edge', 'graph') for six in (1, 2))
        print(p, *values, flush=True)
        assert values == expected
