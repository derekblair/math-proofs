"""Balance incidence counts by exchanging short independent binary cycles.

For each omitted row try every linear test vanishing on the remaining
rows in one basis of their annihilator. The weighted odd closed walk
search uses no list of simple cycles. The small independent checks do.
"""

from collections import Counter
from itertools import combinations

from jump_width_basis_replay import Basis
from jump_width_holes_replay import adjacency, components
from jump_width_profiles_replay import bits


def odd(row, functional):
    return (row & functional).bit_count() & 1


def annihilator(size, rows):
    pivots = {}
    for row in rows:
        while row and row.bit_length() in pivots:
            row ^= pivots[row.bit_length()]
        assert row
        pivots[row.bit_length()] = row
    for i in range(1, size+1):
        if i not in pivots:
            f = 1 << (i-1)
            for j in sorted(pivots):
                if odd(pivots[j], f):
                    f |= 1 << (j-1)
            assert all(not odd(z, f) for z in rows)
            yield f


def support(base, row):
    return tuple(v for v, incident in base.incident.items() if incident & row)


def shortest(base, limit, keep, weight):
    """Least vertex weight of a simple cycle of length ≤ limit outside span(keep)."""
    best = None
    for f in annihilator(len(base.labels), keep):
        # Skip functionals that vanish on the entire short cycle space.
        if not any(odd(f, row) and row.bit_count() <= limit for row in base.cycles.values()):
            continue
        arcs = {v: [(w, base.labels[v | w], odd(f, base.labels[v | w]))
                    for w in bits(base.adj[v])] for v in base.adj}
        for start in base.adj:
            table = {(start, 0): (0, 0)}
            for _ in range(limit):
                new = {}
                for (v, parity), (cost, mask) in table.items():
                    cost += weight[v]
                    if best and cost > best[0]:
                        continue
                    for u, edge, flip in arcs[v]:
                        key = (u, parity ^ flip)
                        pair = cost, mask ^ edge
                        if key not in new or pair < new[key]:
                            new[key] = pair
                table = new
                if (start, 1) in table:
                    found = table[start, 1]
                    if best is None or found < best:
                        best = found
    assert best is not None
    value, row = best
    # A cheapest odd closed walk cannot repeat a vertex internally.
    assert 3 <= row.bit_count() <= limit
    assert sum(weight[v] for v in support(base, row)) == value
    assert all((row & mask).bit_count() in (0, 2) for mask in base.incident.values())
    return value, row


def incidence(base, rows):
    return {v: sum(bool(c & incident) for c in rows)
            for v, incident in base.incident.items()}


def exchange(base, limit, size, stats, audit=None):
    rows = list(base.cycles.values())[:size]
    if any(row.bit_count() > limit for row in rows):
        return None
    steps = 0
    while size:
        load = incidence(base, rows)
        total = sum(1 << d for d in load.values())
        for i, row in enumerate(rows):
            keep = rows[:i] + rows[i+1:]
            weight = {v: 1 << d for v, d in incidence(base, keep).items()}
            value, fresh = shortest(base, limit, keep, weight)
            stats['weighted minima'] += 1
            if audit is not None:
                allowed = [c for c in audit if c not in span(keep)]
                assert fresh in allowed
                assert value == min(sum(weight[v] for v in audit[c]) for c in allowed)
            after = sum(weight.values()) + value
            if size*(total-after) >= total:
                rows[i] = fresh
                assert after == sum(1 << d for d in incidence(base, rows).values())
                steps += 1
                stats['exchanges'] += 1
                assert steps <= size*(size + len(load).bit_length())
                break
        else:
            break
    # Extend to a basis by adding uncharged rows from the original basis.
    chosen = rows.copy()
    for candidate in base.cycles.values():
        if len(chosen) == len(base.cycles):
            break
        if any(odd(f, candidate) for f in annihilator(len(base.labels), chosen)):
            chosen.append(candidate)
    assert len(chosen) == len(base.cycles)
    assert len(list(annihilator(len(base.labels), chosen))) == len(base.labels)-len(chosen)
    return rows


def span(rows):
    values = {0}
    for row in rows:
        values |= {old ^ row for old in values}
    return values


def simple_cycles(base):
    """Independent oracle by edge subsets. Used only through five vertices."""
    cycles = {}
    for row in range(1, 1 << len(base.labels)):
        used = support(base, row)
        if all((row & base.incident[v]).bit_count() == 2 for v in used):
            adj = {v: sum(w for w in bits(base.adj[v]) if base.labels[v | w] & row)
                   for v in used}
            if len(list(components(adj, sum(used)))) == 1:
                cycles[row] = used
    return cycles


def optimum(cycles, size, n):
    """Try incidence budgets and enumerate independent sets with early rejection."""
    choices = sorted(cycles, key=int.bit_count)

    def fits(start, need, space, load, d):
        if need == 0:
            return True
        for j in range(start, len(choices)-need+1):
            row = choices[j]
            if row in space or any(load[v] == d for v in cycles[row]):
                continue
            new = load.copy()
            new.update(cycles[row])
            if fits(j+1, need-1, space | {c ^ row for c in space}, new, d):
                return True
        return False

    if not size:
        return 0
    for d in range((3*size+n-1)//n, size+1):
        if fits(0, size, {0}, Counter(), d):
            return d
    raise AssertionError('No short independent set')


def exhaustive():
    stats = Counter()
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            base = Basis(adjacency(n, [e for i, e in enumerate(pairs) if code >> i & 1]))
            cycles = simple_cycles(base)
            stats['graphs'] += 1
            for limit in range(3, max(3, n)+1):
                short = {c: used for c, used in cycles.items() if len(used) <= limit}
                rank = len(span(short)).bit_length()-1
                for size in range(len(base.cycles)+1):
                    rows = exchange(base, limit, size, stats, short)
                    if size > rank:
                        assert rows is None
                        stats['infeasible'] += 1
                        continue
                    assert rows is not None
                    stats['feasible'] += 1
                    d = optimum(short, size, n)
                    load = incidence(base, rows)
                    if size:
                        assert sum(1 << j for j in load.values()) < n*(1 << (2*d+2))
                    peak = max(load.values(), default=0)
                    assert d <= peak
                    stats['above optimum'] += peak > d
    print('all graphs through five, all caps and paid ranks', dict(sorted(stats.items())))


def crowded():
    for n in (7, 9):
        base = Basis(adjacency(n, combinations(range(n), 2)))
        for spare in (0, 2):
            stats = Counter()
            size = len(base.cycles)-spare
            initial = max(incidence(base, list(base.cycles.values())[:size]).values())
            rows = exchange(base, 3, size, stats)
            final = max(incidence(base, rows).values())
            assert stats['exchanges'] and final < initial
            print('clique size / spare / initial peak / final peak',
                  n, spare, initial, final, dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    exhaustive()
    crowded()
