"""Finite tests of pin sharing under a supplied vertex permutation.

Compare the doubling table with literal orbit walks and restore every signed
entry against injective enumeration. Two cases use the archived modular
solver on the selected pins. The rest use independent pinned sums.
"""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product

from check_archive import c
from check_compact import plan, solve
from check_joint import check_output, literal, opening_reader
from check_moment_width import opening, preparation, profile_io, query, screen, transport
from check_pin_filter import crt, pinned_sum, survey
from check_rank_scale import scale
from check_tiled import coefficients


def representatives(phi):
    n = len(phi)
    assert sorted(phi) == list(range(n))
    jump, candidate = list(phi), list(range(n))
    for _ in range(n.bit_length()):
        candidate = [min(candidate[x], candidate[jump[x]]) for x in range(n)]
        jump = [jump[y] for y in jump]
    # Compare to the exact cycles, including singleton and composite lengths.
    for x in range(n):
        orbit = [x]
        while phi[orbit[-1]] != x:
            orbit.append(phi[orbit[-1]])
        assert candidate[x] == min(orbit) == candidate[candidate[x]]
        assert jump[x] == orbit[(1 << n.bit_length()) % len(orbit)]
    return candidate


def table(phi, graph, rows, M, alpha, stats):
    n, e = len(graph), sum(map(len, graph))
    order, h, u = range(n), n.bit_length(), M.bit_length()
    T, cells = 2*h+1, n*len(rows)
    inverse = [phi.index(x) for x in order]
    panel = list(map(set, graph))
    tests, adjacency, weights = 1, True, True
    for x in order:
        for y in graph[x]:
            adjacency &= phi[y] in panel[phi[x]]
            adjacency &= inverse[y] in panel[inverse[x]]
            tests += 4*T+4*(c(n)+1)+2
        for row in rows:
            weights &= row[x] == row[phi[x]]
            tests += T+2*(alpha+u+2)+u+2
    assert adjacency == all((y in graph[x]) == (phi[y] in graph[phi[x]])
                            for x, y in product(order, repeat=2))
    cap = e*(4*T+4*(h+1)+2)+cells*(T+2*(alpha+u+2)+u+2)+1
    assert cap-tests == 4*e*(h-c(n))
    doubling = n*(3*T+h*(6*T+h+1))
    lookup = cells*(2*T+h+2)
    stats.update(bad_arcs=not adjacency, bad_weights=not weights)
    if adjacency and weights:
        pi = representatives(phi)
        tests += doubling
    else:
        stats.update(fallback=1)
        pi = list(order)
    return pi, tests+lookup, cap+doubling+lookup


@lru_cache(None)
def prices(n, e, M, r, p, alpha):
    """Evaluate both affine bounds at a valid rank with fixed address widths."""
    h, A, T = n.bit_length(), 12, scale(r, p)
    a, addr = max(alpha, (1+(c(n)+256)*n*n).bit_length()), max(alpha, 9+3*h)
    stats = Counter()
    b, t, S, _, residue, trials, screen_cap, _ = screen(n, M, p, stats)
    B = max(residue, 2*h+22)
    E, H, incidence, host_cap, w, W = preparation(n, e, r, T, A, a, b, addr, B)
    O, open_cap = opening(n, b, w, a, B, W, addr)
    Q, query_cap = query(n, b, M, alpha, p, p, residue, B, True, stats)
    I = (2+p)*(M.bit_length()+1+a+1+b+a+1)
    input_cap = (2+p)*(M.bit_length()+1+addr+1+residue+addr+1)
    front, send, front_cap, dense = profile_io(n, e, M, alpha, p, trials)
    shared, each, shared_cap, each_cap = transport(b, t, residue, trials)
    fixed = front+e*r*E+(n+1)*T*(H+S+t*O)+shared+send
    unit = (n+1)*T*t*(I+Q)+each
    fixed_cap = front_cap+e*r*incidence+(n+1)*T*(host_cap+screen_cap+trials*open_cap)+shared_cap+dense
    unit_cap = (n+1)*T*trials*(input_cap+query_cap)+each_cap
    assert fixed <= fixed_cap and 0 < unit <= unit_cap
    return fixed, unit, fixed_cap, unit_cap


def check(graph, rows, phi, stats, tensor=None):
    n, p, e = len(graph), len(rows)-2, sum(map(len, graph))
    order, roles, alpha = tuple(range(n)), range(2+p), 16
    assert p >= 3 and all(x not in graph[x] for x in order)
    assert all(len(row) == n for row in rows)
    M = max([1]+[abs(x) for row in rows for x in row])
    total, exact = literal(graph, order, rows)
    sites, a, _ = survey(graph, p)
    passed = (p+2 <= n and p <= len(sites[2])
              and all(any(rows[j][x] for x in sites[j]) for j in roles))
    stats.update(graphs=1, duplicates=e-a, entries=(p+2)*n, sums=p+2, rejected=not passed)
    radius = (n*M)**(p+2)
    if not passed:
        answer = dict.fromkeys(product(roles, order), 0)
    else:
        pi, fee, fee_cap = table(phi, graph, rows, M, alpha, stats)
        fixed = sum(x == pi[x] for x in order)
        active, leader, keys = plan(rows, order, M.bit_length(), Counter())
        heads = len(set(leader.values()))-2
        sparse = [(j, x) for j, x in keys if x in sites[j]]
        kept = [(j, x) for j, x in sparse if x == pi[x]]
        assert set(kept) == {(j, pi[x]) for j, x in sparse}
        s, v = len(kept), len(sparse)
        cap = min(active, 2*min(n, a//p)+heads*min(n, a))
        raw = 2*min(n, e//p)+p*min(n, e)
        z = min(cap, (2+heads)*fixed)
        assert 0 < s <= v <= cap <= raw and s <= z <= min(raw, (2+p)*fixed)
        if fixed == 1:
            # Every row is a nonzero constant under this cycle.
            assert heads == 1 and s == 3
        stats.update(accepted=1, sparse=v, kept=s, strict=s < v, transitive=fixed == 1,
                     partial=1 < fixed < n, active=active, representative=len(keys))
        if tensor is None:
            values = {pin: pinned_sum(graph, rows, pin) for pin in kept}
        else:
            b, k, qs, reader = opening_reader(graph, order, rows, M, radius, tensor, Counter())
            bill = Counter()
            values = solve(b, k, qs, reader, radius, kept, exact, bill)
            assert bill['crt_columns']+bill['copies']+bill['transport'] == crt(b, k, len(qs), s)[0]
            assert bill['queries'] == s*len(qs)
            stats.update(modular=1, residues=bill['queries'], openings=bill['openings'])
        answer = {(j, x): values.get((leader[j], pi[x]), 0) for j, x in product(roles, order)}
        stats.update(lifted=sum(x != pi[x] and v != 0 for (_, x), v in answer.items()))
        # Each sibling block has a smaller side of size at most floor(n/2).
        for r in (n//2, n):
            base, unit, enlarged, price = prices(n, e, M, r, p, alpha)
            assert fee+base+s*unit <= fee_cap+enlarged+z*price <= fee_cap+enlarged+raw*price
            assert (fee+base+s*unit)+(v-s)*unit == base+v*unit+fee
            stats.update(budgets=1, cheaper=fee+s*unit < v*unit)
    assert all(answer[key] == exact[key] for key in product(roles, order))
    assert all(sum(answer[j, x] for x in order) == total for j in roles)
    stats.update(cancellation=not total and any(answer.values()), negative=sum(x < 0 for x in answer.values()))
    check_output(answer, radius, Counter())


def invariant_graphs(phi):
    """All unions of orbits on directed pairs away from the diagonal."""
    order = range(len(phi))
    remaining = {(x, y) for x in order for y in order if x != y}
    orbits = []
    while remaining:
        x, y = min(remaining)
        orbit = []
        while (x, y) in remaining:
            remaining.remove((x, y))
            orbit.append((x, y))
            x, y = phi[x], phi[y]
        orbits.append(orbit)
    for mask in range(1 << len(orbits)):
        graph = [[] for _ in order]
        for i, orbit in enumerate(orbits):
            if mask >> i & 1:
                for x, y in orbit:
                    graph[x].append(y)
        yield graph


def power_fees():
    """At powers of two the trie height is one below the counter width."""
    stats = Counter()
    for j in range(1, 9):
        n, M = 1 << j, 1 << (2*j)
        phi = tuple(range(1, n))+(0,)
        graph = [[y, y] for y in phi]
        rows = [[-M]*n]+[[M]*n]*4
        pi, fee, cap = table(phi, graph, rows, M, 16, stats)
        assert pi == [0]*n and cap-fee == 4*(2*n)
        rows[0][0] *= -1
        fallback, reduced, bound = table(phi, graph, rows, M, 16, stats)
        h, T = j+1, 2*(j+1)+1
        assert fallback == list(range(n)) and bound == cap
        assert fee-reduced == n*(3*T+h*(6*T+h+1))
    assert stats['fallback'] == stats['bad_weights'] == 8


def main():
    stats, tensor = Counter(), coefficients()
    power_fees()
    for n in range(8):
        for phi in permutations(range(n)):
            representatives(phi)
            stats.update(tables=1)
    for n in (5, 6, 7):
        phi = tuple(range(1, n))+(0,)
        for graph in invariant_graphs(phi):
            for p in range(3, n-1):
                check(graph, [[-1]*n]+[[1]*n]*(1+p), phi, stats)
    for k, phi in ((3, (1, 2, 0, 4, 5, 3)), (2, (1, 0, 3, 4, 5, 2))):
        rows = [[x]*k+[y]*(6-k) for x, y in ((1, -1), (2, 1), (2, 2), (-3, -3), (0, 1))]
        for graph in invariant_graphs(phi):
            check(graph, rows, phi, stats)
    # Raw multiplicities may differ while adjacency remains invariant.
    check([[2, 2, 3, 4], [], [1, 1], [1], [1]], [[1]*5]*4+[[-1]*5],
          (0, 1, 3, 4, 2), stats, tensor)
    complete = [[y for y in range(5) if y != x] for x in range(5)]
    signed = [[1, 1, -1, -1, 0]]+[[1]*5]*4
    check(complete, signed, (1, 0, 3, 2, 4), stats, tensor)
    # One incompatible weight row, then one missing directed arc.
    check(complete, signed, (1, 2, 3, 4, 0), stats)
    complete[0].remove(1)
    check(complete, [[1]*5]*5, (1, 2, 3, 4, 0), stats)
    check([], [[]]*5, (), stats)
    assert stats['bad_weights'] == stats['bad_arcs'] == 1 and stats['fallback'] == 2
    assert stats['graphs'] == stats['accepted']+stats['rejected']
    assert all(stats[k] for k in ('strict', 'partial', 'transitive', 'cancellation', 'negative', 'lifted'))
    print('pin orbits', dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
