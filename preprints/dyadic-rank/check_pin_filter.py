"""Finite directed-degree and joint-price checks. Run with python3 -B.

The two modular samples use the existing archived field solver. The other
graphs use a separate pinned sum on the retained coordinates. Every dense
result is compared to signed enumeration over all injective assignments.
"""
from collections import Counter
from itertools import permutations, product
from math import prod
from random import Random

from check_archive import c, search
from check_compact import all_minors, plan, solve
from check_direct import adc
from check_fast_rank import field, host, open_row, screening
from check_joint import check_output, literal, opening_reader
from check_rank_scale import scale
from check_tiled import coefficients


def survey(graph, p):
    n, e = len(graph), sum(map(len, graph))
    h, d = c(n), c(n+1)
    incoming, out = [0]*n, [0]*n
    step, port = 3*(h+1)+1, 2*d+1
    panel = n*step + n*(h+2)  # target mask and row directory
    visits = 0
    for x in reversed(range(n)):
        seen = set()
        for y in reversed(graph[x]):
            panel += 2*(h+1)+1
            if y not in seen:
                seen.add(y)
                panel += h+1
                incoming[y] = adc(d, incoming[y], 1)
                assert incoming[y] <= n < 1 << d
                visits += 3*port + 2*d + 1
        out[x] = len(seen)
    assert incoming == [sum(y in row for row in graph) for y in range(n)]
    a = sum(out)
    assert a == sum(incoming) <= e and visits == a*(3*port+2*d+1)
    row = 3*port+h+2
    limit = (n+e)*step+n*(h+2)+n*row+e*(3*port+2*d+1)
    assert limit - (panel + n*row + visits) == (e-a)*(h+1+3*port+2*d+1)
    starts = {x for x in range(n) if out[x] >= p}
    ends = {y for y in range(n) if incoming[y] >= p}
    middle = {z for z in range(n) if out[z] and incoming[z]}
    assert max(len(starts), len(ends)) <= min(n, a//p)
    assert len(middle) <= min(n, a)
    extra = n*(2*port+5*d+4)+d+1+(2+p)*(n*5+1)
    return [starts, ends]+[middle]*p, a, limit+extra


def crt(b, k, q, s):
    """Joint.limit with zero opening and field fees, then the affine split."""
    assert 0 < s and 2*b+1 <= k
    reduction, mul = 4*(b+1)*k, 4*(b+1)*b
    common = 2*reduction+2*b*mul+2*k*(b+1)
    local = reduction+4*(b+1)+2*mul+2*k*b+k
    bus = k+3*b+1
    bank = q*(14*b*q+4*b+6)+5*b+6
    ports = (s+1)*k+q*2*(s+1)*k+s*k
    joint = q*common+s*(q*local+k)+bank+ports+q*bus*(s-1)
    fixed = q*(common-bus)+bank+k+q*2*k
    price = q*local+3*k+q*2*k+q*bus
    assert common > bus and joint == fixed+s*price
    return joint, fixed, price


def compare(n, e, p, M, r, v, s, support_cap, extra):
    h, alpha, A = c(n), 16, 12
    q, t = c(2*(n*M)**(2+p)+1), 2+(h+c(M))*(2+p)
    b, addr = c(search(t+2*h*h*n)), max(alpha, c(h*n*n+2+256*n*n))
    k, T = b*t+1, scale(r, p)
    _, E, H, w = host(n, e, r, T, A, addr, b)
    _, S = screening(n, 2*h*h, t, q, Counter())
    O = open_row(n, b, w, addr)
    I = (2+p)*(c(M+1)+1+addr+1+b+addr+1)
    _, Q = field(n, b, M, alpha, p, p, r, T, True, Counter())

    def budget(rounds, count):
        fees, fixed, local = crt(b, k, rounds, count)
        setup = e*r*E+(n+1)*T*(H+S+rounds*O)+fixed
        unit = (n+1)*T*rounds*(I+Q)+local
        full = e*r*E+(n+1)*T*(H+S+rounds*(O+count*(I+Q)))+fees
        assert full == setup+count*unit
        return full, unit

    # The common front pass, key tests and dense output fees cancel.
    previous, unit = budget(q, v)
    sparse = budget(q, s)[0]+extra
    assert sparse+(v-s)*unit == previous+extra
    raw = 2*min(n, e//p)+p*min(n, e)
    assert sparse <= budget(t, support_cap)[0]+extra <= budget(t, raw)[0]+extra
    return previous, sparse


def pinned_sum(graph, rows, pin):
    """Fix one image, then order the remaining distinct vertices."""
    i, x = pin
    other = [a for a in range(len(graph)) if a != x]
    answer = 0
    for rest in permutations(other, len(rows)-1):
        images = rest[:i]+(x,)+rest[i:]
        left, right, *middle = images
        if all(z in graph[left] and right in graph[z] for z in middle):
            answer += prod(row[y] for row, y in zip(rows, images, strict=True))
    return answer


def check(graph, rows, stats, tensor=None):
    n, p, e = len(graph), len(rows)-2, sum(map(len, graph))
    order, roles = tuple(range(n)), range(2+p)
    assert p >= 3 and all(x not in graph[x] for x in order)
    assert all(len(row) == n for row in rows)
    M = max([1]+[abs(x) for row in rows for x in row])
    total, exact = literal(graph, order, rows)
    sites, a, extra = survey(graph, p)
    old = 2+p <= n and all(any(row) for row in rows)
    passed = old and p <= len(sites[2]) and all(any(rows[j][x] for x in sites[j]) for j in roles)
    stats.update(graphs=1, arcs=a, duplicates=e-a, rejected=not passed,
                 new_rejections=old and not passed, entries=(2+p)*n, row_sums=2+p)
    if not passed:
        answer = dict.fromkeys(product(roles, order), 0)
    else:
        leader = {0: 0, 1: 1}
        for i in range(2, p+2):
            leader[i] = min(j for j in range(2, p+2) if all_minors(rows[i], rows[j]))
        heads = len(set(leader.values()))-2
        keys = [(j, x) for j, x in product(roles, order) if rows[j][x] and leader[j] == j]
        live = [(j, x) for j, x in keys if x in sites[j]]
        v, s = len(keys), len(live)
        active = sum(x != 0 for row in rows for x in row)
        cap = min(active, 2*min(n, a//p)+heads*min(n, a))
        assert 0 < s <= v <= active and s <= cap <= 2*min(n, e//p)+p*min(n, e)
        assert s <= len(sites[0])+len(sites[1])+heads*len(sites[2])
        stats.update(accepted=1, prior_pins=v, kept=s, pruned=v-s, strict=s < v)
        if tensor is None:
            kept = {pin: pinned_sum(graph, rows, pin) for pin in live}
        else:
            radius, bill = (n*M)**(2+p), Counter()
            assert plan(rows, order, c(M+1), Counter()) == (active, leader, keys)
            b, k, qs, reader = opening_reader(graph, order, rows, M, radius, tensor, Counter())
            kept = solve(b, k, qs, reader, radius, live, exact, bill)
            assert bill['crt_columns']+bill['copies']+bill['transport'] == crt(b, k, len(qs), s)[0]
            stats.update(modular=1, residues=bill['queries'], openings=bill['openings'])
        if tensor is not None or stats['accepted'] % 13 == 1:
            before, after = compare(n, e, p, M, n, v, s, cap, extra)
            stats.update(price_checks=1, lower=after < before)
        answer = {(j, x): kept.get((leader[j], x), 0) for j, x in product(roles, order)}
    assert all(value == exact[j] for j, value in answer.items())
    assert all(sum(answer[j, x] for x in order) == total for j in roles)
    stats.update(cancellation=not total and any(answer.values()),
                 negative=sum(v < 0 for v in answer.values()))
    check_output(answer, (n*M)**(p+2), Counter())


def main():
    stats, tensor = Counter(), coefficients()
    # Five surviving keys out of fifteen, then cancellation without any pruning.
    check([[2, 2, 3, 4], [], [1, 1], [1], [1]], [[1]*5]*4+[[-1]*5], stats, tensor)
    check([[j for j in range(5) if j != i] for i in range(5)],
          [[1, -1, 0, 0, 0]]+[[1]*5]*4, stats, tensor)
    # All orientations and omissions, including both directions on one edge.
    rows = [[1, -1, 1, 2, -1], [1, 1, 0, -1, 1], [2, -1, 1, -1, 1],
            [-4, 2, -2, 2, -2], [0, 1, 2, 1, 1]]
    arcs = [(i, j) for i in range(5) for j in range(5) if (i < 2) != (j < 2)]
    for mask in range(1 << len(arcs)):
        graph = [[] for _ in range(5)]
        for bit, (i, j) in enumerate(arcs):
            if mask >> bit & 1:
                graph[i].append(j)
        check(graph, rows, stats)
    rng = Random(77182)
    for n, p, chance in product(range(8), range(3, 6), (0, 2, 4, 6)):
        graph = [[j for j in range(n) if j != i and rng.randrange(6) < chance] for i in range(n)]
        for row in graph:
            if row:
                row.append(rng.choice(row))
                rng.shuffle(row)
        check(graph, [[rng.randrange(-2, 3) for _ in range(n)] for _ in range(p+2)], stats)
    for b, t, s in product((7, 16, 33, 64, 129), (2, 3, 8, 31, 1024), (1, 2, 3, 8, 1001)):
        k = b*t+1
        for q in sorted({0, 1, t-1, t}):
            assert all(x <= y for x, y in zip(crt(b, k, q, s), crt(b, k, t, s), strict=True))
            stats.update(crt_checks=1)
    assert stats['graphs'] == stats['accepted']+stats['rejected']
    assert stats['prior_pins'] == stats['kept']+stats['pruned']
    assert all(stats[key] for key in ('strict', 'negative', 'cancellation', 'new_rejections', 'lower'))
    print('directed pin filter', stats)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
