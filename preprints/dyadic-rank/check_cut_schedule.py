"""Check sorted scatter, projection visits and rank allowances with python3 -B.

Walk the padded banks directly and compare their logical inspection counts
with the recursive charge. For exponentially large hosts use integer bounds
only. No large adjacency matrix or baseline tape is materialized.
"""
from collections import Counter
from math import comb, factorial
from random import Random

from check_archive import c, search
from check_cut_chain import accepts
from check_cut_guard import guard
from check_cut_odd import screen
from check_cut_pivot import cuts, rank, scan
from check_discovery import Trie, panel
from check_rank_scale import fifth


def transpose_price(n, e, h):
    return ((n+e)*(3*(h+1)+1)+n*(h+2)
            + e*(4*h+5)+n*(2*h+3)+n*(h+2))


def transpose(raw):
    n = len(raw)
    h = c(n)
    rows, e, fee, _ = panel(raw)
    cols = Trie(h)
    control = 0
    start = rows.visits
    for x in reversed(range(n)):
        for y in reversed(rows.fetch(x)):
            cols.write(y, (x,)+(cols.fetch(y) or ()))
            control += 2*h+3
        control += h+2
    scatter = rows.visits-start+cols.visits+control
    before = cols.visits
    result = [cols.fetch(y) or () for y in range(n)]
    assert result == [tuple(x for x in range(n) if y in raw[x]) for y in range(n)]
    distinct = sum(map(len, result))
    assert distinct <= e and scatter == distinct*(4*h+5)+n*(2*h+3)
    cost = fee+scatter+cols.visits-before+n
    assert cost <= transpose_price(n, e, h) <= transpose_price(n, e, n.bit_length())
    return result, cost


def prepare(raw, stats):
    n, e = len(raw), sum(map(len, raw))
    cols, a = transpose(raw)
    rows, b = transpose(cols)
    limit = 2*transpose_price(n, e, n.bit_length())
    assert a+b <= limit
    assert rows == [tuple(sorted(set(row))) for row in raw]
    size = sum(map(len, rows))
    assert sum(map(len, cols)) == size <= e
    stats.update(hosts=1, repeats=e-size, scatter=a+b, scatter_limit=limit)
    if n <= 4:
        for mask in range(1 << n):
            shore = {x for x in range(n) if mask >> x & 1}
            for x in range(n):
                assert [y for y in rows[x] if y in shore] == sorted(shore.intersection(raw[x]))
                assert [y for y in cols[x] if y in shore] == sorted(y for y in shore if x in raw[y])
                stats['screens'] += 2
    return rows, cols


def enumerate_visits(order, lists, q, p, stats):
    """A level traversal. Retain the target shore of each inherited coordinate."""
    slots = hits = misses = idle = 0
    layer = [(order, [])]
    for _ in range(c(len(order))):
        children = []
        for vs, carry in layer:
            mid = len(vs)//2
            a, b = vs[:mid], vs[mid:]
            for s, t in ((a, b), (b, a)):
                steps, _ = scan([set(lists[0][x]).intersection(t) for x in s], q, stats)
                source = [(0, set(s))]*len(steps)
                target = [(1, set(t))]*len(steps)
                children.append((s, carry+target))
                coords = carry+source+target+[(None, set())]
                for bank in (0, 1):
                    for x in sorted(s)+sorted(t):
                        on_side = x in (s, t)[bank]
                        for _ in range(p):
                            for direction, shore in coords:
                                slots += 1
                                for i, table in enumerate(lists):
                                    if on_side and i == bank == direction:
                                        for y in table[x]:
                                            if y in shore:
                                                hits += 1
                                            else:
                                                misses += 1
                                    else:
                                        idle += len(table[x])
        layer = children
    assert all(len(vs) <= 1 for vs, _ in layer)
    stats.update(slots=slots, hits=hits, misses=misses, idle=idle)
    return slots+hits+misses+idle


def ceil_fifth(x):
    a = fifth(x)
    a += int(a**5 < x)
    assert (a-1)**5 < x <= a**5
    return a


def schedule(raw, order, p, stats, all_odd=False):
    n, d, e = len(raw), c(len(raw)), sum(map(len, raw))
    assert sorted(order) == list(range(n))
    lists = prepare(raw, stats)
    width = [1+len(row)+len(col) for row, col in zip(*lists, strict=True)]
    assert sum(width) <= n+2*e
    adj = list(map(set, raw))
    ranks = {(s, t): rank([adj[x] for x in s], t) for s, t in cuts(order, d)}
    r = max([1, *ranks.values()])
    cap = (d+2)*r
    if all_odd:
        qs, _, _ = screen(c(2*n**(2+p)+1))
    else:
        qs = (2, 3, 5)
    inspections = []
    for q in qs:
        def length(s, t):
            u = rank([adj[x] for x in s], t, q)
            assert u <= ranks[s, t] <= r
            stats['drops'] += u < ranks[s, t]
            return u

        def visits(vs, h, k):
            assert k+(h+1)*r+1 <= cap
            if not h:
                return 0
            a, b = vs[:len(vs)//2], vs[len(vs)//2:]
            i, j = length(a, b), length(b, a)
            assert k+2*max(i, j)+1 <= cap
            mass = sum(width[x] for x in vs)
            local = 2*mass*p*((k+2*i+1)+(k+2*j+1))
            total = local+visits(a, h-1, k+i)+visits(b, h-1, k+j)
            assert total <= 4*h*mass*p*cap
            return total

        charge = enumerate_visits(order, lists, q, p, stats)
        assert charge == visits(order, d, 0) <= 4*d*(n+2*e)*p*cap
        inspections.append(charge)
        stats.update(fields=1, visits=charge)
    if all_odd:
        assert p >= 3
        quota = e*r+(n+1)*ceil_fifth(r**(5*p-p//2))
        repeated = factorial(p)*sum(inspections)
        assert repeated <= quota*len(qs)*factorial(p)*8*d*p*(d+2)
        stats.update(odd_hosts=1, odd_fields=len(qs), repeated_visits=repeated,
                     varying=len(set(inspections)) > 1)
    return r


def small_hosts():
    rng, stats = Random(18297), Counter()
    for n in range(4):
        for mask in range(1 << (n*n)):
            raw = [[y for y in range(n) if mask >> (x*n+y) & 1] for x in range(n)]
            schedule(raw, tuple(range(n)), 3, stats)
    print("All binary relations through order three", dict(stats))
    stats.clear()
    for n in range(13):
        for p in range(5):
            raw = [rng.choices(range(n), k=rng.randrange(3*n+1)) for _ in range(n)]
            schedule(raw, tuple(rng.sample(range(n), n)), p, stats)
    print("Permuted orders with raw lists", dict(stats))
    stats.clear()
    for m in (4, 6):
        raw = [[y for y in range(2*m) if x % m != y % m] for x in range(2*m)]
        assert schedule(raw, tuple(range(2*m)), 3, stats, True) == m
    for n in (9, 12, 24, 42):
        raw = [list(range(x+1, n)) for x in range(n)]
        raw[2].append(0)
        assert schedule(raw, tuple(range(n)), 3, stats, True) == 1
        assert not accepts(list(map(set, raw)))
        limit = (n//3)**3-1
        assert guard(raw, limit, stats) == (comb(n, 3)+2+(n-1), True)
        completed = [[x]+row for x, row in enumerate(raw)]
        assert guard(completed, limit, stats) == (comb(n+2, 3)+3+n, True)
    assert stats['varying'] == 2 and stats['drops'] >= 4
    print("Odd prime schedules with rank drops and reverse arcs", dict(stats))


def coefficient(d, p, b):
    grow, multiplier = 2, 1
    for j in range(p):
        grow = 2*grow+1
        multiplier = (j+1)*multiplier+j+4
    rows = 4*d*p*(d+2)*(6*b+1+grow+3)
    leaf = rows+(2*d+12)*(d+2)**p*(4*p+10)
    return (4*leaf+1)*multiplier


def separation():
    widths = []
    for u in range(512):
        k = 64+u
        m = 2**k
        n = 3*m
        d = c(n)
        assert d == k+2
        quota = comb(n, 2)+1+n+1
        cutoff = coefficient(d, 3, k)
        slack = 116688*u**4+31930080*u**3+3273384816*u**2+149005972128*u+2541163331031
        assert 13*(2*cutoff-coefficient(d+1, 3, k+1)) == slack > 0
        assert 13*cutoff < m
        limit = quota*cutoff
        # Each pair from the two outer thirds has all m middle vertices available.
        assert limit <= 13*cutoff*m*m < m**3 <= min(comb(n, 3)+n+1, comb(n+2, 3)+n+3)
        majorant = 8*(10*k+14)*(10*k+15)
        next_cap = 8*(10*k+24)*(10*k+25)
        assert 2*majorant-next_cap == 8*(100*u**2+12890*u+415180)
        assert majorant <= m
        for M in (1, 2, 2**(k//2), m-1, m):
            bound = (n*M)**5
            requests = c(2*bound+1)
            rounds = 2+(c(n)+c(M))*5
            assert requests+2 <= rounds+2 <= 10*k+14
            candidates = search(requests+c(2))
            b = c(candidates)
            assert candidates <= search(rounds+1) <= majorant and b <= k
            actual = coefficient(d, 3, b)
            assert 13*actual <= 13*cutoff < m and quota*actual <= limit < m**3
            widths.append(b)
    print("Reverse arc k=64..575", dict(cases=len(widths), bits=(min(widths), max(widths)),
                                        first_cutoff=coefficient(66, 3, 64)))


def thresholds():
    stats = Counter()
    for r in (*range(1, 65), 3**5, 2**31-1, 2**50):
        for p in range(17):
            scale = ceil_fifth(r**(5*p-p//2))
            loss = ceil_fifth(r**(p//2))
            assert r**p <= scale*loss and (r != 1 or loss == 1)
            v = (5*p-p//2)//5-1
            boundary = scale//r
            sizes = {0, 1, 42, max(0, boundary-1), boundary, boundary+1}
            if v >= 0:
                sizes.update((r**v-1, r**v))
            for n in sizes:
                volume = min(r**p, (n+1)*r)
                factor = coefficient(c(n), p, 17)
                for e in {0, 1, n, n*n, (n+1)**2-1, (n+1)**2}:
                    quota = e*r+(n+1)*scale
                    budget = e*r+(n+1)*volume
                    assert budget <= quota*loss
                    assert budget*factor <= quota*(loss*factor)
                    stats.update(cases=1, exceeds=budget > quota, rank_one=r == 1)
                    if (n+1)*r <= scale:
                        assert budget <= quota
                        stats['direct'] += 1
                    if v >= 0 and n+1 <= r**v:
                        assert 5*(v+1)+p//2 <= 5*p and (n+1)*r <= scale and budget <= quota
                        stats['large_rank'] += 1
                    for num, den, name in (((n+1)*volume, quota, 'threshold'),
                                           ((n+1)**2, e, 'dense')):
                        if den:
                            A = (num+den-1)//den
                            assert den*(A-1) < num <= den*A
                            assert budget <= quota*(1+A)
                            stats[name] += 1
    assert stats['exceeds'] and stats['large_rank'] and stats['dense']
    print("Rank and threshold bounds", dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    small_hosts()
    separation()
    thresholds()
