"""Finite checks for Sections 49–52. Only the Python standard library is used.

This recomputes bases by ordinary elimination, numerators by row replacement
and determinants by integer elimination. It does not run or verify Lean.
"""

from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from math import factorial, prod
from random import Random


def c(n):
    return (max(1, n) - 1).bit_length()


def search(k):
    return 8 * (k + 1) * (c(k + 1) + 1)


def marking(N):
    return 2 * c(2 * (N + 1) + 1) * (c(N) + 2) * N


@lru_cache(None)
def bank(n):
    N = search((n + 1) * (c(n) + c(n) + 2))
    prime = bytearray([1]) * (N + 1)
    for d in range(2, N + 1):
        for j in range(d * 2, N + 1, d):
            prime[j] = 0
    return tuple(q for q in range(2, N + 1) if prime[q])


def width(d, n):
    return c(search((d + 1) * (c(d) + c(n) + 2)))


def setup(b):
    C, h = 4 * (b + 1) * b, 20 * (b + 1)
    return h + 2 * b * C + 48 * 16 * (3 * h + C)


def vote(d, n):
    b, k, m = width(d, n), c(n + 1), c(d)
    N = search(2**m + 18)
    w = max(b, c(N))
    P = (4 * w + 2) * (w + 1)
    reserve = marking(N) + (N + 1) * (w + 1) + setup(w) + (8*w + 148000)*48**(m//2)*P
    return d*d*(4*(b+1)*k+b+1) + (2*d+1)*c(d+1) + reserve


def uniform_parts(s, n, t, alpha):
    b, k = width(s+1, n), c(n+1)
    C, h = 4*(b+1)*b, 4*(b+1)*k
    V = h + b + (2*b+3)*C + 2*(b+1)
    square = s*s*h + b + 22*s**3*V
    row = s*h + s*s*(C+2*(b+1))
    entry = 2*(23*t*t+25*t+1)*V + (alpha+1)*(3*t+1)
    return square, row, entry


def divisor_costs(s, n):
    """Expand the determinant and index recurrences, then compare to the row rate."""
    u, k = c(n), c(n+1)
    t = c(2*n**s+1)
    N = search(t+1)
    b, K = c(N), c(N)*t+1
    C = 4*(b+1)*b
    P = C + 2*(b+1)
    V = 4*(b+1)*k + b + (2*b+3)*C + 2*(b+1)
    work, det, index, layer = (2*b+1)*P, 0, 0, 7*C+5*P
    budget = C
    for j in range(1, c(s)+1):
        if j % 2:
            budget = 48*budget + 2304*16**(j//2)*P
        D = 2**j
        old_work, old_layer = work, layer
        layer = 7*budget + (4*D*D+1)*P
        work = 4*work + 3*layer
        det = 2*det + work + layer + old_work + old_layer
        index = 2*index + 2*D*(c(s)+1) + D*(D*(10*c(s)+4)+4*c(s)+3)
    fee = 12*(b+1)*K + 4*(b+1) + (2*b+2)*C + 2*K*b + K + 2*K*(b+1)
    cost = (t*(s*s*4*(b+1)*k + setup(b) + det + index + fee) + K
            + marking(N) + (N+1)*2*(b+1))
    a = 8*(c(t+2)+1)
    rate = (16*(b+1)*k + setup(b) + 4*(8*b+148000)*P + 32*(5*c(s)+2)
            + 92*(u+1)*V + 2*c(2*(N+1)+1)*(b+2)*a + (a+1)*2*(b+1))
    return cost, (u+4)*rate*48**(c(s)//2)


def rates(n, r, w, alpha):
    H, k, L = c(n), c(n+1), c(r+1)+c(n)+2
    t = 2*r*L
    square, row, entry = uniform_parts(r, n, t, alpha)
    proj = 2*L*square + t*row + r*entry
    v = (c(2*r)+c(n)+2)*vote(2*r, n) + (1+4*r)*(2*k+2)
    arc = ((H+1)*2*r+r)*(H+1)*(1+3*w+k+1)
    span = (c(r+1)+H)*(r+1)+2
    vertex = 2*arc + (H+1)*v + proj + divisor_costs(r, n)[1] + H + (r+1)*span
    return arc, vertex, divisor_costs(0, n)[0] + span


def pivots_of(rows, q=None):
    """Select independent rows, retaining their original positions."""
    pivots, echelon = [], {}
    for i, row in enumerate(rows):
        v = list(row)
        for j, x in enumerate(v):
            if not x:
                continue
            if j not in echelon:
                pivots.append(i)
                echelon[j] = v
                break
            y = echelon[j][j]
            for k in range(j, len(v)):
                v[k] = v[k]*y - echelon[j][k]*x
                if q:
                    v[k] %= q
    return pivots


def determinant(rows):
    a = [list(row) for row in rows]
    sign, last = 1, 1
    for i in range(len(a)):
        j = next((j for j in range(i, len(a)) if a[j][i]), None)
        if j is None:
            return 0
        if i != j:
            sign *= -1
            a[i], a[j] = a[j], a[i]
        for j in range(i+1, len(a)):
            for k in range(i+1, len(a)):
                a[j][k] = (a[j][k]*a[i][i]-a[j][i]*a[i][k])//last
        last = a[i][i]
    return last*sign


def recover(bound, qs, residues):
    x, m = 0, 1
    for q, value in zip(qs, residues, strict=True):
        x += m*((value+bound-x)*pow(m, -1, q) % q)
        m *= q
    assert m > 2*bound
    return x-bound


@lru_cache(2048)
def board(rows, n, w, alpha):
    a, k, H = len(rows), c(n+1), c(n)
    primes = bank(n)
    stats = Counter(boards=1)

    def read(ids, count):
        mass = sum(rows[i].bit_count() for i in ids)
        return count*(H+1)*((2*len(ids)+mass)*(1+3*w+k)+mass)

    def select(ids, depth):
        if depth:
            mid = len(ids)//2
            left, x = select(ids[:mid], depth-1)
            right, y = select(ids[mid:], depth-1)
            candidates, cost = left+right, x+y
        else:
            candidates, cost = ids, 0
        d = len(candidates)
        if not d:
            return [], cost
        gram = [[(rows[i] & rows[j]).bit_count() for j in candidates] for i in candidates]
        t = c(2*factorial(d)*n**d+1)
        assert t <= len(primes)
        best = max((pivots_of([[x % q for x in row] for row in gram], q)
                    for q in primes[:t]), key=len)
        winners = [candidates[i] for i in best]
        original = [[(rows[i] >> j) & 1 for j in range(n)] for i in ids]
        assert len(winners) == len(pivots_of(original))
        stats['trials'] += t
        cost += read(candidates, d) + t*vote(d, n) + (d+d*(d-1)//2)*(2*k+2)
        return winners, cost

    ids, cost = select(list(range(a)), c(a))
    s = len(ids)
    rect = [[(x & rows[j]).bit_count() for j in ids] for x in rows]
    gram = [rect[i] for i in ids]
    det = determinant(gram)
    assert 1 <= det <= n**s
    qs = primes[1:1+c(2*n**s+1)]
    assert recover(n**s, qs, [det % q for q in qs]) == det
    B = s*n*factorial(s)*n**s
    t = c(2*B+1)
    assert t <= len(primes)
    cofs = [[(-1)**(j+k)*determinant([row[:k]+row[k+1:]
             for row in gram[:j]+gram[j+1:]]) for k in range(s)] for j in range(s)]
    table = []
    for i, row in enumerate(rect):
        coeffs = []
        for j in range(s):
            residues = [sum((x % q)*(y % q) for x, y in zip(row, cofs[j])) % q for q in primes[:t]]
            z = recover(B, primes[:t], residues)
            assert z == determinant(gram[:j]+[row]+gram[j+1:])
            stats['negative'] += z < 0
            coeffs.append(z)
        table.append(tuple(coeffs))
        for j in range(n):
            assert sum(x*((rows[l] >> j) & 1) for x, l in zip(coeffs, ids)) == det*((rows[i] >> j) & 1)
    stats['empty'] = int(s == 0)
    stats['singular_images'] = sum(det % q == 0 for q in primes[:t])
    square, row, entry = uniform_parts(s, n, t, alpha)
    cost += read(range(a), s) + t*(square+a*row) + a*s*entry + divisor_costs(s, n)[0]
    cost += s*H + (a*s+1)*((c(s+1)+H)*(s+1)+2)
    return cost, s, det, stats, (tuple(rows[i] for i in ids), tuple(table))


def check(neighbors, order, alpha, archive=None):
    n = len(order)
    m = sum(map(len, neighbors))
    H = c(n)
    setup_units = (H+1)*((n+m)*(4*H+2)+n*(2*H+1)) + 2*(2**H-1)
    w = c(n+setup_units+1)
    masks = [sum(1 << j for j in set(row)) for row in neighbors]
    totals, divisors = Counter(), []

    def visit(ids, depth):
        if not depth:
            return 0, 1, 1
        mid = len(ids)//2
        l, u = ids[:mid], ids[mid:]
        x, r, g = visit(l, depth-1)
        y, s, f = visit(u, depth-1)
        cost, rank, D = x+y+2*(1+3*w), max(r, s), g*f
        for src, dst in ((l, u), (u, l)):
            rows = tuple(masks[i] & sum(1 << j for j in dst) for i in src)
            z, d, divisor, counts, payload = board(rows, n, w, alpha)
            if archive is not None:
                archive.append((src, dst, divisor, payload))
            totals.update(counts)
            divisors.append(divisor)
            cost, rank, D = cost+z, max(rank, d), D*divisor
        arc, vertex, fixed = rates(n, rank, w, alpha)
        internal = sum((masks[i] >> j) & 1 for i in ids for j in ids)
        assert cost <= internal*arc + depth*len(ids)*vertex + 2*(2**depth-1)*(fixed+1+3*w)
        return cost, rank, D

    _, _, D = visit(order, H)
    assert D == prod(divisors) and c(D) <= H*c(n)*n
    assert totals['boards'] == 2*(2**H-1)
    totals['hosts'] += 1
    return totals


def open_archive(n, archive, q):
    """Open all directed cuts of a loopless host at one screened prime."""
    edges = [[0]*n for _ in range(n)]
    for src, dst, divisor, (basis, table) in archive:
        inv = pow(divisor, -1, q)
        for i, row in zip(src, table, strict=True):
            for j in dst:
                edges[i][j] = inv*sum(x*((bits >> j) & 1)
                                     for x, bits in zip(row, basis, strict=True)) % q
    return edges


def three_paths(edges, weights, q):
    """Two diagonal masks and the three-role coincidence sieve over the field."""
    u, v, *w = weights
    ans = [0, 0, 0]
    for x, row in enumerate(edges):
        for y, end in enumerate(v):
            mid = [i for i, e in enumerate(row) if e and edges[i][y]]

            def moment(*roles):
                return sum(prod(w[l][i] for l in roles) for i in mid) % q

            h = prod(moment(l) for l in range(3))
            ans[0] += u[x]*end*h
            if x != y:
                ans[1] += u[x]*end*h
                pairs = sum(moment(l)*moment((l+1)%3, (l+2)%3) for l in range(3))
                ans[2] += u[x]*end*(h - pairs + 2*moment(0, 1, 2))
    return [a % q for a in ans]


def check_streams(graph, order, rng, symmetric):
    """Compare screened output to independent enumeration of the five roles."""
    n, archive = len(order), []
    check(graph, order, 16, archive)
    D = prod(z[2] for z in archive)
    raw = [set(row) for row in graph]
    weights = [[rng.randrange(-3, 4) for _ in order] for _ in range(5)]
    totals = Counter(hosts=1)
    moduli = [q for q in bank(n) if D % q]
    totals['excluded'] = len(bank(n))-len(moduli)
    bound = (3*n)**5
    qs = moduli[:c(2*bound+1)]
    assert len(qs) == c(2*bound+1)
    residues, units = [], []
    unit_weights = [[1]*n for _ in range(5)]
    for q in qs:
        edges = open_archive(n, archive, q)
        assert all(edges[i][j] == int(j in raw[i]) for i, j in product(order, repeat=2))
        residues.append(three_paths(edges, weights, q))
        if symmetric and len(units) < c(2*n**5+1):
            units.append(three_paths(edges, unit_weights, q)[2])
    expected = [0, 0, 0]
    for x, y in product(order, repeat=2):
        mid = [i for i in raw[x] if y in raw[i]]
        for a, b, d in product(mid, repeat=3):
            z = prod(row[i] for row, i in zip(weights, (x, y, a, b, d), strict=True))
            expected[0] += z
            if x != y:
                expected[1] += z
    edge_sets = set()
    for x, y, a, b, d in permutations(order, 5):
        if all(i in raw[x] and y in raw[i] for i in (a, b, d)):
            expected[2] += prod(row[i] for row, i in zip(weights, (x, y, a, b, d), strict=True))
            if symmetric:
                edge_sets.add(frozenset(tuple(sorted((u, i))) for u in (x, y) for i in (a, b, d)))
    for j, target in enumerate(expected):
        assert recover(bound, qs, (r[j] for r in residues)) == target
        totals['signed'] += 1
        totals['negative'] += target < 0
    if symmetric:
        labeled = recover(n**5, qs[:len(units)], units)
        assert divmod(labeled, 2*factorial(3)) == (len(edge_sets), 0)
        totals['normalized'] += 1
        totals['copies'] += len(edge_sets)
    return totals


def stream_cases():
    rng, total = Random(3752), Counter()
    for n, symmetric, case in product(range(10), (False, True), range(6)):
        graph = [[] for _ in range(n)]
        for i, j in product(range(n), repeat=2):
            if i == j or (symmetric and i > j):
                continue
            if case == 0 or rng.randrange(5) < case:
                graph[i].extend([j]*rng.randint(1, 3))
                if symmetric:
                    graph[j].append(i)
        total.update(check_streams(graph, rng.sample(range(n), n), rng, symmetric))
    # The crossing Gram determinant is four, excluding characteristic two.
    cycle = [[3, 4], [3, 5], [4, 5], [0, 1], [0, 2], [1, 2]]
    extra = check_streams(cycle, list(range(6)), rng, True)
    assert extra['excluded'] == 1
    total.update(extra)
    return total


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    total = Counter()
    for n in range(5):
        for mask in range(1 << (n*n)):
            graph = [[j for j in range(n) if mask >> (i*n+j) & 1] for i in range(n)]
            total.update(check(graph, list(range(n)), 0))
    print('exhaustive', total)
    rng = Random(18237)
    total = Counter()
    for n, alpha, _ in product(range(5, 17), (0, 16, 64), range(8)):
        graph = [[rng.randrange(n) for _ in range(rng.randrange(2*n+1))] for i in range(n)]
        total.update(check(graph, rng.sample(range(n), n), alpha))
    print('sampled', total)
    checks = 0
    for n in range(1, 129):
        for d in range(n+1):
            L = c(n)+c(n)+2
            t = c(2*d*n*factorial(d)*n**d+1)
            assert t <= (n+1)*L
            assert vote(d, n) <= vote(d+1, n)
            for r in {max(1, d), n}:
                H = c(r+1)+c(n)+2
                assert t <= 2*d*H
                cost, _ = divisor_costs(d, n)
                assert cost <= d*divisor_costs(r, n)[1]+divisor_costs(0, n)[0]
                for alpha in (0, 64):
                    sq, row, entry = uniform_parts(d, n, t, alpha)
                    big_sq, big_row, big_entry = uniform_parts(r, n, 2*r*H, alpha)
                    rate = 2*H*big_sq + 2*r*H*big_row + r*big_entry
                    for a in {d, n}:
                        assert t*(sq+a*row)+a*d*entry <= a*rate
                        checks += 1
    print('rate cases', checks)
    print('screened', stream_cases())
