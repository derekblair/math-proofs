"""Finite tests for the all-output walk allowance. No rank oracle is used."""
from collections import Counter
from itertools import permutations, product

from check_archive import c, marking, search
from check_moment_width import screen
from check_overlay import check
from check_pair import factor
from check_rank_scale import scale
from check_template import checked_plan


bits = int.bit_length


def census(rows):
    out = [set(row) for row in rows]
    assert all(i not in row for i, row in enumerate(out))
    degrees = [(sum(i in row for row in out), len(xs)) for i, xs in enumerate(out)]
    a = sum(map(len, out))
    walks = sum(1 for row in out for i in row for _ in out[i])
    assert sum(x for x, _ in degrees) == a
    assert walks == sum(x*y for x, y in degrees)
    return sum(map(len, rows)), a, walks, degrees


def tail(data, r, T):
    e, a, W, deg = data
    n = len(deg)
    d = max((y for _, y in deg), default=0)
    mixed = sum(max(0, x*y-(x+y)*r) for x, y in deg)
    if all(min(x, y) <= r for x, y in deg):
        assert not mixed
    assert W <= min(2*a*r+mixed, a*d) and a <= min(n*d, e)
    z = max(0, W-2*e*r-n*T)
    assert z <= min(max(0, mixed-n*T), n*max(0, a-T), n*max(0, d*d-2*d*r-T))
    return z


def exhaustive():
    stats = Counter()
    for n in range(5):
        edges = list(permutations(range(n), 2))
        grid = list(product(range(4), range(12)))
        worst = Counter()
        for mask in range(1 << len(edges)):
            rows = [[] for _ in range(n)]
            for i, (x, y) in enumerate(edges):
                if (mask >> i) & 1:
                    rows[x].append(y)
            data = census(rows)
            for r, T in grid:
                z = tail(data, r, T)
                worst[r, T] = max(worst[r, T], z)
                stats['positive_excess'] += z > 0
            stats.update(hosts=1, comparisons=len(grid))
        # The final mask is the complete loopless digraph, also at n=0.
        d = max(0, n-1)
        for r, T in grid:
            assert worst[r, T] == tail(data, r, T) == n*max(0, d*d-2*d*r-T)
            assert (worst[r, T] == 0) == (d*d <= 2*d*r+T)
            stats['thresholds'] += 1
    return stats


def prices(b, t, a, L, u, s):
    """Original joint transport and the extra-bus upper bound, even for s=0."""
    k, mul = b*t+1, 4*(b+1)*b
    bus, wire, frame = k+3*b+1, a+b+1, L+2+3*a+2*b+1
    shift = t*(14*b*t+4*b+6)+5*b+6
    common = 8*(b+1)*k+2*b*mul+2*k*(b+1)
    local = 4*(b+1)*k+4*(b+1)+2*mul+2*k*b+k
    ports = (s+1)*k+t*2*(s+1)*k+s*k
    actual = t*common+s*(t*local+k)+shift+ports+t*bus*max(0, s-1)
    shared, each = t*common+shift+k+2*t*k, t*local+3*k+2*t*k+t*bus
    assert actual+t*bus*bool(s) == shared+s*each
    setup = L+2*(L+1)+1+frame+2*L+1
    deliver = 3*(2*(b+1)+mul)+9*wire+4*frame+3*L+4
    point = 4*(b+1)*u+mul+2*wire
    return wire, setup, deliver, point, shared, each, actual


def coefficients(n, M, p, stats):
    """Use the actual D=1 candidate limit and the previous digit-only screen bound."""
    h, u, d = bits(n), bits(M), c(n)
    C, s = factor(p, 2)+7, (2+p)*n
    cells = s+3*p+2
    radius = (n*M)**(2+p)
    t, a, L = bits(2*radius), c(cells), bits((n+1)*C)
    N = search(t)
    b = c(N)
    x = 1+2*((N+1)*bits(N)+1)
    tree = marking(N)+(8*bits(N)+43)*(187200*x*(c(36*x)+2)**2+3044*x)
    B, T, screen_cap = screen(n, M, p, stats)[4:7]
    A, J = bits(2+p)+h+bits(3*p+2), h+1+bits(C)
    assert b <= B and t <= T and a <= A and L <= J and tree <= (n+1)*screen_cap
    small = prices(b, t, a, L, u, s)
    large = prices(B, T, A, J, u, s)
    assert all(i <= j for i, j in zip(small, large))
    wire, setup, deliver, point, _, _, joint = small
    link, init, send, unit, fixed, each, _ = large
    port = bits(2+p)+h
    copy = 2*(port+T+2)+3*port+1
    dense = s*(2*(bits(s)+bits(radius)+2)+3*bits(s)+1)+bits(s)+1
    assert dense <= s*copy+port+1
    P = 4*h+1
    arc = 3*(h+1)+1+h+4
    vertex = (3*(h+1)+1+h+2+h+6+screen_cap+T*2*(2+p)*link
              +(2+p)*(T*unit+each+copy))
    once = 1+3*C+J+2+screen_cap+T*(2*(3*p+2)*link+B+3)+fixed+port+1
    walk = 6*(h+1)+8+p+6+4+2*C*((1+T)*(2+P)+init+T*send)

    def compare(e, W, r):
        R = 2*W*C
        discovery = ((n+e)*(3*(d+1)+1)+n*(d+2)+1+n*(d+6)+e*(d+4)
                     +W*(4*(d+1)+8)+W*(2*(d+1)+p+6))
        extra = 3*C+4*W+(1+t)*(2*R+R*P)
        program = R*setup+L+2+tree+t*(2*cells*wire+b+2+R*deliver+1)+s*t*point+joint
        base = ((n+e)*(3*(d+1)+1)+n*(d+2)+1+n*(d+6)+e*(d+4)+3*C+L+2
                +tree+t*(2*cells*wire+b+3)+s*t*point+joint)
        slope = 6*(d+1)+8+p+6+4+2*C*((1+t)*(2+P)+setup+t*deliver)
        assert discovery+extra+program == base+W*slope
        assert base+dense <= e*arc+n*vertex+once and slope <= walk
        F = scale(r, p)
        z = max(0, W-2*e*r-n*F)
        assert e*arc+n*vertex+once+W*walk <= e*r*(arc+2*walk)+n*F*(vertex+walk)+once+z*walk
        stats['price_checks'] += 1
    return compare


def arithmetic():
    stats = Counter()
    for n, M, p in product((0, 1, 2, 3, 7, 8, 15, 16, 257, 2**32, 2**65+1),
                           (1, 3, 4, 31, 2**32+1), (3, 4, 5, 8)):
        compare = coefficients(n, M, p, stats)
        d = max(0, n-1)
        for r in (1, 2, 5, max(n, 1)):
            for e, W in ((0, 0), (n*d, n*d*d), (3*n*d, n*d*d)):
                compare(e, W, r)
    return stats


def signed():
    """Compare template output with literal injections on both sides of the test."""
    stats = Counter()
    for n, p in ((0, 3), (1, 3), (4, 3), (5, 3), (6, 3), (6, 4)):
        full = [[j for j in range(n) if j != i] for i in range(n)]
        sparse = [[j for j in row if i == 0 or j == 1] for i, row in enumerate(full)]
        for adj in (sparse, full, [row*3 for row in full]):
            weights = [[(j+2*i) % 5-2 for j in range(n)] for i in range(p+2)]
            local = Counter()
            check(adj, tuple(reversed(range(n))), weights, local, None, checked_plan)
            data = census(adj)
            assert local['walks'] == data[2]
            z = tail(data, 1, scale(1, p))
            stats.update(profiles=1, entries=local['entries'], sums=local['row_sums'],
                         prime_sweeps=local['sweeps'], within=z == 0, above=z > 0)
    assert stats['within'] and stats['above']
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print('loopless', dict(exhaustive()))
    print('schedule', dict(arithmetic()))
    print('signed', dict(signed()))
