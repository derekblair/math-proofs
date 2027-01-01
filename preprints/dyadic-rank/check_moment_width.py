"""Compare the factored signed schedules with their digit-only coefficients.

All widths use integer lengths. The earlier arithmetic checks supply the
reference schedules and certified integer intervals for fractional powers.
No adjacency lists, prime tables or large workspaces are materialized.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import factorial

from check_archive import c, divisor_costs, search, setup, width
from check_fast_rank import field, host, open_row, panel, screening, setup_row
from check_pin_filter import crt
from check_rank_scale import branches, leaf, scale, walk


bits = int.bit_length


def price(b):
    return (4*b+2)*(b+1)


def setup_cap(h, B):
    a = 2*h+22
    return 168*(h+9)*(2*(a+3)*(a+2)+B+1)+B+1+setup(B)


def auxiliary(x, h):
    assert bits(x) <= h+3 and bits(x+18) <= h+8
    N = search(x+18)
    assert bits(N) <= 2*h+22 and c(2*N+3) <= bits(N)+3
    return c(N)


def bank_search(x, n):
    h, s = bits(n), bits(x)
    logs = c(x)+c(n)+2
    ceiling = (x+1)*logs
    N = search(ceiling)
    assert logs <= s+h+2 and bits(ceiling) <= 2*s+h+3
    assert bits(N) <= 4*s+2*h+12 and c(2*N+3) <= bits(N)+3
    return N


@lru_cache(None)
def board(n, r):
    h, s, W = bits(n), bits(r), max(n, 1)
    trials = c(2*W**r+1)
    N = search(trials+1)
    b = 2*(h+s+3)+6
    assert bits(trials) <= h+s+2 and bits(N) <= b
    a = 8*(h+s+4)
    odd = 2*(b+3)*(b+2)*a+(a+1)*2*(b+1)
    actual = 8*(c(trials+2)+1)
    assert 2*c(2*N+3)*(c(N)+2)*actual+(actual+1)*2*(c(N)+1) <= odd
    trial = 16*(b+1)*(h+1)+setup(b)+4*(8*b+148000)*price(b)+32*(5*s+2)
    cube = 4*(b+1)*(h+1)+b+(2*b+3)*4*(b+1)*b+2*(b+1)
    bound = trial+92*(h+1)*cube+odd
    cost, scaled = divisor_costs(r, W)
    assert scaled <= (c(n)+4)*bound*48**(c(r)//2)
    if r == 0:
        assert cost <= 4*bound
    return bound


@lru_cache(None)
def panels(n, r):
    h, s, x = bits(n), bits(r), 2*r
    b = 4*s+2*h+26
    width_x = width(x, max(1, n))
    assert bits(x) <= s+2 and width_x == c(bank_search(x, n))
    B = max(width_x, auxiliary(1 << c(x), s+2))
    assert B <= b and setup_row(x, B, True) <= setup_cap(s+2, b)
    engine = 3*setup_cap(s+2, b)+(8*b+148000)*49*price(b)
    ballot = 4*(4*(b+1)*(h+1)+b+1)+5*(s+2)+engine
    vote = (s+2+h+2)*ballot+5*(2*(h+1)+2)
    divisor = (h+4)*board(n, r)*7
    empty = 4*board(n, 0)
    _, votes, base, _, row = panel(n, r)
    assert votes <= vote and base <= empty and row <= divisor
    return vote, divisor, empty


def archive(n, e, r, w):
    h, s, d = bits(n), bits(r), c(n)
    limit = bits(max(n, 1))
    assert d <= h and limit <= h+1
    W = 7*h+bits(e)+13
    assert w <= W
    traffic = 1+3*W
    arc = (2*h+3)*(h+1)*(traffic+h+2)
    incidence = (h+1)*(4*h+2)*traffic+arc
    pad = 8*(2*h+3)*(3*h+4)
    b = 6*h+12
    bank = 2*(b+3)*(b+2)*pad+((b+4)*pad+3)*(1+2*(b+3))
    N = bank_search(n, n)
    p = 8*(2*d+3)*(bits((n+1)*(2*d+2))+1)
    assert p <= pad
    assert 2*c(2*N+3)*(c(N)+2)*p+((c(N)+4)*p+3)*(1+2*c(2*N+3)) <= bank
    vote, divisor, empty = panels(n, r)
    node = 2*arc+(h+1)*vote+divisor+2*h+1
    header = empty+2*(s+1+h)+2+traffic
    saved = ((h+1)*(6*h+3)+4)*traffic+bank+h*node+4*header
    return incidence, saved, W


def preparation(n, e, r, T, A, a, b, addr, B):
    h, d = bits(n), c(n)
    fee, entry, row, w = host(n, e, r, T, A, a, b)
    incidence, saved, W = archive(n, e, r, w)
    u, L = h*h+6, 3*h
    assert c(d*d*n+3*(1 << d)-2) <= 3*h+4
    tree = 3*h*5200*u*(3*h+6)**2+(4*h+1)*u+20*A+4
    copy = (addr+h+2)+(L+h+2)+3*L+1
    writer = h*copy+4*(L+1)+4*(4*(L+addr+1)+L)
    reserve = 8*(L+1)+3*addr+1
    fill = 3*addr+2+(h+257)*(B+3*addr+2)
    cap = saved+tree+writer+reserve+fill
    assert entry <= incidence and row <= cap
    assert fee <= e*r*incidence+(n+1)*T*cap
    return entry, row, incidence, cap, w, W


def recovery(b, t, cursor):
    k = b*t+1
    digit = 3*4*(b+1)*k+4*(b+1)+(2*b+2)*4*(b+1)*b
    fee = digit+2*k*b+k+2*k*(b+1)
    tape = t*(3*b+4*cursor+7)+cursor+2
    return k, fee, tape, t*fee+k+tape


def screen(n, M, m, stats):
    h, u, j = bits(n), bits(M), bits(m)
    loss, t = 2*c(n)**2, 2+(c(n)+c(M))*(m+2)
    q = c(2*(n*M)**(m+2)+1)
    _, row = screening(n, loss, t, q, stats)
    trials = 2+(h+u)*(m+2)
    cursor, index = 4+h+u+j, 4+5*h+u+j
    residue = 2*index+6
    assert t <= trials and bits(t) <= cursor and bits(loss) <= 3*h
    x = t+loss*n
    N = search(x)
    assert bits(x) <= index and bits(N) <= residue
    table = 8*(trials+2*h*h+1)*(index+1)
    mass = 2*h*h+1+2*((table+1)*residue+1)
    U = 8*(t+loss+1)*(bits(x)+1)
    X = loss+1+2*((U+1)*bits(N)+1)
    assert U <= table and bits(U) <= residue
    assert X <= mass and bits(X) <= 3*h+5+2*residue
    log = 4*h+12+2*residue
    assert c(36*(n+1)*X) <= log
    division = 187200*mass*(log+2)**2+3044*mass
    bound = 2*(residue+3)*(residue+2)*table+(8*residue+43)*division
    assert row <= bound
    old = recovery(c(N), t, bits(t))
    new = recovery(residue, trials, cursor)
    assert all(a <= b for a, b in zip(old, new))
    stats['screens_and_recoveries'] += 1
    return c(N), t, row, old[-1], residue, trials, bound, new[-1]


def opening(n, b, w, a, B, W, addr):
    h, d = bits(n), c(n)
    x = max(b, auxiliary(1 << d, h))
    assert x <= B and setup_row(n, x, True) <= setup_cap(h, B)
    checks = 4*(10+2*h)+8
    assert 4*bits(1+256*n*n)+8 <= checks
    bus = 1+5*(1+addr+checks+B)
    probe = (2*h+1)*(1+3*W)+addr+B+1
    cell = 3*h+(3*h+h+2)+4*(B+1)*(h+1)+addr+B+1
    constant = 2*checks+(2*B+1)*price(B)*bus+2*(addr+3*h+1)
    fixed = setup_cap(h, B)+probe+h*(addr+h+1)+4*(constant+1+3*W)+2
    bound = fixed+h*(cell+probe)+16*h*(8*B+148000)*price(B)*bus
    actual = open_row(n, b, w, a)
    assert actual <= bound
    return actual, bound


def leaf_cap(n, b, B, alpha, k, count, j, stats):
    h, d = bits(n), c(n)
    R = 1+k*h
    L = h+R*(j+1)
    selector = j*L+j//2*2*L*L+2*L
    path = 3+h+h*(2*R*(2+h*(4*R+1))+4*R*R+2*R)
    visits = j+3+h*(2*(10*j+20)*R**j+3)
    column = 73*4**3*price(B)+2*(B+1)*(2*B+1)
    bus = 1+5*(1+alpha+B)
    size, fee, actual, _, _ = leaf(n, d, b, alpha, 1, k, count, j)
    assert size <= L and fee <= selector and actual <= path
    assert walk(1, d, b, 1+k*d, j) <= visits*column
    assert 1+5*(1+(alpha+b)//(b+1)) <= bus
    stats['leaf_caps'] += 1
    return (count*path*2*(B+1)*(2*B+1)+visits*column)*bus+4*selector


def query(n, b, M, alpha, m, p, residue, B, inject, stats):
    h = bits(n)
    x = max(b, auxiliary(n, h))
    assert x <= B and setup_row(n, x, False) <= setup_cap(h, B)
    cost = setup_cap(h, B)+(m+2)*4*(residue+1)*bits(M)
    if inject:
        assert p == m
        fees = [leaf_cap(n, x, B, alpha, 1, j, j, stats) for j in range(p+1)]
        mul, add = 4*(residue+1)*residue, 2*(residue+1)
        scalar = overhead = 0
        for j in range(p):
            scalar += j*(j*mul+scalar+add)+mul+add
            overhead = (j+1)*overhead+j*j+j+1
        cost += branches(fees)+scalar+3*overhead*(residue+alpha+1)
    else:
        cost += leaf_cap(n, x, B, alpha, m, m, p, stats)
    _, row = field(n, b, M, alpha, m, p, 1, 1, inject, stats)
    assert row <= cost
    return row, cost


def transport(b, t, B, T):
    """Restore the first bus in the shared fee before widening."""
    k, K = b*t+1, B*T+1
    _, shared, each = crt(b, k, t, 1)
    bank = T*(14*B*T+4*B+6)+5*B+6
    mul, bus = 4*(B+1)*B, K+3*B+1
    common = 8*(B+1)*K+2*B*mul+2*K*(B+1)
    local = 4*(B+1)*K+4*(B+1)+2*mul+2*K*B+K
    shared_cap = T*common+bank+K+T*2*K
    each_cap = T*local+3*K+T*2*K+T*bus
    _, net, unit = crt(B, K, T, 2)
    assert net+T*bus == shared_cap and unit == each_cap
    assert shared <= shared_cap and each <= each_cap
    return shared, each, shared_cap, each_cap


def profile_io(n, e, M, alpha, p, trials):
    h, d, u, cells = bits(n), c(n), bits(M), (p+2)*n
    transfer = 2*h+1
    survey = ((n+e)*(3*(d+1)+1)+n*(d+2)+n*(3*transfer+d+2)
              +e*(3*transfer+2*h+1))
    survey_cap = (n+e)*(3*(h+1)+1)+n*(h+2)+n*(3*transfer+h+2)+e*(3*transfer+2*h+1)
    probe = cells*(alpha+u+2+u+1)+1
    guard = (p+2)*(n+1)+1
    site = n*(2*transfer+5*h+4)+h+1+(p+2)*(5*n+1)
    tests = p*p*n*(2*(2*(u+u)*u+(u+u))+2*(u+u))
    assert tests == p*p*n*8*u*(u+1)
    cursor, port = bits(cells), bits(p+2)+h
    front = probe+guard+survey+site+tests+cells*(2*cursor+1)
    front_cap = probe+guard+survey_cap+site+tests+cells*(2*port+1)
    out = bits((n*M)**(p+2))
    send = cells*(2*(cursor+out+2)+3*cursor+1)+cursor+1
    dense = cells*(2*(port+trials+2)+3*port+1)+port+1
    assert survey <= survey_cap and cursor <= port and front <= front_cap
    assert out <= trials and send <= dense
    return front, send, front_cap, dense


def compare(n, e, M, alpha, A, p, m, ranks, stats):
    h, d = bits(n), c(n)
    a, addr = max(alpha, bits(1+(d+256)*n*n)), max(alpha, 9+3*h)
    assert bits(d*n*n) <= 3*h and a <= addr
    b, t, S, F, residue, trials, screen_cap, final_cap = screen(n, M, m, stats)
    B = max(residue, 2*h+22)
    inputs = (2+m)*(bits(M)+1+a+1+b+a+1)
    input_cap = (2+m)*(bits(M)+1+addr+1+residue+addr+1)
    assert inputs <= input_cap
    prices = [query(n, b, M, alpha, m, p, residue, B, False, stats)]
    if m == p and M:
        prices.append(query(n, b, M, alpha, m, p, residue, B, True, stats))
        shared, each, shared_cap, each_cap = transport(b, t, residue, trials)
        front, send, front_cap, dense = profile_io(n, e, M, alpha, p, trials)
        stats['profile_widths'] += 1
    for r in ranks:
        T = scale(r, p)
        E, H, incidence, host_cap, w, W = preparation(n, e, r, T, A, a, b, addr, B)
        O, open_cap = opening(n, b, w, a, B, W, addr)
        stats['hosts_and_openings'] += 1
        for inject, (Q, query_cap) in enumerate(prices):
            row = H+t*(O+inputs+Q)+S
            total = e*r*E+(n+1)*T*row+F
            row_cap = host_cap+trials*(open_cap+input_cap+query_cap)+screen_cap
            estimate = e*r*incidence+(n+1)*T*row_cap+final_cap
            assert row <= row_cap and total <= estimate
            stats['injections' if inject else 'paths'] += 1
            if inject and M == 1:
                divisor = 2*factorial(p)
                division = (1+d*(2+p))*(c(divisor)+1)
                allowance = (1+h*(2+p))*(bits(divisor)+1)
                assert division <= allowance and total+division <= estimate+allowance
                stats['copies'] += 1
            if inject and (n, e, M, r, p) == (5, 20, 3, 2, 3):
                print('injection example', dict(fast=total, estimate=estimate, host=host_cap,
                                                 screen=screen_cap, query=query_cap))
            if inject:
                fixed = e*r*E+(n+1)*T*(H+S+t*O)+shared
                unit = (n+1)*T*t*(inputs+Q)+each
                fixed_cap = e*r*incidence+(n+1)*T*(host_cap+screen_cap+trials*open_cap)+shared_cap
                unit_cap = (n+1)*T*trials*(input_cap+query_cap)+each_cap
                assert fixed <= fixed_cap and unit <= unit_cap
                stats['pin_coefficients'] += 1
                # Synthetic support caps and arbitrary affine arguments, including
                # zero where the actual joint solver would be bypassed.
                arcs = min(e, n*(n-1))
                filtered = 2*min(n, arcs//p)+(p//2)*min(n, arcs)
                raw = 2*min(n, e//p)+p*min(n, e)
                assert filtered <= raw <= (2+p)*n
                for z in sorted({0, 1, filtered, raw, (2+p)*n}):
                    previous = front+fixed+z*unit+send
                    bound = front_cap+fixed_cap+z*unit_cap+dense
                    assert previous <= bound
                    stats['profile_budgets'] += 1
                    if (n, e, M, r, p, z) == (5, 20, 3, 2, 3, raw):
                        print('profile example', dict(pins=z, previous=previous, estimate=bound,
                                                      fixed=fixed_cap, marginal=unit_cap))


def main():
    stats = Counter()
    orders = (0, 1, 2, 3, 5, 7, 8, 9, 31, 32, 33, 257, 65537, 2**63-1, 2**63, 2**63+1)
    ranks = (1, 2, 3, 4, 7, 8, 9, 31, 32, 33, 257)
    for n, p in product(orders, range(3, 9)):
        settings = ((0, 0, 0, 0), (n, 1, 0, 31), (n*(n-1), 3, 16, 12),
                    (3*n*n, 257, 64, 128), (2**160+1, 2**80+1, 257, 3))
        for (e, M, alpha, A), m in product(settings, (0, p, 2*p+1)):
            compare(n, e, M, alpha, A, p, m, ranks, stats)
    print('width bounds', dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
