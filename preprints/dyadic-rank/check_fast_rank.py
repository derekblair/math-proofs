"""Compare explicit charges and their factored bounds. No Lean or large arrays."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import prod
from random import Random

from check_archive import check as archive_check
from check_archive import check_streams
from check_archive import c, divisor_costs, marking, search, setup, vote, width
from check_opening import opening_bound
from check_rank_scale import branches, leaf, scale, walk


def setup_row(n, B, padded):
    size, factor = (1 << c(n), 168) if padded else (n, 152)
    N = search(size+18)
    row = factor*(c(size+19)+1)*(2*c(2*N+3)*(c(N)+2)+B+1)+B+1+setup(B)
    assert marking(N)+(N+1)*(B+1)+setup(B) <= (n+1)*row
    return row


@lru_cache(4096)
def panel(n, r):
    """Ballot rate at twice the rank and board rate at the rank itself."""
    W, d = max(1, n), 2*r
    h, k, b = c(n), c(W+1), width(d, W)
    B = max(b, c(search((1 << c(d))+18)))
    inverse = 3*setup_row(d, B, True)+(8*B+148000)*49*(4*B+2)*(B+1)
    ballot = 4*(4*(b+1)*k+b+1)+5*c(d+1)+inverse
    logs, key = c(d)+h+2, 2*k+2
    original = logs*vote(d, W)+(1+4*r)*key
    row = logs*ballot+5*key
    base = divisor_costs(0, W)[0]
    div = divisor_costs(r, W)[1]
    rate, rem = divmod(div, 48**(c(r)//2))
    assert rem == 0
    return original, row, base, div, 7*rate


def host(n, e, r, T, A, a, b):
    h, k, L = c(n), c(max(1, n)+1), c(c(n)*n*n+1)
    side = 1 << h
    directory = 2*(side-1)
    heap = (h+1)*((n+e)*(4*h+2)+n*(2*h+1))+directory
    w = c(n+heap+1)
    traffic = 1+3*w
    route_entry = (h+1)*(4*h+2)*traffic
    route_row = ((h+1)*(6*h+3)+4)*traffic
    assert heap*traffic <= e*route_entry+(n+1)*route_row
    ceil = (n+1)*(2*h+2)
    N = search(ceil)
    pad = 8*(2*h+3)*(c(ceil+1)+1)
    bank = marking(N)+((c(N)+4)*N+3)*(1+2*c(2*N+3))
    bank_row = 2*c(2*N+3)*(c(N)+2)*pad+((c(N)+4)*pad+3)*(1+2*c(2*N+3))
    assert N <= (n+1)*pad and bank <= (n+1)*bank_row
    v, vrow, base, div, drow = panel(n, r)
    assert 48**(c(r)//2) <= 7*T and 48**(c(2*r)//2) <= 49*T
    assert v <= T*vrow and div <= T*drow
    arc = ((h+1)*2*r+r)*(h+1)*(traffic+k+1)
    entry = route_entry+(2*h+3)*(h+1)*(traffic+k+1)
    node = 2*arc+(h+1)*v+div+h+r*k
    node_row = 2*(entry-route_entry)+(h+1)*vrow+drow+h+k
    head = base+(c(r+1)+h)*(r+1)+2+traffic
    head_row = base+2*(c(r+1)+h)+2+traffic
    assert node <= T*node_row and head <= T*head_row
    save = heap*traffic+bank+e*arc+h*n*node+directory*head
    save_row = route_row+bank_row+h*node_row+4*head_row
    assert save <= e*r*entry+(n+1)*T*save_row
    W, wr = h*h*n+3*side-2, h*h+6
    framed = 3*h*5200*(c(W)+2)**2+4*h+1
    tree, tree_row = framed*W+side*(10*A+2), framed*wr+20*A+4
    assert tree <= (n+1)*tree_row
    copy = a+k+1+L+k+1+3*L+1
    direct = L+1+4*(a+L+1)+L
    writer, writer_row = h*n*r*copy+directory*direct, h*copy+4*direct
    reserve = directory*2*(L+1)+3*a+1
    reserve_row = 8*(L+1)+3*a+1
    B = max(b, c(search(side+18)))
    fill = 3*a+2+(h*n*r+1+256*n*r)*(B+3*a+2)
    fill_row = 3*a+2+(h+257)*(B+3*a+2)
    assert writer <= (n+1)*T*writer_row and reserve <= (n+1)*reserve_row
    assert fill <= (n+1)*T*fill_row
    fee = save+tree+writer+reserve+fill
    row = save_row+tree_row+writer_row+reserve_row+fill_row
    assert fee <= e*r*entry+(n+1)*T*row
    return fee, entry, row, w


def screening(n, L, t, q, stats):
    """Test powers of two as divisors via their lengths, including the largest."""
    cap = search(t+L*n)
    U = 8*(t+L+1)*(c(t+L*n+1)+1)
    X = L+1+2*((U+1)*c(cap+1)+1)
    divider = 187200*X*(c(36*(n+1)*X)+2)**2+3044*X
    row = 2*c(2*cap+3)*(c(cap)+2)*U+(8*c(cap+1)+43)*divider
    assert q <= t and cap <= (n+1)*U
    costs = []
    for ell in sorted({0, L*n//2, max(0, L*n-1), L*n}):
        N = search(q+ell)
        x = ell+1+2*((N+1)*c(N+1)+1)
        assert N <= cap and x <= (n+1)*X
        cost = marking(N)+(8*c(N+1)+43)*(5200*(36*x)*(c(36*x)+2)**2+3044*x)
        assert cost <= (n+1)*row
        stats['screen_sizes'] += 1
        costs.append(cost)
    return max(costs), row


def open_row(n, b, w, a):
    d = c(n)
    B = max(b, c(search((1 << d)+18)))
    advance = 4*c(2+256*n*n)+8
    L, k = c(d*n*n+1), c(max(1, n)+1)
    probe = (2*d+1)*(1+3*w)+B+a+1
    cell = L+(k+L+1)+4*(B+1)*k+B+a+1
    price = (4*B+2)*(B+1)*(1+5*(1+(a+advance+B)//(B+1)))
    constant = 2*advance+(2*B+1)*price+2*(L+a+1)
    fixed = setup_row(n, B, True)+probe+d*(d+a+1)+4*(constant+1+3*w)+2
    return fixed+d*(cell+probe)+16*d*(8*B+148000)*price


def field(n, b, M, alpha, m, p, r, T, inject, stats):
    d, N = c(n), search(n+18)
    B = max(b, c(N))
    input_row = (2+m)*4*(b+1)*c(M+1)
    base = marking(N)+(N+1)*(B+1)+setup(B)+n*input_row
    row = setup_row(n, B, False)+input_row

    def charge(k, count, j):
        full = leaf(n, d, B, alpha, r, k, count, j)[-1]
        _, fee, path, _, unit = leaf(n, d, B, alpha, 1, k, count, j)
        rounded = walk(1, d, B, 1+d*k, j)
        one = (count*path*2*(B+1)*(2*B+1)+rounded)*(1+5*(1+(alpha+B)//(B+1)))+4*fee
        assert full <= T*unit and unit <= (n+1)*one
        stats['leaf_rows'] += 1
        return full, one

    if inject:
        def scalar(z):
            price = ops = 0
            mul, add = 4*(b+1)*b, 2*(b+1)
            for j in range(p):
                price += j*(j*z*mul+price+add)+mul+add
                ops = (j+1)*ops+j*j*z+j+1
            return price+3*ops*(b+alpha+1)

        assert scalar(n) <= (n+1)*scalar(1)
        fees = [charge(1, j, j) for j in range(p+1)]
        old, new = (branches(xs) for xs in zip(*fees))
        base += scalar(n)
        row += scalar(1)
    else:
        old, new = charge(m, m, p)
    assert base+old <= (n+1)*T*(row+new)
    return base+old, row+new


def check(n, e, M, alpha, A, p, r, m, stats):
    d, T = c(n), scale(r, p)
    t, q = 2+(d+c(M))*(2+m), c(2*(n*M)**(2+m)+1)
    L = 2*d*d
    a = max(alpha, c(d*n*n+2+256*n*n))
    b = c(search(t+L*n))
    k = b*t+1
    H, E, h, w = host(n, e, r, T, A, a, b)
    S, screen = screening(n, L, t, q, stats)
    O, opening = opening_bound(n, b, w, a, r)[0], open_row(n, b, w, a)
    assert O <= (n+1)*T*opening
    I = (2+m)*(c(M+1)+1+a+1+b+a+1)
    mul = 4*(b+1)*b
    fee = 12*(b+1)*k+4*(b+1)+(2*b+2)*mul+2*k*b+k+2*k*(b+1)

    def tape(z):
        return z*(3*b+4*c(z+1)+7)+c(z+1)+2

    assert q <= t and tape(q) <= tape(t)
    for inject in ([False, True] if m == p and M >= 1 else [False]):
        Q, unit = field(n, b, M, alpha, m, p, r, T, inject, stats)
        cost = H+q*(O+n*I+Q)+q*fee+k+S+tape(q)
        bound = e*r*E+(n+1)*T*(h+t*(opening+I+unit)+screen)+t*fee+k+tape(t)
        assert cost <= bound
        stats['injections' if inject else 'paths'] += 1
        if inject:
            if (n, e, M, alpha, A, p, r) == (5, 20, 3, 16, 12, 3, 2):
                print(dict(n=n, e=e, M=M, alpha=alpha, A=A, p=p, r=r, T=T, q=q, t=t,
                           cost=cost, bound=bound, host=H, host_bound=e*r*E+(n+1)*T*h))
            # Identical recovery and delivery fees cancel at the actual q.
            for s in sorted({0, 1, n, (2+p)*n}):
                joint = H+S+q*(O+s*(n*I+Q))
                limit = e*r*E+(n+1)*T*(h+screen+q*(opening+s*(I+unit)))
                assert joint <= limit
                stats['pins'] += 1


def graph_sample():
    """Check the screen at actual board divisors and compare signed values separately."""
    rng, totals, checks, ranks = Random(76182), Counter(), Counter(), Counter()
    for n, symmetric, density in product(range(9), (False, True), range(4)):
        graph = [[] for _ in range(n)]
        for x, y in product(range(n), repeat=2):
            if x == y or (symmetric and x > y):
                continue
            if rng.randrange(3) < density:
                graph[x].extend([y]*rng.randint(1, 3))
                if symmetric:
                    graph[y].append(x)
        order, boards = rng.sample(range(n), n), []
        archive_check(graph, order, 16, boards)
        totals.update(check_streams(graph, order, rng, symmetric))
        r = max([1]+[len(item[3][0]) for item in boards])
        ranks[r] += 1
        D = prod(item[2] for item in boards)
        L = 2*c(n)**2
        assert c(D) <= L*n
        q, t = c(2*(3*n)**5+1), 2+(c(n)+c(3))*5
        N = search(q+c(D))
        X = c(D+1)+2*((N+1)*c(N+1)+1)
        fee = marking(N)+(8*c(N+1)+43)*(187200*X*(c(36*X)+2)**2+3044*X)
        assert fee <= screening(n, L, t, q, checks)[0]
        check(n, sum(map(len, graph)), 3, 16, 12, 3, r, 3, checks)
    print('graph sample', dict(totals), 'ranks', dict(ranks))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    shows = Counter()
    hosts = (0, 1, 2, 3, 5, 7, 8, 9, 31, 32, 33, 257, 65537)
    ranks = (1, 2, 3, 4, 5, 7, 8, 9, 31, 32, 33, 243, 257)
    for n, r, p in product(hosts, ranks, range(3, 9)):
        settings = ((0, 0, 0, 0), (n, 1, 0, 31), (n*(n-1), 3, 16, 12), (3*n*n, 257, 64, 128))
        for e, M, alpha, A in settings:
            for m in (0, p, 2*p+1):
                check(n, e, M, alpha, A, p, r, m, shows)
                shows['host_budgets'] += 1
    print(dict(shows))
    graph_sample()
