"""Check the blocked field and repeated signed budgets with integer intervals."""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product

from check_archive import c, marking, search, setup
from check_opening import opening_bound


@lru_cache(2048)
def fifth(x):
    """Integer Newton iteration, certified by the two neighboring fifth powers."""
    a = 1 << ((x.bit_length()+4)//5)
    while a**5 > x:
        a = (4*a + x//a**4)//5
    assert a**5 <= x < (a+1)**5
    return a


def scale(r, p):
    x = r**(5*p-p//2)
    a = fifth(x)
    s = a + int(a**5 != x)
    assert (s-1)**5 < x <= s**5 and r*r <= s
    if p == 3:
        assert (s-1)**5 < r**14 <= s**5
    assert (12**(c(r)//2))**5 <= (2*r)**9 and 12**(c(r)//2) <= 4*s
    return s


def walk(n, d, B, R, j):
    """Bound both radicals at denominator D and require the same ceiling."""
    D = 1 << 256
    x = fifth(R**(5*j-j//2)*D**5)
    y = fifth(4**14*D**5)
    op = 2*(B+1)*(2*B+1)

    def rounded(e):
        traversal = (j+3)*D + d*(2*(10*j+20)*(x+e)+3*D)
        rate = 73*(y+e)*(4*B*(B+1)+2*(B+1)) + op*D
        return (n*traversal*rate + D*D-1)//(D*D)

    lo = rounded(0)
    assert lo == rounded(1)
    return lo


def leaf(n, d, B, alpha, r, k, m, j):
    R = r+k*(d*r)
    L = n.bit_length()+R.bit_length()*(j+1)
    fee = j*L + j//2*(2*L*L) + 2*L
    level = 2*R*(2+d*(4*R+1))+4*R*R+2*R
    path = 1+d*r+2+d*level
    x = 1+k*d
    assert path == 3+(d+d*(6+2*d)*x)*r + d*(8*d+4)*x*x*r*r
    cols = walk(n, d, B, R, j)
    factor = 1+5*(1+(alpha+B)//(B+1))
    total = (m*n*path*2*(B+1)*(2*B+1)+cols)*factor + 2*(2**d-1)*fee
    return L, fee, path, cols, total


@lru_cache(None)
def cycles(p):
    """Independent multiplicities of the injection leaves by survivor count."""
    counts = [0]*(p+1)
    for perm in permutations(range(p)):
        seen, num = set(), 0
        for i in range(p):
            if i not in seen:
                num += 1
                while i not in seen:
                    seen.add(i)
                    i = perm[i]
        counts[num] += 1
    return counts


def branches(values):
    p = len(values)-1
    row = values
    for i in reversed(range(p)):
        row = [y+i*x for x, y in zip(row, row[1:])]
    assert row[0] == sum(x*y for x, y in zip(cycles(p), values))
    return row[0]


def repeated(n, d, b, alpha, M, m, r, s, field, unit, pins):
    """Use raw entry count n*(n-1) for the arena word and the RAM address floor."""
    addr = max(alpha, c(d*n*n+2+256*n*n))
    S = 1 << d
    w = c(n+(d+1)*(n*n*(4*d+2)+n*(2*d+1))+2*(S-1)+1)
    N = search(S+18)
    B, L, k = max(b, c(N)), c(d*n*n+1), c(max(1, n)+1)
    T, move = B+addr+1, 4*c(2+256*n*n)+8
    probe = (2*d+1)*(1+3*w)+T
    cell = L+(k+L+1)+4*(B+1)*k+T
    price = 2*(B+1)*(2*B+1)
    factor = 1+5*(1+(addr+move+B)//(B+1))
    constant = 2*move+(2*B+1)*price*factor+2*(L+addr+1)
    search_unit = 168*(c(S+19)+1)*(2*c(2*N+3)*(c(N)+2)+B+1)+B+1+setup(B)
    fixed = search_unit+probe+d*(d+addr+1)+4*(constant+1+3*w)+2
    linear = d*(cell+probe)
    products = d*4*(8*B+148000)*price*factor
    open_unit = (n+1)*(fixed+linear+4*products)
    opening = opening_bound(n, b, w, addr, r)[0]
    assert opening <= s*open_unit
    traffic = (2+m)*n*(c(M+1)+1+addr+1+b+addr+1)
    requests = c(2*(n*M)**(2+m)+1)
    # Cancel all shared costs. Each prime opens once, even with many pins.
    previous = requests*(opening+pins*(traffic+field))
    bound = requests*s*(open_unit+pins*(traffic+unit))
    assert previous <= bound
    return previous, bound


def check(n, M, alpha, p, r, m, stats):
    d, s = c(n), scale(r, p)
    b = c(search(2+(d+c(M))*(2+m)+2*d*d*n))
    N = search(n+18)
    B = max(b, c(N))
    startup = marking(N)+(N+1)*(B+1)+setup(B)
    common = startup+(2+m)*n*4*(b+1)*c(M+1)

    def pair(k, count, j):
        ref, test = (leaf(n, d, B, alpha, t, k, count, j) for t in (1, r))
        for a, z, factor in zip(ref, test, (r, r*r, r*r, s, s)):
            assert z <= factor*a
        assert r**(5*j-j//2) <= s**5
        stats['leaf_pairs'] += 1
        return ref[-1], test[-1]

    def compare(kind, ref, test, pins=1):
        assert test <= s*ref
        cost, bound = repeated(n, d, b, alpha, M, m, r, s, test, ref, pins)
        stats[kind] += 1
        if (n, M, alpha, p, r, m) == (5, 3, 16, 3, 2, 3):
            print(kind, dict(b=b, B=B, scale=s, pins=pins, field=test, unit=ref,
                             scaled=s*ref, repeated=cost, bound=bound))

    compare('paths', *(common+x for x in pair(m, m, p)))
    if m == p:
        ops = price = 0
        mul, add = 4*(b+1)*b, 2*(b+1)
        for j in range(p):
            ops = (j+1)*ops+j*j*n+j+1
            price += j*(j*n*mul+price+add)+mul+add
        common += price+3*ops*(b+alpha+1)
        leaves = [pair(1, j, j) for j in range(p+1)]
        ref, test = (common+branches(row) for row in zip(*leaves))
        compare('injection', ref, test)
        for pins in sorted({0, n, n*(p+2)}):
            compare('joint', ref, test, pins)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    counts = Counter()
    hosts = (0, 1, 2, 3, 5, 7, 8, 9, 31, 32, 33, 257, 65537)
    ranks = (1, 2, 3, 4, 5, 7, 8, 9, 31, 32, 33, 243, 257)
    for n, (M, alpha), p, r in product(hosts, ((1, 0), (3, 16), (257, 64)), range(3, 9), ranks):
        for m in (0, p, 2*p+1):
            check(n, M, alpha, p, r, m, counts)
    print(dict(counts))
