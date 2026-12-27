"""Bounded checks of first fit with arbitrary runs and two provisioned banks."""
from collections import Counter
from itertools import product


def capacity(m, limit):
    return m*limit + max(m-1, 0)*max(limit-1, 0)


def fill(width, payload, count):
    assert count < 1 << width
    cost = 2*width+1 + width
    i = 0
    while i < count:
        cost += width+1 + (payload+width+1) + width
        i = (i+1) % (1 << width)
        assert i > 0
    cost += width+1
    assert cost == count*(3*width+payload+2)+4*width+2
    return cost


def select(book, ticket):
    m = len(book)
    d = m.bit_length()
    cost = 2*d+1 + d
    j = 0
    while j < m:
        cost += d+1 + (ticket+d+1) + 1
        if book[j] is None:
            break
        cost += d
        j = (j+1) % (1 << d)
        assert j > 0
    else:
        cost += d+1
    cost += 1
    limit = m*(3*d+ticket+3)+4*d+3
    assert cost <= limit and (cost == limit) == (j == m)
    assert j == next((i for i, t in enumerate(book) if t is None), m)
    return j, cost


def provision(n, m, e, u):
    g = n.bit_length()
    ticket = 1+15*g+(n+1).bit_length()
    h, a = capacity(m, e), capacity(m, u)
    if h >= 1 << (2*g) or a >= 1 << (3*g):
        return None
    bits = g*(5*h+a)+h+a+m*ticket
    cost = g+1 + fill(2*g, 1, h) + fill(3*g, 1, a) + fill(m.bit_length(), ticket, m)
    if n:
        cost += fill(2*g, 5*g, h) + fill(3*g, g, a)
    else:
        assert h == a == 0
    for mask in range(1 << m):
        select([True if mask & (1 << i) else None for i in range(m)], ticket)
    return h, a, bits, cost


def plans():
    stats = Counter()
    for n, m, e, u in product(range(9), range(5), range(5), range(5)):
        fits = provision(n, m, e, u) is not None
        assert fits == (capacity(m, e).bit_length() <= 2*n.bit_length() and
                        capacity(m, u).bit_length() <= 3*n.bit_length())
        stats['fit' if fits else 'overflow'] += 1
    for n in range(17):
        assert provision(n, 1, n*n, n**3)[:2] == (n*n, n**3)
    assert provision(5, 3, 2, 3) == (8, 13, 327, 1567)
    assert select([True, None, True], 49) == (1, 122)
    assert select([True]*3, 49) == (3, 185)
    print('port checks', dict(stats))


def check_bank(cap, runs, k):
    """Compare the forward scan with all legal starts and their obstructions."""
    bits = [False]*cap
    blocked = set()
    bound = k
    for x, size in runs:
        assert 0 <= x <= x+size <= cap and not any(bits[x:x+size])
        bits[x:x+size] = [True]*size
        if k and size:
            blocked.update(range(max(0, x-k+1), x+size))
            bound += size+k-1
    starts = range(cap-k+1)
    assert len(blocked) <= bound-k
    assert blocked.intersection(starts) == {x for x in starts if any(bits[x:x+k])}
    base = reads = 0
    while base+k <= cap and reads < base+k:
        if bits[reads]:
            base = reads+1
        reads += 1
    result = base if base+k <= cap else None
    assert result == next((x for x in starts if x not in blocked), None)
    assert reads <= min(cap, bound, (sum(bits)+1)*k)
    assert result is None or reads == result+k
    assert bound > cap or result is not None
    return result


def layouts(cap, start=0):
    """All ordered, disjoint positive runs, including touching runs."""
    yield ()
    for x in range(start, cap):
        for end in range(x+1, cap+1):
            for rest in layouts(cap, end):
                yield ((x, end-x),) + rest


def sharp():
    # A gap of k-1 before each run and one final gap of length k.
    count = 0
    for r in range(4):
        for sizes in product(range(1, 5), repeat=r):
            for k in range(1, 5):
                end, runs = 0, []
                for size in sizes:
                    runs.append((end+k-1, size))
                    end += k-1+size
                if all(size == k for size in sizes):
                    assert end+k == capacity(r+1, k)
                assert check_bank(end+k, runs, k) == end
                assert check_bank(end+k-1, runs, k) is None
                count += 1
    print('sharp pairs', count)


def explore(m, limits, stats):
    """Visit each reachable table once. Each slot stores two (base, size) pairs."""
    pending, seen = [(None,)*m], set()
    requests = list(product(*(range(limit+1) for limit in limits)))
    while pending:
        book = pending.pop()
        if book in seen:
            continue
        seen.add(book)
        stats['states'] += 1
        j, _ = select(book, 49)
        for i, ticket in enumerate(book):
            if ticket is not None:
                pending.append(book[:i] + (None,) + book[i+1:])
                stats['releases'] += 1
        if j == m:
            stats['full_rejections'] += len(requests)
            continue
        for request in requests:
            new = []
            for bank, k in enumerate(request):
                runs = [t[bank] for t in book if t is not None]
                cap = capacity(m, limits[bank])
                assert k + sum(size+k-1 for _, size in runs if size) <= cap
                base = check_bank(cap, runs, k)
                assert base is not None
                new.append((base, k))
            pending.append(book[:j] + (tuple(new),) + book[j+1:])
            stats['acquisitions'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    plans()
    results = Counter(check_bank(c, runs, k) is not None
                      for c in range(8) for runs in layouts(c) for k in range(9))
    print('arbitrary layouts', dict(success=results[True], failure=results[False]))
    sharp()
    stats = Counter()
    for m in range(3):
        for limits in ((0, 0), (0, 2), (1, 1), (1, 2), (2, 3)):
            explore(m, limits, stats)
    explore(3, (1, 1), stats)
    print('two banks', dict(stats))
