"""Compare compact relocation and retry with a list of guarded words."""
from collections import Counter
from itertools import product

from check_destination import expected
from check_flat import Columns, boot, dirty
from check_pages import decode, width
from check_pool import signed
from check_slab import bits
from check_supply import pack_graph


def move_gate(src, dst):
    meter = Columns()

    def shorter(x, y):
        return meter.before(max(x.bit_length(), y.bit_length()), x, y)

    if shorter(dst.m, src.m):
        return False, meter.count
    if not shorter(dst.c, src.c):
        return True, meter.count
    fits = not meter.before(src.d, dst.c, src.walk(meter))
    return fits, meter.count


def relocate(src, dst):
    live = 0
    for j in range(src.m):
        length = src.length(j)
        dst.put(dst.k+j*dst.d, dst.d, length)
        live += length
    for j in range(live):
        dst.put(dst.base+j, 1, src.get(src.base+j, 1))


def fresh(m, c, k):
    end = k+m*c.bit_length()+c
    return boot(dirty(end.bit_length()), k, m, c)


def image(words, pool, old):
    cells = b''.join(bits(w, pool.d) for w, _ in words)
    payload = b''.join(bits(z, w) for w, z in words)
    assert pool.ram == old[:pool.k]+cells+payload+old[pool.base+len(payload):]


def reads(words, pool, stats):
    for i, (w, z) in enumerate([*words, (0, 0)]):
        requests = range(pool.c+2) if pool.c <= 5 else (w, w+1)
        for v in requests:
            assert pool.read(i, v) == (z if w and w == v else None)
            stats['reads'] += 1


def checked(src, dst, words, stats):
    old, new = bytes(src.ram), bytes(dst.ram)
    p, q = src.probes, dst.probes
    m, c, s, d = src.m, src.c, dst.m, dst.c
    used = sum(w for w, _ in words)
    scan = m <= s and d < c
    columns = max(s, m).bit_length() + (m <= s)*max(c, d).bit_length()
    columns += scan*(m*(src.a+src.d)+src.d)
    ok = m <= s and used <= d
    assert move_gate(src, dst) == (ok, columns)
    assert src.probes-p == scan*m*src.d and dst.probes == q
    assert src.ram == old and dst.ram == new
    stats['trials'] += 1
    if not ok:
        stats['short_table' if s < m else 'short_payload'] += 1
        return None
    relocate(src, dst)
    assert src.probes-p == (1+scan)*m*src.d + used
    assert dst.probes-q == m*dst.d + used and src.ram == old
    reference = [*words, *[(0, 0)]*(s-m)]
    image(reference, dst, new)
    reads(reference, dst, stats)
    stats['moves'] += 1
    stats['narrower'] += dst.d < src.d
    stats['wider'] += dst.d > src.d
    stats['exact'] += used == d
    return reference


def cases():
    stats = Counter()
    for m, c in product(range(4), range(5)):
        for lengths in product(range(c+1), repeat=m):
            used = sum(lengths)
            if used > c:
                continue
            for values in product(*(range(1 << w) for w in lengths)):
                words = list(zip(lengths, values))
                src = fresh(m, c, used % 3)
                # Stale ones beyond the live prefix must stay in the old bank.
                src.put(src.base, c, (1 << c)-1)
                offset = src.base
                for i, (w, z) in enumerate(words):
                    src.put(src.k+i*src.d, src.d, w)
                    src.put(offset, w, z)
                    offset += w
                stats['sources'] += 1
                gap = lengths.index(0) if 0 in lengths else m
                for s, d in product(range(5), range(6)):
                    dst = fresh(s, d, (c+d) % 4)
                    ref = checked(src, dst, words, stats)
                    if ref is None:
                        continue
                    old, before = bytes(dst.ram), dst.probes
                    request = min(2, max(1, d-used))
                    z = (1 << request)-1
                    result = dst.insert(request, z)
                    assert dst.probes-before <= 3*s*dst.d + 2*d
                    if gap < s and used+request <= d:
                        assert result == gap
                        ref[gap] = (request, z)
                        image(ref, dst, old)
                        reads(ref, dst, stats)
                        stats['retries'] += 1
                        stats['first_extension'] += gap == m
                    else:
                        assert result is None and dst.ram == old
                        stats['refused_insertions'] += 1
    return stats


def check_page(n, rows, p, word, stats):
    headers, data, h, d, ticket = decode(n, word)
    start, stop, (e, u), peak = ticket
    assert start == (0, 0) and stop == (e, u)
    assert h == (1 << e)-1 and d == (1 << u)-1
    lo, jobs = 0, []
    for x, y, hi in headers[:e]:
        assert lo <= hi <= u
        jobs.append((x, y, list(reversed(data[lo:hi]))))
        lo = hi
    assert lo == u and jobs == expected(n, rows, p)
    assert peak == max((1+len(xs) for _, _, xs in jobs), default=0)
    signed(rows, p, jobs, stats)


def suspended():
    """Move a live page twice and check its signed output by enumeration."""
    stats = Counter()
    for n, p, sparse in product(range(7), range(5), (False, True)):
        rows = [[y for y in reversed(range(n)) if y != x and
                 (not sparse or (x+2*y) % 3)]*2 for x in range(n)]
        w, z = width(n), pack_graph(rows, p)
        src = fresh(2, w+1, 3)
        assert src.insert(1, 1) == 0 and src.insert(w, z) == 1 and src.drop(0)
        assert src.insert(3, 5) is None
        mid = fresh(3, 2*w+4, 2)
        ref = checked(src, mid, [(0, 0), (w, z)], stats)
        assert mid.insert(3, 5) == 0 and mid.read(1, w) == z and mid.drop(0)
        dst = fresh(3, w, 5)
        assert checked(mid, dst, ref, stats) == ref
        word = dst.read(1, w)
        assert word == z and dst.drop(1)
        check_page(n, rows, p, word, stats)
        stats['calls'] += 1
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print('relocation', dict(cases()))
    print('suspended', dict(suspended()))
