"""Bounded bit-array regression for page placement, reuse and retirement."""
from collections import Counter
from itertools import permutations, product

from check_pages import decode, encode, width


class Slab:
    def __init__(self, n, m, base, dirty):
        self.n, self.m, self.base = n, m, base
        self.b, self.d = width(n), m.bit_length()
        self.ids = base + m*self.b
        self.cursor = self.ids + m*self.d
        self.end = self.cursor + self.d
        self.mem = bytearray(dirty)
        self.reads = self.writes = 0

    def load(self, start, size):
        assert self.base <= start <= start+size <= self.end <= len(self.mem)
        self.reads += size
        return sum(self.mem[start+j] << j for j in range(size))

    def put(self, start, size, word):
        assert self.base <= start <= start+size <= self.end <= len(self.mem)
        assert 0 <= word < 1 << size
        self.writes += size
        for j in range(size):
            self.mem[start+j] = (word >> j) & 1

    def boot(self):
        if self.end > len(self.mem):
            return None
        for i in range(self.m):
            self.put(self.base+i*self.b, self.b, 0)
            self.put(self.ids+i*self.d, self.d, i)
        self.put(self.cursor, self.d, 0)
        return self.end

    def claim(self, request):
        top = self.load(self.cursor, self.d)
        if top >= self.m:
            return None
        i = self.load(self.ids+top*self.d, self.d)
        addr = self.base+i*self.b
        h, a, f, g, t = decode(self.n, self.load(addr, self.b))
        assert f == g == 0 and t is None
        page = request or (h, a, 0, 0, ((0, 0), (0, 0), (0, 0), 0))
        self.put(addr, self.b, encode(self.n, page))
        self.put(self.cursor, self.d, top+1)
        return i

    def drop(self, i):
        addr = self.base+i*self.b
        h, a, _, _, t = decode(self.n, self.load(addr, self.b))
        if t is None:
            return False
        j = self.load(self.cursor, self.d)-1
        assert 0 <= j < self.m
        self.put(addr, self.b, encode(self.n, (h, a, 0, 0, None)))
        self.put(self.ids+j*self.d, self.d, i)
        self.put(self.cursor, self.d, j)
        return True

    def retire(self, frontier):
        if frontier == self.end and self.load(self.cursor, self.d) == 0:
            return self.base
        return None


def bits(value, size):
    assert 0 <= value < (1 << size)
    return bytes(map(int, format(value, f'0{size}b')[::-1])) if size else b''


def exercise(n, order, k, tail, stats):
    m = len(order)
    b, d = width(n), m.bit_length()
    span = m*(b+d)+d
    end = k+span
    dirty = bytes((j*j+j+1) % 7 < 4 for j in range(end+tail))
    if span:
        short = Slab(n, m, k, dirty[:end-1])
        assert short.boot() is None and short.mem == dirty[:end-1]
        assert short.reads == short.writes == 0
        stats['short'] += 1

    slab = Slab(n, m, k, dirty)
    free = list(reversed(range(m)))
    ids, words = list(range(m)), [0]*m
    e, u = n*n, n**3
    full = (tuple((x, y, (x*n+y+1)*n) for x, y in product(range(n), repeat=2)),
            tuple(j % n for j in range(u)), (1 << e)-1, (1 << u)-1,
            ((0, 0), (e, u), (e, u), n+1 if n else 0))
    presence = 15*n.bit_length()+(n+1).bit_length()
    payload = presence+1+e+u

    def check(reads, writes):
        assert (slab.reads, slab.writes) == (reads, writes)
        slab.reads = slab.writes = 0
        live = m-len(free)
        assert ids[live:] == free[::-1]
        image = b''.join(bits(z, b) for z in words)
        image += b''.join(bits(i, d) for i in ids) + bits(live, d)
        assert slab.mem == dirty[:k]+image+dirty[end:]
        stats['images'] += 1
        if live:
            # Resume even the pages held across another page's edit.
            for i, z in enumerate(words):
                if i not in free:
                    assert slab.load(k+i*b, b) == z
                    stats['resumes'] += 1
            assert slab.reads == live*b
            slab.reads = 0
            assert slab.retire(end) is None
            assert slab.reads == d and slab.writes == 0
            assert slab.mem == dirty[:k]+image+dirty[end:]
            slab.reads = 0
            stats['busy'] += 1

    def claim(request):
        i = slab.claim(request)
        if free:
            assert i == free.pop()
            words[i] = encode(n, request) if request else words[i] | (1 << presence)
            check(b+2*d, b+d)
            stats['claims'] += 1
        else:
            assert i is None
            check(d, 0)
            stats['full'] += 1

    def drop(i):
        if i in free:
            assert not slab.drop(i)
            check(b, 0)
            stats['idle'] += 1
        else:
            assert slab.drop(i)
            free.append(i)
            ids[m-len(free)] = i
            words[i] = (words[i] >> payload) << payload
            check(b+d, b+2*d)
            stats['drops'] += 1

    assert slab.boot() == end
    check(0, span)
    for _ in range(m+1):
        claim(full)
    for i in order:
        drop(i)
        drop(i)
    for _ in range(m+1):
        claim(None)
    for i in range(m):
        drop(i)
        claim(full)
        drop(i)
    if tail:
        assert slab.retire(end+1) is None
        check(0, 0)
        stats['covered'] += 1
    assert slab.retire(end) == k
    check(d, 0)
    words[:], ids[:] = [0]*m, list(range(m))
    free[:] = reversed(range(m))
    assert slab.boot() == end
    check(0, span)
    stats['traces'] += 1


def nested(n, m, u, v):
    """Suspend one live page while a second region occupies the same bank above it."""
    def size(x, y):
        return y*width(x)+(y+1)*y.bit_length()

    k = 3
    total = k+size(n, m)+size(u, v)
    parent = Slab(n, m, k, bytes([1])*(total+5))
    assert parent.boot() == k+size(n, m)
    assert parent.claim(None) == 0
    saved = bytes(parent.mem[:parent.end])
    child = Slab(u, v, parent.end, parent.mem)
    assert child.boot() == total
    assert [child.claim(None) for _ in range(v)] == list(range(v))
    assert child.claim(None) is None
    for i in range(v):
        assert child.retire(total) is None
        assert child.drop(i)
    assert child.retire(total) == parent.end
    parent.mem = child.mem
    assert parent.mem[:parent.end] == saved
    assert parent.mem[total:] == bytes([1])*5
    tail = bytes(parent.mem[parent.end:])
    assert parent.drop(0)
    assert parent.retire(parent.end) == k
    assert parent.mem[parent.end:] == tail


if __name__ == '__main__':
    assert __debug__
    counts = Counter()
    for n, m in product(range(3), range(4)):
        for permutation in permutations(range(m)):
            for base, suffix in [(0, 0), (3, 0), (9, 7)]:
                exercise(n, permutation, base, suffix, counts)
    exercise(5, (1, 3, 0, 4, 2), 11, 19, counts)
    for case in product(range(3), range(1, 4), range(3), range(4)):
        nested(*case)
        counts['nested'] += 1
    print(dict(counts))
    B, D = width(5), (5).bit_length()
    print('n=m=5, slab bits, claim, drop, claim/read/drop probes',
          5*(B+D)+D, 2*B+3*D, 2*B+3*D, 5*B+6*D)
