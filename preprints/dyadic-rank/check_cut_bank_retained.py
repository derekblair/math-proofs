"""Run python3 -B with assertions. Compile from a doubled archive at each prime.

Only a permutation and retained packets cross the compiler boundary. The
archive producer includes slow independent rank and product checks. Neither
it nor the direct grouped and injective oracles supplies arithmetic records.
The counters distinguish the packed input, matvec gates and packed 25-bit
program heap. Python manages the decoded tree, control, addresses, vectors,
field operations, grouped load and pullback, and signed reconstruction.
"""
from collections import Counter
from math import factorial, prod
from unittest.mock import patch

import check_cut_bank_archive as archive
from check_cut_bank_fast import Body
from check_cut_bit_compiler import Heap
from check_cut_bit_packed import Packed
from check_cut_bit_rounds import partitions
from check_cut_padding import direct
from check_cut_quotient import reference
from check_cut_uniform import contract
from check_cut_uniform_square import Trace
from check_tiled import coefficients


PRIMES = [5, 3, 7, 11, 13, 17, 19]


def examples():
    yield [[]], [0], 0, [[0]]*6
    yield [[1, 1], [2], []], [2, 0, 1], 1, [[1, 0, -1], [1, 1, -1], [1, 1, 0]]
    # Force a nonzero tensor contraction between original endpoints.
    yield [[y for y in range(4) if y != x] for x in range(4)], [1, 3, 2, 0], 2, [[1]*4]*4
    # J-I loses a column at three. The reverse orientation has rank one.
    order = [3, 1, 7, 4, 0, 5, 2, 6]
    rows = [[] for _ in order]
    for i, x in enumerate(order):
        row = [y for j, y in enumerate(order) if i != j and
               (j//4 == i//4 or (i < 4 and j != i+4) or 4 <= i < 7)]
        rows[x] = row[::-1]+row[::3]
    weights = [[1]*8, [-1]*8, [1, -1, 0, 1, 1, 1, 0, 1],
               [1, 1, 1, -1, 0, 1, 1, 1], [1]*8, [1]*8]
    yield rows, order, 4, weights


def files():
    """Intercept the archive reader's exact input, retaining no scratch."""
    saved, verify = {}, archive.readback

    def take(words, q, rows, order, stats, w, start):
        ans = verify(words, q, rows, order, stats, w, start)
        b = Packed(w)
        for x in order+words:
            b.append(x)
        assert (len(order), q) not in saved
        saved[len(order), q] = b
        return ans

    hosts = [(rows, order, a) for rows, order, a, _ in examples()]
    with patch.object(archive, 'hosts', return_value=hosts), \
            patch.object(archive, 'PRIMES', PRIMES), patch.object(archive, 'readback', take):
        archive.check()
    return saved


def unpack(b, m, q, stats):
    """Read each word once. The packet order is both directions, then children."""
    it = (b[j] for j in range(b.end))
    order = [next(it) for _ in range(m)]
    assert sorted(order) == list(range(m))
    peak = 0

    def packet(s, u):
        nonlocal peak
        d, k = next(it), next(it)
        peak = max(peak, d)
        cols = [({}, dict.fromkeys(u, 0)) for _ in range(d)]
        for _ in range(k):
            y, j = divmod(next(it), d)
            assert y in u and not cols[j][1][y]
            cols[j][1][y] = 1
        for x in s:
            for c, _ in cols:
                c[x] = next(it)
                assert c[x] < q
        stats.update(packets=1, support=k, thin=d*(len(s)+len(u)), empty=d == 0)
        return cols

    def tree(lo, hi):
        if hi-lo <= 1:
            return None
        mid = (lo+hi)//2
        s, u = range(lo, mid), range(mid, hi)
        a, b = packet(s, u), packet(u, s)
        l, r = tree(lo, mid), tree(mid, hi)
        fee = (hi-lo)*(len(a)+len(b))+sum(t[2] for t in (l, r) if t)
        assert fee <= 2*peak*(hi-lo)*(hi-lo-1).bit_length()
        return ((s, u, a, l), (u, s, b, r)), range(lo, hi), fee

    root = tree(0, m)
    assert next(it, None) is None and b.reads == b.width*b.end
    stats.update(input_bits=b.reads, archive_words=b.end-m, order_words=m)
    return order, root, peak


def apply(t, node, z, transpose, stats):
    """Apply A or A^T to z on this subtree. Each off-diagonal pair belongs
    to exactly one packet. One affine gate reads each thin coefficient.
    """
    out = dict.fromkeys(node[1], t.zero)

    def visit(u):
        if u:
            for _, _, cols, child in u[0]:
                for c, v in cols:
                    src, dst = (c, v) if transpose else (v, c)
                    dot = t.zero
                    for x, a in src.items():
                        dot = t.gate(dot, z.get(x, t.zero), a)
                    for x, a in dst.items():
                        out[x] = t.gate(out[x], dot, a)
                visit(child)

    before = t.ops
    visit(node)
    assert t.ops-before == node[2]
    stats.update(matvecs=1, transpose=transpose, matvec_gates=node[2])
    return out


class Retained(Body):
    """Reuse the six-word emitter and playback, replacing factor discovery."""

    def __init__(self, m, p, q, b, tensor, stats):
        order, root, self.peak = unpack(b, m, q, stats)
        self.first = self.literals = 0
        self.tiled = []
        heap = Heap()
        self.ports = heap.reserve(2*m*(p+2))
        Trace.__init__(self, heap, q, tensor)

        def port(i, x):
            return self.ports+2*(i*m+order[x])

        def visit(node, carry):
            ans = self.zero
            if not node:
                return ans
            arms, xs, _ = node
            for s, u, cols, child in arms:
                width = len(carry[0])+2*len(cols)
                if not width:
                    ans = self.gate(ans, visit(child, carry))
                    continue
                base = heap.reserve(2*len(xs)*p*width, self.zero)
                constants = [({x: self.leaf(a) for x, a in c.items()},
                              {y: self.leaf(a) for y, a in v.items()}) for c, v in cols]
                down = []
                for i in range(p):
                    keep, local = list(carry[i]), []
                    for c, v in constants:
                        # C' on both shores is needed again by the source child.
                        wz = {y: self.mul(a, port(i+2, y)) for y, a in v.items()}
                        uz = {x: self.mul(a, port(i+2, x)) for x, a in c.items()}
                        keep.append((c, apply(self, node, wz, True, stats)))
                        local.append((apply(self, node, uz, False, stats), v))
                    down.append(keep)
                    for j, (left, right) in enumerate(keep+local):
                        for x in s:
                            heap[base+2*(((x-xs.start)*p+i)*width+j)] = left[x]
                        for y in u:
                            heap[base+2*(((y-xs.start)*p+i)*width+j)+1] = right[y]
                count = stats['nontrivial']
                cross = contract(self, s, u, xs.start, base, width, p, port, stats)
                if stats['nontrivial'] > count and xs.stop <= m//2:
                    self.tiled.append(cross)
                ans = self.gate(self.gate(ans, cross), visit(child, down))
            return ans

        self.out = visit(root, [[] for _ in range(p)])
        self.count = self.ops+self.literals
        assert heap.top*25 < 1 << 25
        stats.update(records=self.count, gates=self.ops, products=self.products,
                     program_words=heap.top, compile_bits=heap.reads+heap.writes)


def run(body, weights, a, groups, stats):
    """Reload the ports and pull the old adjoints through the block products."""
    n, q, heap = len(weights[0]), body.q, body.m
    active = [[0], [1]]+groups
    for i in range(len(weights)):
        for x in range(2*n):
            j = body.ports+2*(i*2*n+x)
            if i < len(active):
                value = prod(weights[k][x] for k in active[i]) if x < n else 0
            else:
                value = int(x == n+a)
            heap[j], heap[j+1] = value % q, 0
    value = body.play(stats)
    # Observe the primal cells without affecting the program meter.
    stats.update(live_tiled=sum(heap.peek(j) != 0 for j in body.tiled))
    grad = [0]*(len(weights)*n)
    for i, block in enumerate(active):
        for x in range(n):
            g = heap[body.ports+2*(i*2*n+x)+1]
            for k in block:
                skip = prod(weights[h][x] for h in block if h != k)
                grad[n*k+x] = g*skip % q
    stats.update(calls=1, adjoints=len(grad))
    return [value]+grad


def check():
    banks, stats, tensor = files(), Counter(), coefficients()
    for rows, _, a, weights in examples():
        n, p = len(rows), len(weights)-2
        flat = sum(weights, [])
        radius = (n*max(map(abs, flat)))**(p+2)
        total, grad, pins = reference(rows, weights, stats)
        cases = []
        for word in partitions(p):
            groups = [[i+2 for i, c in enumerate(word) if c == j] for j in range(max(word)+1)]
            mu = prod((-1)**(len(g)-1)*factorial(len(g)-1) for g in groups)
            value, partials = direct(rows, weights, groups)
            cases.append((groups, mu, [value]+partials))
        result, modulus, ranks = [0]*(1+len(flat)), 1, []
        for q in PRIMES:
            body = Retained(2*n, p, q, banks.pop((2*n, q)), tensor, stats)
            ranks.append(body.peak)
            accum = [0]*len(result)
            for groups, mu, expected in cases:
                got = run(body, weights, a, groups, stats)
                assert got == [v % q for v in expected]
                accum = [(x+mu*y) % q for x, y in zip(accum, got, strict=True)]
                stats.update(zero_mu=not mu % q)
            assert accum == [v % q for v in [total]+grad]
            for j, v in enumerate([1]+flat):
                digit = (v*accum[j]-result[j])*pow(modulus, -1, q) % q
                result[j] += modulus*digit
            modulus *= q
            stats.update(rounds=1, zero_live=sum(x == 0 and g != 0
                         for x, g in zip(flat, accum[1:], strict=True)))
        assert modulus > 2*radius
        assert [x if 2*x < modulus else x-modulus for x in result] == [total]+pins
        stats.update(repeated=sum(len(r)-len(set(r)) for r in rows),
                     rank_changes=len(set(ranks)) > 1)
        print('retained', n, p, ranks, modulus, total)
    assert not banks and stats['matvecs'] == 2*stats['transpose']
    assert all(stats[k] for k in ('repeated', 'rank_changes', 'zero_mu', 'zero_live',
                                  'negative', 'live_tiled', 'short', 'empty'))
    print('retained Python', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    check()
