"""Bounded model of StoredNet tables, batched rank-48 squares and moments.

Run with python3 -B. The existing formula emitter produces numbered gates.
No mixture terms are suppressed, including zero coefficients. Check both
components of dual values against direct products on the original inputs.
"""
from collections import Counter
from itertools import product
from random import Random

from check_cut_build import ONE, ZERO, Tape, numeral
from check_cut_pivot import rank
from check_cut_synth import gather, mul
from check_tiled import coefficients


def leaf(i):
    return 'leaf', i


def cells(a, b):
    return product(range(a), range(b))


def count(n, d):
    return (n+d-1)//d


def levels(d):
    return ((d-1).bit_length()+1)//2


def grid_price(b, d, z, e):
    return count(z, d)*count(e, d)*(48**levels(d)*10000*(b+1)+2*d*d)+1


def square_charge(b, m):
    return 48**m*(5+625*(b+1))-625*(b+1)*16**m


class Layers(Tape):
    def __init__(self, size, q, b, tensor, stats):
        super().__init__()
        self.base = size+7  # dirty prefix after the read-only inputs
        self.q, self.b, self.stats = q, b, stats
        assert 2 < q <= 2**b
        left, right, post = tensor
        scale = pow(16, -1, q)
        self.pre = left+right
        self.post = [[a*scale for a in row] for row in post]
        self.digits = [numeral(b, i) for i in range(q)]
        self.ends = []

    def table(self, formulas, width, exact):
        """Port i uses scratch s+i. Temporaries can reuse later destinations."""
        start = len(self.ops)
        s = self.base+start
        ports = []
        for f in formulas:
            j = s+len(ports)
            before = len(self.ops)
            self.emit(f, j)
            dst = self.dst[before:]
            assert min(dst) == j and max(dst) < j+len(dst)
            ports.append(j)
        assert len(ports) == width <= exact == len(self.ops)-start
        self.ends.append(len(self.ops))
        self.stats.update(layers=1, formulas=width, gates=exact)
        return ports

    def replay(self, inputs, outputs):
        """Keep the dirty register file sparse. Every read must have a producer."""
        q = self.q
        assert len(inputs)+7 == self.base
        file = dict(enumerate(inputs+[(q-1, 1)]*7))
        start = 0
        for end in self.ends:
            prefix = file.copy()
            for t in range(start, end):
                op, j, a = self.ops[t], self.dst[t], self.src[t]
                assert self.base+start <= j < self.base+end
                if op == 0:
                    file[j] = a % q, 0
                else:
                    (x, dx), (y, dy) = file[j], file[a]
                    if op == 1:
                        file[j] = (x+y) % q, (dx+dy) % q
                    else:
                        assert op == 2
                        file[j] = x*y % q, (dx*y+x*dy) % q
            assert all(file[j] == v for j, v in prefix.items())
            self.stats['prefix_checks'] += 1
            start = end
        assert start == len(self.ops)
        return [file[j] for j in outputs]

    def mix(self, weights, ports):
        return gather([mul(self.digits[c % self.q], leaf(j))
                       for c, j in zip(weights, ports, strict=True)])

    def mix_fee(self, rows):
        # Initial zero per row. Each term pays the binary word, a two-gate
        # leaf, a multiplication and an addition to the running sum.
        return sum(1+sum(4*self.b+5+2*(a % self.q).bit_count() for a in row)
                   for row in rows)

    def square(self, ports, batch, m):
        n, b = 4**m, self.b
        start = len(self.ops)
        assert len(ports) == 2*batch*n*n
        if m == 0:
            out = self.table((mul(leaf(ports[x]), leaf(ports[batch+x]))
                              for x in range(batch)), batch, 5*batch)
        else:
            h = n//4

            def pre():
                for side in (0, 1):
                    for x, r in cells(batch, 48):
                        base = (side*batch+x)*n*n
                        for u, v in cells(h, h):
                            yield self.mix(self.pre[48*side+r],
                                           (ports[base+(i*h+u)*n+j*h+v]
                                            for i, j in cells(4, 4)))

            def post():
                for x in range(batch):
                    for i, j in cells(n, n):
                        yield self.mix(self.post[4*(i//h)+j//h],
                                       (children[((48*x+r)*h+i%h)*h+j%h] for r in range(48)))

            a = self.mix_fee(self.pre)
            c = self.mix_fee(self.post)
            assert a <= 96*96*(b+1) and c <= 16*288*(b+1)
            sub = self.table(pre(), 96*batch*h*h, batch*h*h*a)
            children = self.square(sub, 48*batch, m-1)
            out = self.table(post(), batch*n*n, batch*h*h*c)
        charge = square_charge(b, m)
        assert len(self.ops)-start <= batch*charge <= batch*48**m*10000*(b+1)
        return out

    def grid(self, ports, d, z, e):
        assert d > 0 and len(ports) == d*z+z*e
        start = len(self.ops)
        h, w, m = count(z, d), count(e, d), levels(d)
        n = 4**m

        def prepare():
            for side in (0, 1):
                for a, b in cells(h, w):
                    for i, j in cells(n, n):
                        if not side and i < d and j < d and a*d+j < z:
                            yield leaf(ports[i*z+a*d+j])
                        elif side and i < d and j < d and a*d+i < z and b*d+j < e:
                            yield leaf(ports[d*z+(a*d+i)*e+b*d+j])
                        else:
                            yield ZERO

        def accumulate():
            for i, j in cells(d, e):
                yield gather([leaf(prods[((a*w+j//d)*n+i)*n+j%d]) for a in range(h)])

        width = 2*h*w*n*n
        copied = d*z*w+z*e
        bank = self.table(prepare(), width, width+copied)
        prods = self.square(bank, h*w, m)
        out = self.table(accumulate(), d*e, d*e*(1+3*h))
        assert len(self.ops)-start <= 10*grid_price(self.b, d, z, e)+d*e
        self.stats.update(grids=1, tiles=h*w, empty_batches=not h*w,
                          recursive_tiles=(m > 1)*h*w, padding=width-copied)
        return out


def coordinate(side, x, i, a, size, p, r):
    # Auxiliary bank in Bool, vertex, role, coordinate order.
    return (2+p)*size+(((int(side)*size+x)*p+i)*r+a)


def moments(tape, left, right, p, r, wires=None):
    """Use local input numbers or bind them to a completed projection bank."""
    start = len(tape.ops)

    def read(j):
        return leaf(j if wires is None else wires[j])

    k, size = p//2, left+right
    d, e = r**k, r**(p-k)

    def shore(side, offset, z):
        def monomial(x, lo, length, key):
            f = ONE
            for j in reversed(range(length)):
                a = key//(r**j) % r
                f = mul(f, read(coordinate(side, offset+x, lo+j, a, size, p, r)))
            return f

        ports = [mul(read(int(side)*size+offset+x), monomial(x, 0, k, i))
                 for i, x in cells(d, z)]
        ports += [monomial(x, k, p-k, j) for x, j in cells(z, e)]
        exact = z*(d*(4+3*k)+e*(1+3*(p-k)))
        return tape.grid(tape.table(ports, z*(d+e), exact), d, z, e)

    a, b = shore(False, 0, left), shore(True, left, right)
    dot = gather([gather([mul(leaf(a[i*e+j]), leaf(b[i*e+j])) for j in range(e)])
                  for i in range(d)])
    cost = 1+d*(2+6*e)
    out = tape.table([dot], 1, cost)
    assert len(tape.ops)-start <= (size*(d+e)*(3*p+6)+20*grid_price(tape.b, d, size, e)
                             +2*d*e+cost)
    return out


def times(x, y, q):
    return x[0]*y[0] % q, (x[0]*y[1]+x[1]*y[0]) % q


def total(terms, q):
    x = dx = 0
    for y, dy in terms:
        x, dx = x+y, dx+dy
    return x % q, dx % q


def direct(v, left, right, p, r, q):
    size = left+right

    def pair(x, y):
        t = times(v[x], v[size+y], q)
        for i in range(p):
            t = times(t, total((times(v[coordinate(False, x, i, a, size, p, r)],
                                      v[coordinate(True, y, i, a, size, p, r)], q)
                                for a in range(r)), q), q)
        return t

    return total((pair(x, left+y) for x, y in cells(left, right)), q)


def check():
    tensor, rng, stats = coefficients(), Random(18299), Counter()

    for b, m in cells(65, 101):
        fee = square_charge(b, m)
        assert fee <= 48**m*(10000*(b+1))
        assert 48*fee+13824*(b+1)*16**m <= square_charge(b, m+1)
        stats['recurrence_checks'] += 1

    def inputs(n, q):
        return [(rng.randrange(q) if i % 3 else 0, rng.randrange(q)) for i in range(n)]

    for q, d, z, e in ((3, 1, 0, 4), (5, 1, 3, 4), (17, 2, 3, 0), (3, 3, 5, 7),
                       (3, 4, 4, 4), (17, 4, 4, 4), (3, 5, 0, 6), (3, 5, 5, 6)):
        size = d*z+z*e
        tape = Layers(size, q, q.bit_length(), tensor, stats)
        ports = list(range(size))
        if d == 3:
            ports[::3] = [0]*len(ports[::3])  # fan-out with repeated input addresses
        out = tape.grid(ports, d, z, e)
        for run in range(2):
            v = inputs(size, q)
            if d == 4 and not run:
                rows = [set(range(d))-{x} for x in range(d)]
                assert rank(rows, range(d)) == 4
                assert rank(rows, range(d), q) == (3 if q == 3 else 4)
                stats['rank_losses'] += q == 3
                v[:16] = [(int(x != y), int(x == y)) for x, y in cells(d, d)]
            w = [v[i] for i in ports]
            expected = [total((times(w[i*z+k], w[d*z+k*e+j], q) for k in range(z)), q)
                        for i, j in cells(d, e)]
            assert tape.replay(v, out) == expected
            stats.update(grid_duals=len(expected), runs=1)

    cases = ((3, 0, 0, 0, 2), (5, 3, 2, 0, 2), (17, 0, 2, 3, 2),
             (3, 4, 3, 3, 2), (17, 2, 3, 4, 2), (5, 3, 2, 5, 2),
             (3, 2, 4, 12, 1), (17, 3, 2, 16, 1))
    for q, left, right, p, r in cases:
        size = (left+right)*(2+p+2*p*r)
        tape = Layers(size, q, q.bit_length()+1, tensor, stats)
        out = moments(tape, left, right, p, r)
        for _ in range(3):
            v = inputs(size, q)
            expected = direct(v, left, right, p, r, q)
            assert tape.replay(v, out) == [expected]
            stats.update(moment_duals=1, runs=1, tangent_only=not expected[0] and bool(expected[1]))
    assert stats['rank_losses'] and stats['tangent_only'] and stats['recursive_tiles']
    print('Numbered square, grid and moment layers passed', dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    check()
