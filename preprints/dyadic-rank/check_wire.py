"""Bounded dirty-tape checks for the keyed profile writer. Run with python3 -B.

Use one byte per cell to display the bits in tape order. The costs count
symbol operations and head moves only. The modular arithmetic and the
staged arrays are a finite model, independent of Lean.
"""
from collections import Counter
from itertools import product
from random import Random

from check_archive import bank, c, recover, search
from check_keys import draw, plan
from check_shores import literal, paths

bits = int.bit_length


class Tape:
    def __init__(self, cells):
        self.data = bytearray(cells)
        self.cost = 0

    def probe(self, width):
        self.cost += 1
        for i in range(width):
            if i == len(self.data):
                return False
            self.cost += 3
        return True

    def sample(self, width):
        assert width <= len(self.data)
        self.cost += 3*width
        return self.data[:width]

    def stamp(self, image):
        assert len(image) <= len(self.data)
        self.cost += 3*len(image)
        self.data[:len(image)] = image


def encode(x, width):
    assert 0 <= x < 1 << width
    return format(x, f'0{width}b')[::-1].encode() if width else b''


def decode(cells):
    return sum((digit-48) << j for j, digit in enumerate(cells))


def small(stats):
    for m in range(7):
        for cells in product(b'01', repeat=m):
            for width in range(9):
                t = Tape(cells)
                assert t.probe(width) == (width <= m)
                assert t.cost == 3*min(m, width)+1 and t.data == bytes(cells)
                stats['probes'] += 1
                if width <= m:
                    for x in range(1 << width):
                        start = t.cost
                        t.stamp(encode(x, width))
                        assert decode(t.sample(width)) == x
                        assert t.cost-start == 6*width and t.data[width:] == bytes(cells[width:])
                        stats['small_rounds'] += 1


def instructions(code, inputs):
    """Reuse the left slot at each binary operator in the keyed program."""
    pending, result = [], []
    for i, (op, x, y) in enumerate(code, inputs):
        if op == 'lit':
            dest = inputs+len(pending)
            result.append((0, dest, dest, dest, x, 0))
        else:
            if y < inputs:
                assert op == 'mul'
                right = y
            else:
                assert pending.pop() == y
                right = inputs+len(pending)
            assert pending.pop() == x
            dest = inputs+len(pending)
            result.append((1 if op == 'add' else 2, dest, dest, right, 0, 0))
        pending.append(i)
    assert pending == [inputs+len(code)-1]
    return result + [(3, 0, 0, 0, 0, 0)]


def execute(store, program, slots, inputs, q):
    assert len(store) == len(program)
    store[:] = program
    values = [x % q for x in inputs]+[0]*(slots-len(inputs))
    for i, (tag, dest, left, right, x, _) in enumerate(store):
        if tag == 3:
            assert i == len(store)-1
            break
        a, b = values[left], values[right]
        values[dest] = (x if not tag else a+b if tag == 1 else a*b) % q
        store[i] = (tag, dest, left, right, a if tag == 2 else 0, b if tag == 2 else 0)
    adj = [0]*slots
    adj[len(inputs)] = 1
    for tag, dest, left, right, x, y in reversed(store[:-1]):
        delta, adj[dest] = adj[dest], 0
        if tag:
            adj[left] = (adj[left]+delta*(y if tag == 2 else 1)) % q
            adj[right] = (adj[right]+delta*(x if tag == 2 else 1)) % q
    assert not any(adj[len(inputs):])
    return values, adj


def unpack(cells, widths):
    width = sum(widths)
    assert len(cells) % width == 0
    fields = []
    i = 0
    for w in widths:
        fields.append((i, i+w))
        i += w
    return [tuple(int(cells[i+a:i+b][::-1], 2) if b > a else 0 for a, b in fields)
            for i in range(0, len(cells), width)]


def check(raw, order, p, M, seed, stats):
    n, k = len(raw), p+2
    rng = Random(seed)
    weights = [[rng.choice((-M, 1, M)) for _ in order] for _ in range(k)]
    if n and seed % 2 == 0:
        weights[0][-1] = 0
    inputs = [w for row in weights for w in row]
    total, direct = literal(raw, order, paths(p), [set(order)]*k, weights)
    tree = plan(raw, order, Counter())[0]
    code = draw(tree, n, k, Counter())[0]
    program = instructions(code, n*k)
    L = len(code)
    K = min(L, 3*c(n)+2)
    S = n*k+K+1
    bound = (n*M)**k
    t = bits(2*bound)
    a, b, d = c(S), c(search(t)), bits(L+1)
    widths = (2, a, a, a, b, b)
    area = (L+1)*sum(widths)
    F = area+2*S*b+d
    out = bits(bound)+1
    J = max(b*t, n*k*out)
    assert max(x[1] for x in program) < S
    stats.update(programs=1, seed_larger=b*t > n*k*out, output_larger=b*t < n*k*out)

    def dirty(size):
        return rng.randbytes(size).translate(bytes(48+(i & 1) for i in range(256)))

    work, io = dirty(F+9), dirty(J+11)
    for m, j in ((F-1, J), (F, J-1), (F-1, J-1), (F, J), (F+9, J+11)):
        if j < 0:
            continue
        w, s = Tape(work[:m]), Tape(io[:j])
        ok_w, ok_s = w.probe(F), s.probe(J)
        assert w.cost+s.cost == 3*(min(m, F)+min(j, J))+2
        assert (ok_w and ok_s) == (F <= m and J <= j)
        if not ok_w or not ok_s:
            assert w.data == work[:m] and s.data == io[:j]
            stats['refusals'] += 1
            continue

        # Fill the old word completely and pop q-1 fields in reverse order.
        old = decode(s.sample(b*t))
        qs = bank(t)[:t]
        for q in qs:
            old = ((old << b)+q-1) % (1 << (b*t))
        residues = []
        for q in reversed(qs):
            old, digit = divmod(old, 1 << b)
            assert digit+1 == q
            store = unpack(w.sample(area), widths)
            values, adj = execute(store, program, S, inputs, q)
            image = bytearray()
            for frame in store:
                for x, width in zip(frame, widths, strict=True):
                    image.extend(encode(x, width))
            for x in values+adj:
                image.extend(encode(x, b))
            image.extend(encode(L+1, d))
            assert len(image) == F
            w.stamp(image)
            reload = w.sample(F)
            assert unpack(reload[:area], widths) == store
            files = [x for x, in unpack(reload[area:-d], (b,))]
            assert files == values+adj and decode(reload[-d:]) == L+1
            assert files[n*k] == total % q
            entries = [files[i]*files[S+i] % q for i in range(n*k)]
            assert entries == [x % q for x in direct]
            residues.append(entries)
            stats.update(sweeps=1, frames=L+1, residue_entries=len(entries))
        assert not old
        entries = [recover(bound, reversed(qs), row) for row in zip(*residues, strict=True)]
        bias = 1 << (out-1)
        s.stamp(b''.join(encode(x+bias, out) for x in entries))
        answer = [x-bias for x, in unpack(s.sample(n*k*out), (out,))]
        assert answer == direct
        assert all(sum(answer[i*n:(i+1)*n]) == total for i in range(k))
        assert len(w.data) == m and w.data[F:] == work[F:m]
        assert len(s.data) == j and s.data[n*k*out:] == io[n*k*out:j]
        assert w.cost == 3*F+1+t*(3*area+6*F)
        assert s.cost == 3*J+1+3*b*t+6*n*k*out
        stats.update(admitted=1, entries=len(answer), role_sums=k,
                     negative=sum(x < 0 for x in answer), tape_cost=w.cost+s.cost)


def tests():
    stats = Counter()
    small(stats)
    for n in range(3):
        for p in (0, 1):
            check([[] for _ in range(n)], tuple(range(n)), p, 1, 3+n+p, stats)
    check([[1], [0]], (1, 0), 1, 3, 8, stats)
    check([[1, 1], [2], []], (0, 1, 2), 1, 2, 3, stats)
    check([[1], [2, 2], [0]], (1, 2, 0), 1, 1, 6, stats)
    check([[3, 2, 3], [], [1], [1, 1]], (0, 1, 2, 3), 2, 1, 1, stats)
    assert stats['negative'] and stats['seed_larger'] and stats['output_larger']
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print('finite tape delivery', dict(tests()))
