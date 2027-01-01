"""Physical sibling-program records. Run with python3 -B and assertions.

Use the same bit addresses for instructions and saved operands. Costs below
count model operations, excluding factor discovery, layout production,
allocation and the interpreter itself. Python integers model residue arithmetic.
"""
from collections import Counter
from itertools import product
from random import Random

from check_cut_program import compile_cut, decompose
from check_stored_dag import fee, sweep
from check_stored_jet import literal


STOP = (3, 0, 0, 0, 0, 0)


def encode(a, b, v):
    z = 0
    for width, field in zip((2, a, a, a, b, b), v, strict=True):
        assert 0 <= field < 1 << width
        z = (z << width) + field
    return z


def decode(a, b, z):
    v = []
    for width in (b, b, a, a, a, 2):
        z, field = divmod(z, 1 << width)
        v.append(field)
    assert z == 0
    return tuple(reversed(v))


def image(a, b, records):
    # Independent low-to-high field specification.
    return bytearray(field >> i & 1 for v in records
                     for width, field in zip((b, b, a, a, a, 2), reversed(v), strict=True)
                     for i in range(width))


def prices(A, n, a, b):
    h, w = n.bit_length(), 2+3*a+2*b
    port = w*(A+2)+h*(2*A)+A+w*A
    access, frame = h+port, h+w+1
    extra = n*(port+frame)+2*n*access+(n+1)*access
    assert extra == n*(port+frame+3*access)+access
    return port, access, extra


class Slice:
    def __init__(self, data, k, A, n, a, b):
        self.data, self.k, self.A, self.n, self.a, self.b = data, k, A, n, a, b
        self.h, self.w = n.bit_length(), 2+3*a+2*b
        self.end = k+n*self.w
        assert self.end <= len(data) and self.end < 1 << A
        self.frame = self.h+self.w+1
        self.probes = self.columns = self.guards = 0

    def io(self, i, v=None, guard=True):
        A, h = self.A, self.h
        if guard:
            assert 0 <= i < 1 << h
            self.guards += h
            if i >= self.n:
                return None
        assert 0 <= i < self.n
        pos = 0
        for j in reversed(range(h)):
            pos += pos
            pos += self.w if i >> j & 1 else 0
            self.columns += 2*A
        pos += self.k
        self.columns += A
        assert pos == self.k+i*self.w
        z = 0 if v is None else encode(self.a, self.b, v)
        for j in range(self.w):
            if v is None:
                z |= self.data[pos] << j
            else:
                self.data[pos] = z >> j & 1
            pos += 1
            assert pos < 1 << A
            self.columns += A
            self.probes += 1
        if v is None:
            return decode(self.a, self.b, z)

    def price(self):
        return self.guards+self.probes*(self.A+2)+self.columns

    def load(self, records):
        port = prices(self.A, self.n, self.a, self.b)[0]
        assert len(records) == self.n
        before = self.price()
        for i, v in enumerate(records):
            self.io(i, v, guard=False)
        assert self.price()-before == self.n*port
        assert self.data[self.k:self.end] == image(self.a, self.b, records)

    def fetch(self, i, size):
        v = self.io(i)
        if v is None or v[0] == 3 or max(v[1:4]) >= size:
            return None
        return v


def rise(bank, q, file, pos, fuel):
    """Read only the packed instructions. Stop before touching an invalid slot."""
    h, b = bank.h, bank.b
    reg, cost = bank.a+b+1, 0
    for _ in range(fuel):
        ins = bank.fetch(pos, len(file))
        cost += bank.frame+1
        if ins is None:
            break
        op, j, i, k, c, _ = ins
        x, y = file[i], file[k]
        file[j] = (c if op == 0 else x+y if op == 1 else x*y) % q
        frame = (op, j, i, k, x if op == 2 else 0, y if op == 2 else 0)
        bank.io(pos, frame if op else (0, j, j, j, 0, 0))
        pos += 1
        assert pos < 1 << h
        cost += 3*reg+bank.frame+h+(0, 2*(b+1), 4*(b+1)*b)[op]
    return pos, cost


def lower(bank, q, adj, pos, fuel):
    h, b = bank.h, bank.b
    reg, cost = bank.a+b+1, 0
    for _ in range(fuel):
        pos += (1 << h)-1
        cost += h+1
        if pos < 1 << h:
            break
        pos -= 1 << h
        frame = bank.fetch(pos, len(adj))
        if frame is None:
            break
        op, j, i, k, x, y = frame
        g, adj[j] = adj[j], 0
        if op:
            adj[i] = (adj[i]+(y if op == 2 else 1)*g) % q
            adj[k] = (adj[k]+(x if op == 2 else 1)*g) % q
            cost += 4*(b+1)
            if op == 2:
                cost += 8*(b+1)*b
        cost += 6*reg+bank.frame
    return cost


def frame_image(a, b, q, code, inputs):
    """Build the expected frame bytes from the logical list and old operands."""
    x, frames = list(inputs), []
    for op, j, i, k in code:
        if op == "const":
            frames.append((0, j, j, j, 0, 0))
            x[j] = i % q
        elif op == "add":
            frames.append((1, j, i, k, 0, 0))
            x[j] = (x[i]+x[k]) % q
        else:
            frames.append((2, j, i, k, x[i], x[k]))
            x[j] = x[i]*x[k] % q
    return x, image(a, b, frames+[STOP])


def execute(bank, q, code, inputs, output, stats):
    """Charge physical probes in the bank, logical ports in the two loops."""
    a, b, n, h, frame = bank.a, bank.b, bank.n, bank.h, bank.frame
    s, length = len(inputs), len(code)
    assert 1 < q <= 1 << b and n == length+1 and a == (s-1).bit_length()
    orig = bank.data[:]
    records = []
    for op, j, i, k in code:
        if op == "const":
            assert i in (-1, 0, 1)
            records.append((0, j, j, j, i % q, 0))
        else:
            records.append((1 if op == "add" else 2, j, i, k, 0, 0))
    bank.load(records+[STOP])
    file = [x % q for x in inputs]
    pos, up = rise(bank, q, file, 0, n)
    assert pos == length
    assert (file, bank.data[bank.k:bank.end]) == frame_image(a, b, q, code, inputs)
    assert bank.data[:bank.k] == orig[:bank.k] and bank.data[bank.end:] == orig[bank.end:]
    adj = [0]*s
    adj[output] = 1
    after = bank.data[:]
    down = lower(bank, q, adj, pos, n+1)
    assert bank.data == after
    assert bank.probes == (4*length+2)*bank.w
    assert bank.guards == (3*length+1)*h
    port, access, extra = prices(bank.A, n, a, b)
    traffic = bank.price()+n*frame
    assert traffic == n*(port+frame)+(3*length+1)*access == extra-3*access
    stage = n*(frame+2*h+1)+h+1+b+2+length*(frame+h+2)+frame
    logical = stage+up+down+2*s*(a+b+1)
    plus, times = 2*(b+1), 4*(b+1)*b
    unused = {"const": 3*(plus+times), "add": 3*times, "mul": plus}
    assert logical+sum(unused[op] for op, *_ in code) == fee(b, s, length)
    assert logical+traffic <= fee(b, s, length)+extra
    stats.update(runs=1, gates=length, bits=bank.probes, columns=bank.columns,
                 guards=bank.guards, traffic=traffic, slack=3*access, stops=1)
    return file, adj


def controls(rng):
    checks = Counter()
    for a, b in product(range(3), repeat=2):
        for z in range(1 << (2+3*a+2*b)):
            v = decode(a, b, z)
            assert encode(a, b, v) == z
            assert sum(bit << i for i, bit in enumerate(image(a, b, [v]))) == z
            checks["words"] += 1
    for a, b in ((0, 0), (0, 1), (2, 3), (5, 17)):
        w = 2+3*a+2*b
        for n in (0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65):
            end = 1 << (n*w).bit_length()
            k, A = end-n*w, end.bit_length()
            d = dirty(rng, end+7)
            t = Slice(d, k, A, n, a, b)
            before = d[:]
            records = [decode(a, b, rng.getrandbits(w)) for _ in range(n)]
            t.load(records)
            assert d[:k] == before[:k] and d[end:] == before[end:]
            if n:
                # The final increment would overflow a cursor one bit narrower.
                assert end-1 < 1 << (A-1) == end
                checks["exclusive_end"] += 1
            checks["short_stride"] += w < t.h
            access = prices(A, n, a, b)[1]
            for i in range(1 << t.h):
                before = d[:]
                start = t.price()
                assert t.io(i) == (records[i] if i < n else None)
                assert d == before
                chosen = decode(a, b, rng.getrandbits(w))
                t.io(i, chosen)
                if i < n:
                    assert t.price()-start == 2*access
                    records[i] = chosen
                    u = k+i*w
                    assert d == before[:u]+image(a, b, [chosen])+before[u+w:]
                    checks["edits"] += 1
                else:
                    assert d == before and t.price()-start == 2*t.h
                    checks["guard_pairs"] += 1
    add = (1, 2, 0, 1, 0, 0)
    for v in product(range(4), repeat=4):
        if v[0] != 3 and max(v[1:]) < 3:
            continue
        bank = Slice(dirty(rng, 64), 5, 6, 3, 2, 2)
        bank.load([add, v+(0, 0), add])
        start = bank.price()
        old = bank.data[:]
        vals = [1, 1, 0]
        assert rise(bank, 3, vals, 0, 0) == (0, 0) and lower(bank, 3, vals, 1, 0) == 0
        assert lower(bank, 3, vals, 0, 2) == bank.h+1 and bank.price() == start
        assert rise(bank, 3, vals, 0, 4)[0] == 1 and vals == [1, 1, 2]
        adj = [1, 2, 1]
        cost = lower(bank, 3, adj, 2, 4)
        assert cost == bank.h+1 and adj == [1, 2, 1] and bank.data == old
        assert rise(bank, 3, vals, 3, 1)[0] == 3 and bank.data == old
        checks["early_stops" if v[0] == 3 else "bad_addresses"] += 1
    print("Layout and access controls:", dict(checks))


def dirty(rng, length):
    return bytearray(x & 1 for x in rng.randbytes(length))


def tangent(code, q, inputs, output):
    """A separate forward Jacobian with no saved frames."""
    x = list(inputs)
    d = [[int(i == j) for i in range(len(x))] for j in range(len(x))]
    for op, j, i, k in code:
        if op == "const":
            x[j] = i % q
            d[j] = [0]*len(x)
        else:
            u, v = (x[k], x[i]) if op == "mul" else (1, 1)
            d[j] = [(u*z+v*w) % q for z, w in zip(d[i], d[k], strict=True)]
            x[j] = (x[i]*x[k] if op == "mul" else x[i]+x[k]) % q
    return x, d[output]


def register_tests(rng):
    stats = Counter()

    def trial(q, code, inputs, output):
        b, a, n = (q-1).bit_length(), (len(inputs)-1).bit_length(), len(code)+1
        k = rng.randrange(16)
        end = k+n*(2+3*a+2*b)
        bank = Slice(dirty(rng, end+rng.randrange(16)), k, end.bit_length(), n, a, b)
        got = execute(bank, q, code, inputs, output, stats)
        assert got == tangent(code, q, inputs, output)
    ids = range(3)
    for q in (2, 3):
        for inputs in product(range(q), repeat=3):
            for dest, out in product(ids, repeat=2):
                for op, left, right in product(("add", "mul"), ids, ids):
                    trial(q, [(op, dest, left, right)], inputs, out)
                    stats["all_equal"] += dest == left == right
                    stats["binary"] += 1
                for c in (-1, 0, 1):
                    trial(q, [("const", dest, c, None)], inputs, out)
                    stats["constants"] += 1
    for s in (1, 2, 3, 4, 5, 7, 8, 9):
        for length in (0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 31, 32, 33, 64, 127):
            q = rng.choice((2, 3, 5, 17, 257))
            code = []
            for _ in range(length):
                op = rng.choice(("add", "mul", "const"))
                i, k = (rng.choice((-1, 0, 1)), None) if op == "const" else rng.choices(range(s), k=2)
                code.append((op, rng.randrange(s), i, k))
            trial(q, code, [rng.randrange(q) for _ in range(s)], rng.randrange(s))
            stats["random"] += 1
    print("Packed adjoint vs forward Jacobian:", dict(stats))


def profile_tests(rng):
    qs, b = (2, 257, 65537), 17
    stats = Counter()
    dense = [[i for i in range(5) if i != j] for j in range(5)]
    asym = [[1, 2, 3, 1], [4, 4, 3], [4], [4, 1], [2, 3]]
    binary_drop = [[4, 5], [3, 5], [3, 4], [1, 2], [0, 2], [0, 1]]
    for raw, p in (([], 3), ([[]], 0), (dense, 3), (asym, 3),
                   (binary_drop, 1), (binary_drop, 2)):
        n, sites = len(raw), len(raw)*(p+2)
        adj, order = list(map(set, raw)), tuple(range(n))
        programs = [(q, compile_cut(adj, order, decompose(adj, order, q, Counter()), q, p, Counter()))
                    for q in qs]
        L = max(len(code) for _, code in programs)
        a = (sites+L-1).bit_length()
        space = (L+1)*(2+3*a+2*b)
        A = space.bit_length()
        surcharge = prices(A, L+1, a, b)[2]
        data = dirty(rng, space+17)
        stats["variable_length"] += len({len(code) for _, code in programs}) > 1
        for rows in ([[rng.randrange(-2, 3) for _ in order] for _ in range(p+2)],
                     [[1]*n, [(-1)**x for x in order]]+[[1]*n]*p):
            total, pins = literal(raw, rows, stats)
            inputs = sum(rows, [])
            values, modulus = [0]*sites, 1
            for q, code in programs:
                size = sites+len(code)-1
                bank = Slice(data, 0, A, len(code)+1, (size-1).bit_length(), b)
                assert bank.end <= space and prices(A, bank.n, bank.a, b)[2] <= surcharge
                file, grad = execute(bank, q, code, [x % q for x in inputs]+[0]*(size-sites), sites, stats)
                residues = [x*grad[j] % q for j, x in enumerate(inputs)]
                assert (file[sites], residues) == sweep(code, inputs, q, Counter(), b)
                assert file[sites] == total % q and residues == [z % q for z in pins]
                inv = pow(modulus, -1, q)
                values = [u+modulus*((v-u)*inv % q) for u, v in zip(values, residues, strict=True)]
                modulus *= q
            assert modulus > 2*(2*n)**(p+2)
            assert [u if 2*u < modulus else u-modulus for u in values] == pins
            stats["profiles"] += 1
    assert stats["variable_length"] and stats["negative"]
    print("Shared dirty workspace across primes:", dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    rng = Random(182930)
    controls(rng)
    register_tests(rng)
    profile_tests(rng)
