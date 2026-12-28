"""Bounded two-bank register tests. Run with python3 -B and assertions.

Physical counters cover the register slice and its cursor operations.
The directed staging scan has a separate fee and a measured saving over
the two-store route. The reference copy, Jacobian and guard checks do
not enter either fee. Python integers model the field operations.
"""
from collections import Counter
from itertools import product
from random import Random

from check_cut_odd import allowance, screen
from check_cut_program import compile_cut, decompose
from check_cut_records import STOP, Slice, dirty, frame_image, tangent
from check_stored_jet import literal


def port(A, size, b):
    return b*(A+2)+2*A*size.bit_length()+A+b*A


def cost(A, m, size, b):
    return (2*size+3*m+6*(m+1))*port(A, size, b)


class File:
    """A register address is already in range when handed to this port."""
    def __init__(self, data, offset, A, size, b):
        self.data, self.offset, self.A, self.size, self.b = data, offset, A, size, b
        self.end = offset+size*b
        assert 0 <= offset and self.end < 1 << A and self.end <= len(data)
        self.reads = self.writes = self.columns = self.probes = 0

    def _seek(self, i):
        assert 0 <= i < self.size
        addr = 0
        for j in reversed(range(self.size.bit_length())):
            addr = 2*addr+(self.b if i >> j & 1 else 0)
            assert addr < 1 << self.A
            self.columns += 2*self.A
        addr += self.offset
        self.columns += self.A
        assert addr == self.offset+i*self.b and addr+self.b <= self.end
        return addr

    def read(self, i):
        pos, word = self._seek(i), 0
        for j in range(self.b):
            word |= self.data[pos] << j
            pos += 1
            assert pos < 1 << self.A
            self.columns += self.A
            self.probes += 1
        self.reads += 1
        return word

    def put(self, i, word):
        pos = self._seek(i)
        assert 0 <= word < 1 << self.b
        for j in range(self.b):
            self.data[pos] = word >> j & 1
            pos += 1
            assert pos < 1 << self.A
            self.columns += self.A
            self.probes += 1
        self.writes += 1

    def view(self):
        return [sum(self.data[pos+j] << j for j in range(self.b))
                for pos in (self.offset+i*self.b for i in range(self.size))]

    def seed(self, inputs):
        assert len(inputs) == self.size
        for i, x in enumerate(inputs):
            self.put(i, x)
        assert self.view() == list(inputs)

    def price(self):
        value = self.probes*(self.A+2)+self.columns
        assert value == (self.reads+self.writes)*port(self.A, self.size, self.b)
        return value


def stage(records, q, code, stats):
    """One gate at a time into the dirty bank. No initialization pass."""
    n, h, frame = records.n, records.h, records.frame
    prior = Slice(records.data[:], records.k, records.A, n, records.a, records.b)
    # Reference only. The old load starts from a complete staged array.
    gates = []
    for op, j, i, k in code:
        if op == "const":
            gates.append((0, j, j, j, i % q, 0))
        else:
            gates.append((1 if op == "add" else 2, j, i, k, 0, 0))
    prior.load(gates + [STOP])
    before, pos, neg = records.price(), 0, q - 1
    charge = records.b + 2
    for op, j, i, k in code:
        if op == "const":
            assert i in (-1, 0, 1)
            record = (0, j, j, j, neg if i == -1 else i, 0)
        else:
            assert op in ("add", "mul")
            record = (1 if op == "add" else 2, j, i, k, 0, 0)
        records.io(pos, record)
        pos = (pos + 1) % (1 << h)
        charge += frame + h + 2
    assert pos == n - 1
    records.io(pos, STOP)
    charge += frame + records.price() - before
    assert records.data == prior.data
    init = frame + 2*h + 1
    old = n*init + h + 1 + records.b + 2 + len(code)*(frame+h+2) + frame
    old += prior.price() + n*frame
    saved = n*(init + records.w + 1) + h + 1
    assert charge + saved == old
    stats.update(stage_cost=charge, stage_saved=saved, records=n, empty_code=not code)


def execute(records, file, q, code, inputs, output, stats):
    """Run one streamed simple program including both seeds and the stop."""
    n, b = file.size, file.b
    assert records.n == len(code)+1 and records.a == (n-1).bit_length()
    assert records.b == b and 1 < q <= 1 << b and 0 <= output < n
    old, bank_old = file.data[:], records.data[:]
    stage(records, q, code, stats)
    start = file.price()
    file.seed(inputs)
    for pos in range(records.n):
        v = records.fetch(pos, n)
        if v is None:
            break
        op, j, i, k, c, _ = v
        if op == 0:
            file.put(j, c)
            frame = (0, j, j, j, 0, 0)
        else:
            x, y = file.read(i), file.read(k)
            file.put(j, (x+y if op == 1 else x*y) % q)
            frame = (op, j, i, k, x if op == 2 else 0, y if op == 2 else 0)
        records.io(pos, frame)
    assert pos == len(code) and v is None
    primal = file.view()
    assert (primal, records.data[records.k:records.end]) == frame_image(
        records.a, b, q, code, inputs)
    assert records.data[:records.k] == bank_old[:records.k]
    assert records.data[records.end:] == bank_old[records.end:]
    assert file.data[:file.offset] == old[:file.offset] and file.data[file.end:] == old[file.end:]
    file.seed([int(i == output) for i in range(n)])
    while pos:
        pos -= 1
        op, j, i, k, x, y = records.fetch(pos, n)
        if not op:
            file.put(j, 0)
            continue
        g = file.read(j)
        file.put(j, 0)
        # In particular, the second bump sees the first one when i == k.
        for src, value in ((i, y), (k, x)):
            file.put(src, (file.read(src)+(value if op == 2 else 1)*g) % q)
    assert file.data[:file.offset] == old[:file.offset] and file.data[file.end:] == old[file.end:]
    literals = sum(op == "const" for op, *_ in code)
    accesses = 2*n+9*len(code)-7*literals
    charged = file.price()-start
    assert charged == accesses*port(file.A, n, b)
    assert charged+(15+7*literals)*port(file.A, n, b) == cost(file.A, records.n, n, b)
    stats.update(runs=1, gates=len(code), literals=literals, probes=accesses*b, charged=charged)
    return primal, file.view()


def ports(rng):
    stats = Counter()
    for n, b in product((0, 1, 2, 3, 7, 8, 9, 31, 32, 33), (0, 1, 2, 7, 17)):
        end = 1 << (n*b).bit_length()
        k, A = end-n*b, end.bit_length()
        data = dirty(rng, end+19)
        before = data[:]
        file = File(data, k, A, n, b)
        expected = [rng.getrandbits(b) for _ in range(n)]
        file.seed(expected)
        for i in reversed(range(n)):
            assert file.read(i) == expected[i]
            expected[i] = rng.getrandbits(b)
            file.put(i, expected[i])
            assert file.view() == expected
        assert file.price() == 3*n*port(A, n, b)
        assert data[:k] == before[:k] and data[end:] == before[end:]
        stats.update(slices=1, accesses=3*n, empty=n == 0, zero_width=b == 0)
    print("File ports and exclusive-end guards", dict(stats))


def alias_trials(rng):
    stats = Counter()

    def trial(code, q, inputs, output):
        n, length = len(inputs), len(code)
        b, a = (q-1).bit_length(), (n-1).bit_length()
        k, l = rng.randrange(16), rng.randrange(16)
        end, stop = k+n*b, l+(length+1)*(2+3*a+2*b)
        file = File(dirty(rng, end+17), k, end.bit_length(), n, b)
        records = Slice(dirty(rng, stop+11), l, stop.bit_length(), length+1, a, b)
        got = execute(records, file, q, code, inputs, output, stats)
        assert got == tangent(code, q, inputs, output)

    # Observe a second, downstream operation even on a self-overwriting gate.
    ids = range(3)
    for inputs in product(ids, repeat=3):
        for j, i, k in product(ids, repeat=3):
            for op, out in product(("add", "mul"), ids):
                code = [(op, j, i, k), ("mul", out, j, out)]
                trial(code, 3, inputs, out)
                stats["all_equal"] += j == i == k
                stats["repeated_source"] += i == k
                stats["dest_alias"] += j in (i, k)
    for n in (1, 2, 3, 4, 7, 8, 9, 16):
        for length in (0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 63, 64, 65):
            q = rng.choice((2, 3, 5, 17, 257))
            code = []
            for _ in range(length):
                op = rng.choice(("add", "mul", "const"))
                i, k = (rng.randrange(-1, 2), None) if op == "const" else rng.choices(range(n), k=2)
                code.append((op, rng.randrange(n), i, k))
            trial(code, q, [rng.randrange(q) for _ in range(n)], rng.randrange(n))
            stats["random"] += 1
    print("Packed files against forward Jacobians", dict(stats))


def profile():
    rng, stats = Random(94182), Counter()
    n, p, M, rank = 6, 3, 2, 3
    order = tuple(range(n))
    adj = [set(order)-{i, (i+3) % n} for i in order]
    rows = [[rng.randint(-M, M) for _ in order] for _ in range(2+p)]
    total, pins = literal(adj, rows, stats)
    assert stats["negative"] and stats["zero_weights"] and stats["cancelled"]
    radius = (n*M)**(2+p)
    qs, b, _ = screen((2*radius).bit_length())
    Q, C = allowance(n, sum(map(len, adj)), rank, p, b)
    s, L, t = len(pins), Q*C, len(qs)
    A = ((s+L)*b).bit_length()
    B = ((L+1)*(2+3*(s+L-1).bit_length()+2*b)).bit_length()
    # Evaluate the common allowance without reserving untouched space.
    V = port(A, s+L, b)
    additional = t*(cost(A, L+1, s+L, b)+s*V)
    assert additional == (15+11*L+3*s)*t*V
    assert additional+3*(2+p)*(Q-n)*t*V == 15*t*V+Q*((11*C+3*(2+p))*t*V)
    programs = []
    for q in reversed(qs):
        cuts = decompose(adj, order, q, stats)
        assert max(map(len, cuts.values())) <= rank
        code = compile_cut(adj, order, cuts, q, p, stats, hybrid=True)
        programs.append((q, code))
    lengths = [len(code) for _, code in programs]
    m = max(lengths)
    assert min(lengths) < m <= L
    data = dirty(rng, (s+m)*b+27)
    frames = dirty(rng, (m+1)*(2+3*(s+m-1).bit_length()+2*b)+11)
    values, modulus, charges = [0]*s, 1, 0
    for q, code in programs:
        size = s+len(code)-1
        file = File(data, 0, A, size, b)
        records = Slice(frames, 0, B, len(code)+1, (size-1).bit_length(), b)
        inputs = [x % q for row in rows for x in row]+[0]*(size-s)
        primal, grad = execute(records, file, q, code, inputs, s, stats)
        assert primal[s] == total % q
        initial = file.price()
        residues = [inputs[i]*file.read(i) % q for i in range(s)]
        assert residues == [z % q for z in pins] == [inputs[i]*grad[i] % q for i in range(s)]
        assert file.price()-initial == s*port(A, size, b) <= s*V
        assert initial <= cost(A, len(code)+1, size, b) <= cost(A, L+1, s+L, b)
        charges += file.price()
        inverse = pow(modulus, -1, q)
        values = [u+modulus*((v+radius-u)*inverse % q)
                  for u, v in zip(values, residues, strict=True)]
        modulus *= q
    assert modulus > 2*radius and [v-radius for v in values] == pins
    assert charges <= additional and charges == stats["charged"]+s*sum(
        port(A, s+len(code)-1, b) for _, code in programs)
    print("Two dirty banks across odd primes", dict(stats))
    print("Prime count, b, A, min/max length, charges with site reads, allowance",
          (t, b, A, min(lengths), m, charges, additional))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    rng = Random(182940)
    ports(rng)
    alias_trials(rng)
    profile()
