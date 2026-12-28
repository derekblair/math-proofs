"""Check the host-independent odd-prime schedule with python3 -B.

Compile in each field, execute on one dirty record slice and reconstruct
every signed pin. Only the touched prefix and a guard are materialized.
The price identity uses the full quota widths. Factor discovery, program
selection and allocation are outside the model.
"""
from collections import Counter
from itertools import permutations, product
from math import prod
from random import Random

from check_archive import bank, c, marking, search
from check_cut_load import rational
from check_cut_program import Dag, compile_cut, decompose
from check_cut_records import Slice, dirty, execute, prices
from check_rank_scale import fifth, scale
from check_stored_dag import fee
from check_stored_jet import cuts, literal
from check_tiled import coefficients, multiply


def screen(t):
    """Charge PrimeTable.direct for D = 2, including the discarded prime."""
    N = search(t+1)
    b = c(N)
    composite = bytearray(N+1)
    writes = 0
    for d in range(2, N+2):
        for j in range(2*d, N+1, d):
            composite[j] = 1
            writes += 1
    primes = [q for q in range(2, N+1) if not composite[q]]
    qs = [q for q in primes if 2 % q][:t]
    assert tuple(qs) == bank(t)[1:t+1] and len(qs) == t
    assert all(q <= N <= 2**b and 16 % q for q in qs)
    # Each row has one initial doubling and one final failed comparison.
    columns = 2*c(2*(N+1)+1)*(writes+N)
    assert columns <= marking(N)
    return qs, b, columns+len(primes)*c(2+1)*(b+1)


def allowance(n, e, r, p, b):
    d, h, multiplier = c(n), 0, 1
    for j in range(p):
        h = 2*h+1
        multiplier = (j+1)*multiplier+j+4
    grid = fifth((4*(10000*(b+1)+2))**5*4**14-1)+1
    rows = 4*d*p*(d+2)*(4*b+1+h+3)
    factor = rows+(2*d+12)*(d+2)**p*(4*p+10+2*grid)
    return e*r+(n+1)*scale(r, p), (factor+1)*multiplier+2


def out_cost(offset, s, h):
    w, r = h+1, s.bit_length()
    A = (offset+s*w).bit_length()
    port = w*(A+2)+2*A*r+A+w*A
    return port+(r+w+1)


def write(rng, offset, h, signed, pins):
    """Use role-major order. The destination starts independently dirty."""
    s, w = len(pins), h+1
    end = offset+s*w
    A, r = end.bit_length(), s.bit_length()
    data = dirty(rng, end+19)
    before = data[:]
    probes = columns = transfers = 0
    for i, value in enumerate(signed):
        word = value+(1 << h)
        assert abs(value) < 1 << h and 0 <= word < 1 << w
        transfers += r+w+1
        pos = 0
        for j in reversed(range(r)):
            pos = 2*pos+w*(i >> j & 1)
            columns += 2*A
        pos += offset
        columns += A
        assert pos == offset+i*w
        for j in range(w):
            data[pos] = word >> j & 1
            pos += 1
            assert pos < 1 << A
            probes += 1
            columns += A
    assert data[:offset] == before[:offset] and data[end:] == before[end:]
    decoded = [sum(data[offset+i*w+j] << j for j in range(w))-(1 << h) for i in range(s)]
    assert decoded == pins
    traffic = probes*(A+2)+columns+transfers
    assert traffic == s*out_cost(offset, s, h)
    print("Output offset, width, bits, columns, transfers, traffic:",
          (offset, w, probes, columns, transfers, traffic))


def price_eq(n, p, M, Q, C, t, b, screen_cost, out):
    """Compare the joint execution charge to both affine expansions."""
    L, s, k = Q*C, (p+2)*n, b*t+1
    a, w = c(s+L), (L+1).bit_length()
    stride = 2+3*a+2*b
    A = ((L+1)*stride).bit_length()
    port, access, extra = prices(A, L+1, a, b)
    reg, frame, mul = a+b+1, w+stride+1, 4*(b+1)*b
    bus = k+3*b+1
    common = 8*(b+1)*k+2*b*mul+2*k*(b+1)
    value = 4*(b+1)*k+4*(b+1)+2*mul+2*k*b+k
    point = 4*(b+1)*c(M+1)+2*reg+mul
    shift = t*(14*b*t+4*b+6)+5*b+6
    delivery = shift+(s+1)*k+2*t*(s+1)*k+s*k+t*bus*max(0, s-1)
    opening = fee(b, s+L, L)+extra
    limit = screen_cost+t*(opening+common)+s*(t*point+t*value+k)+delivery

    record = port+frame+3*access
    setup = 3*frame+4*w+b+6
    tick = 5*frame+5*w+5+3*(2*(b+1)+mul)+9*reg
    fixed = screen_cost+t*(setup+common)+shift+k+2*t*k+t*(record+access)
    gate = t*(tick+2*reg+record)
    site = t*(2*reg+point+value+2*k+bus)+3*k
    slack = t*bus*min(s, 1)
    assert limit+slack == fixed+L*gate+s*site
    rate = C*gate+(2+p)*site
    assert Q >= n and limit+slack+(2+p)*(Q-n)*site == fixed+Q*rate
    N, factor = search(t+1), 8*(c(t+2)+1)
    search_rate = 2*c(2*(N+1)+1)*(b+2)*factor+(factor+1)*2*(b+1)
    assert screen_cost <= marking(N)+(N+1)*2*(b+1) <= (t+2)*search_rate
    direct = fixed-screen_cost+(t+2)*search_rate
    assert limit+s*out <= direct+Q*(rate+(2+p)*out)
    print("Quota, coefficient, screening, limit, bus slack:", (Q, C, screen_cost, limit, slack))
    return A, opening


def complete_program(order, q, tensor, stats):
    """Five vertices, three middle roles. The root reaches the moment cutoff."""
    tape = Dag(5, 3)
    d = (c(5)+2)*1
    assert len(order) == d
    # Exercise the entire padded tile at q=3. In later fields omit
    # all-zero outer blocks, since both active rectangles fit in 4x4.
    size = 4**((c(d)+1)//2) if q == 3 else 4

    class Term:
        def __init__(self, address):
            self.address = address

        def __add__(self, y):
            if isinstance(y, int):
                assert y == 0
                return self
            return Term(tape.gate("add", self.address, y.address))

        __radd__ = __add__

        def __mul__(self, y):
            if isinstance(y, int):
                if not y % q:
                    return 0
                if y % q == 1:
                    return self
                y = Term(tape.coeff(y % q))
            return Term(tape.gate("mul", self.address, y.address))

        __rmul__ = __mul__

        def __mod__(self, modulus):
            assert modulus == q
            return self  # Each gate reduces in the interpreter.

    one = Term(tape.one)
    u, v, *middle = [[Term(i) for i in row] for row in tape.rows]
    sides = order[:2], order[2:]

    def table(side, row, kept, choices):
        # For x,y on opposite shores the middle sum is the sum over
        # this shore except x plus the sum over the other shore except y.
        sums = {x: [sum(w[z] for z in side if z != x) for w in kept] for x in side}
        a = [[0]*size for _ in range(size)]
        b = [[0]*size for _ in range(size)]
        for i, x in enumerate(side):
            a[0][i], a[1][i] = row[x], row[x]*sums[x][0]
            for j, bits in enumerate(choices):
                b[i][j] = prod((sums[x][h+1] for h, use in enumerate(bits) if use), start=one)
        stats.update(moment_tiles=1, full_tiles=size == 16)
        return multiply(a, b, q, tensor)

    def leaf(kept):
        # The smaller descendant rectangles use direct dot products.
        result = sum(u[x]*v[y]*prod(sum(w[z] for z in order if z != x and z != y)
                                    for w in kept)
                     for side in sides for x, y in permutations(side, 2))
        choices = list(product((0, 1), repeat=len(kept)-1))
        for s, t in permutations(sides):
            left, right = table(s, u, kept, choices), table(t, v, kept, choices)
            result += sum(left[i][j]*right[1-i][len(choices)-1-j]
                          for i in range(2) for j in range(len(choices)))
        return result

    def eliminate(rows, kept):
        if not rows:
            return leaf(kept)
        head, *tail = rows
        result = eliminate(tail, kept+[head])
        for j, row in enumerate(tail):
            merged = [x*y for x, y in zip(head, row, strict=True)]
            result += -1*eliminate(tail[:j]+[merged]+tail[j+1:], kept)
        return result

    code = tape.code(eliminate(middle, []).address)
    stats.update(programs=1, instructions=len(code))
    return code


def profile(adj, tensor=None):
    n, M, p = len(adj), 2, 3
    order = tuple(range(n))
    root = order[:n//2], order[n//2:]
    tables = {st: rational(adj, *st) for st in cuts(order)}
    ranks = {st: len(w) for st, (_, w) in tables.items()}
    r = max(ranks.values())
    if tensor is None:
        assert tables[root][0] == 9 and ranks[root] == r == 4
    else:
        assert n == 5 and r == 1 and all(adj[x] == set(order)-{x} for x in order)
    radius = (n*M)**(2+p)
    t = c(2*radius+1)
    qs, b, cost = screen(t)
    assert qs[0] == 3 and 2*radius < prod(qs) < 2**(b*t+1)
    Q, C = allowance(n, sum(map(len, adj)), r, p, b)
    offset, h = 13, radius.bit_length()
    A, opening = price_eq(n, p, M, Q, C, t, b, cost, out_cost(offset, (2+p)*n, h))
    stats, programs = Counter(), []
    for q in qs:
        bases = decompose(adj, order, q, stats)
        assert bases.keys() == ranks.keys()
        for st, factors in bases.items():
            rank = ranks[st]
            assert len(factors) == rank-int(q == 3 and rank == 4)
            stats["drops"] += len(factors) < rank
        if tensor is None:
            code = compile_cut(adj, order, bases, q, p, stats, hybrid=True)
        else:
            code = complete_program(order, q, tensor, stats)
        assert len(code) <= Q*C
        programs.append((q, code))
    if tensor is None:
        assert stats["drops"] == 2 and stats["direct"] and not stats["expanded"]
    else:
        assert stats["moment_tiles"] == 24*t and stats["full_tiles"] == 24
    stats["rank_columns"] = stats.pop("columns")

    rng = Random(93182)
    rows = [[rng.randint(-M, M) for _ in order] for _ in range(p+2)]
    total, pins = literal(adj, rows, stats)
    assert min(pins) < 0 < max(pins) and stats["cancelled"] and stats["zero_weights"]
    inputs, s = sum(rows, []), len(pins)
    lengths = [len(code) for _, code in programs]
    L = max(lengths)
    used = (L+1)*(2+3*c(s+L-1)+2*b)
    data = dirty(rng, used+17)
    guard = data[used:]
    modulus, values = 1, [0]*s
    for q, code in reversed(programs):
        size = s+len(code)-1
        records = Slice(data, 0, A, len(code)+1, c(size), b)
        assert records.end <= used
        assert fee(b, size, len(code))+prices(A, records.n, records.a, b)[2] <= opening
        x = [v % q for v in inputs]+[0]*(size-s)
        file, gradient = execute(records, q, code, x, s, stats)
        residues = [v*gradient[i] % q for i, v in enumerate(inputs)]
        assert data[used:] == guard and file[s] == total % q
        assert residues == [z % q for z in pins]
        inverse = pow(modulus, -1, q)
        values = [u+modulus*((v+radius-u)*inverse % q)
                  for u, v in zip(values, residues, strict=True)]
        modulus *= q
        assert values == [(z+radius) % modulus for z in pins]
    signed = [v-radius for v in values]
    assert signed == pins and stats["runs"] == t
    write(rng, offset, h, signed, pins)
    print("n, primes, bits, lengths, dirty prefix:", (n, qs, b, (min(lengths), L), used))
    print("Packed signed profile:", dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    # Complete halves with the matching deleted between halves in both directions.
    profile([{y for y in range(8) if y % 4 != x % 4} for x in range(8)])
    profile([set(range(5))-{x} for x in range(5)], coefficients())
