"""Check the segmented reverse sweeps. Run with python3 -B and assertions.

Cut the previous compiler's tape at the outer additions. Keep the input
adjoints across segments and reuse a dirty frame array across primes.
The independent reference enumerates signed injections directly.
"""
from collections import Counter
from functools import cache
from itertools import chain, product

from check_archive import bank, c, search
from check_compact import more_cases, solve
from check_controller import field_words, retreat
from check_direct import adc
from check_joint import cases, check_output, literal
from check_pair import compile_host, factor, stress


@cache
def advance(width, pos):
    return adc(width, pos, 1)


previous = cache(retreat)


def split(program, base, scratch):
    """Remove the outer accumulator and shift only scratch addresses."""
    assert program[0] == ('const', base, 0, None)
    segments, part = [], []
    for op, j, a, b in program[1:]:
        if j == base:
            assert (op, a, b) == ('add', base, base+1) and part
            segments.append(part)
            part = []
            continue
        assert base < j <= base+scratch
        if op == 'const':
            assert a in (-1, 0, 1) and b is None
        else:
            assert op in ('add', 'mul') and a == j and b != base
            assert 0 <= b <= base+scratch
            a, b = a-1, b-1 if b > base else b
        part.append((op, j-1, a, b))
    assert not part
    return segments


def pack(addr, bits, op, j, a, b, u, v):
    if bits is None:  # Unbounded integer reference
        return op, j, a, b, u, v
    z = ('const', 'add', 'mul').index(op)
    z = (((z << addr | j) << addr | a) << addr | b)
    z = (z << bits | u) << bits | v
    assert 0 <= z < 1 << (2+3*addr+2*bits)
    return z


def unpack(addr, bits, z):
    if bits is None:
        return z
    z, v = divmod(z, 1 << bits)
    z, u = divmod(z, 1 << bits)
    z, b = divmod(z, 1 << addr)
    z, a = divmod(z, 1 << addr)
    op, j = divmod(z, 1 << addr)
    return ('const', 'add', 'mul')[op], j, a, b, u, v


def restore(adj, frame, plus, multiply):
    op, j, a, b, u, v = frame
    g, adj[j] = adj[j], 0
    if op != 'const':
        adj[a] = plus(adj[a], g if op == 'add' else multiply(v, g))
        adj[b] = plus(adj[b], g if op == 'add' else multiply(u, g))


def check_aliases():
    """Compare every three-register read/write pattern with a transposed Jacobian."""
    checked = 0
    ids = range(3)
    addr = c(len(ids))
    for q in (2, 3):
        bits = c(q)
        plus, times = field_words(bits, q)

        def multiply(x, y):
            return times(x, bits, y)

        files = list(product(range(q), repeat=3))
        for j, a, b in product(ids, repeat=3):
            for values, old in product(files, repeat=2):
                for op in ('add', 'mul'):
                    u, v = (values[a], values[b]) if op == 'mul' else (0, 0)
                    z = pack(addr, bits, op, j, a, b, u, v)
                    adj = list(old)
                    restore(adj, unpack(addr, bits, z), plus, multiply)
                    for i in ids:
                        deriv = (i == a)*(v if op == 'mul' else 1)
                        deriv += (i == b)*(u if op == 'mul' else 1)
                        expected = (i != j)*old[i] + old[j]*deriv
                        assert adj[i] == expected % q
                    checked += 1
    assert checked == 2*3**3*(2**6+3**6)
    print('aliased register updates', checked)


class Schedule:
    def __init__(self, graph, p, stats):
        n = len(graph)
        self.base, self.scratch = (p+2)*n, 3*p+2
        program, counts = compile_host(graph, p)
        self.segments = split(program, self.base, self.scratch)
        coefficient = factor(p, 2)+7
        capacity = (n+1)*coefficient
        self.frames = [None]*capacity
        self.width = c(capacity+1)
        self.instructions = sum(map(len, self.segments))
        peak = max(map(len, self.segments), default=0)
        assert len(self.segments) == counts['pairs']
        assert self.instructions + counts['pairs'] + 1 == len(program)
        assert self.instructions <= counts['volume']*coefficient
        assert peak <= capacity < 1 << self.width
        stats.update(hosts=1, empty=not self.segments, pairs=len(self.segments),
                     full=len(program), segmented=self.instructions, peaks=peak,
                     reserved=capacity)

    def run(self, rows, q=None, *, bits=None, ripple=False, stats=None):
        """Use one seed per pair, then one final multiplication per input."""
        base, width = self.base, self.width
        n = len(rows[0])
        assert base == len(rows)*n
        words = [x for row in rows for x in row]
        if q is None:
            reduce = lambda x: x
        else:
            bits = bits if bits is not None else c(q)
            assert 2 <= q <= 1 << bits
            reduce = lambda x: x % q
        if ripple:
            plus, times = field_words(bits, q)
            ell = c(1+max([1]+list(map(abs, words))))
            values = [times(q-1 if x < 0 else 1, ell, abs(x)) for x in words]
            assert values == list(map(reduce, words))
            multiply = lambda x, y: times(x, bits, y)
        else:
            values = list(map(reduce, words))
            plus = lambda x, y: reduce(x+y)
            multiply = lambda x, y: reduce(x*y)
        regs = values + [0]*self.scratch
        adj = [0]*len(regs)
        addr = c(len(regs))
        reg = (bits or 0)+addr+1
        frame = 2+3*addr+2*(bits or 0)+width+1
        pos = pushes = pops = total = adds = products = 0
        fee = 1  # Final pair list test
        for part in self.segments:
            marker = object()  # Instrumentation flags stale reads from prior pairs.
            fee += 1
            for op, j, a, b in part:
                assert 0 <= pos < len(self.frames)
                if op == 'const':
                    regs[j] = reduce(a)
                    a = b = j
                    u = v = 0
                elif op == 'add':
                    adds += 1
                    regs[j] = plus(regs[a], regs[b])
                    u = v = 0
                else:
                    products += 1
                    u, v = regs[a], regs[b]
                    regs[j] = multiply(u, v)
                assert all(0 <= i < len(regs) for i in (j, a, b))
                if q is not None:
                    assert 0 <= u < q and 0 <= v < q and 0 <= regs[j] < q
                self.frames[pos] = (marker, pack(addr, bits, op, j, a, b, u, v))
                pos = advance(width, pos)
                pushes += 1
                fee += 3*reg+frame+width+1
            assert pos == len(part)
            total = plus(total, regs[base])  # Reference diagnostic only.
            adj[base] = 1
            fee += 1+reg  # End of forward pass and seed
            while True:
                index = previous(width, pos)
                fee += width+1
                if index is None:
                    assert pos == 0
                    break
                assert 0 <= index == pos-1 < len(self.frames)
                pos = index
                seen, z = self.frames[pos]
                assert seen is marker
                restore(adj, unpack(addr, bits, z), plus, multiply)
                pops += 1
                fee += 6*reg+frame
            assert not any(adj[base:])
        assert pushes == pops == self.instructions
        assert regs[:base] == values
        assert fee == pushes*(9*reg+2*frame+2*(width+1))+len(self.segments)*(reg+width+3)+1
        if stats is not None:
            add, mul = 2*(bits+1), 4*(bits+1)*bits
            columns = 3*adds*add + products*(3*mul+2*add)
            assert columns <= pushes*3*(add+mul)
            setup, loads = 2*len(regs)*reg, 2*base*reg
            body = pushes*(3*(add+mul)+9*reg+2*frame+2*(width+1))
            limit = body+len(self.segments)*(reg+width+3)+1
            assert columns+fee <= limit
            stats.update(sweeps=1, segments=len(self.segments), pushes=pushes,
                         init_writes=setup, scale_reads=loads, body_limit=limit,
                         pops=pops, scalings=base, access_units=fee,
                         sweep_columns=columns, saved_columns=len(self.segments)*3*add)
        return total, {divmod(i, n): multiply(regs[i], adj[i]) for i in range(base)}


def check(graph, order, rows, stats, ripple):
    n, h = len(graph), len(rows)
    schedule = Schedule(graph, h-2, stats)
    total, exact = literal(graph, order, rows)
    integer, table = schedule.run(rows)
    assert total == integer and len(table) == n*h
    assert all(table[key] == exact[key] for key in table)
    if ripple:
        for q in (2, 3, 7, 17):
            z, out = schedule.run(rows, q, ripple=True)
            assert z == total % q and all(out[key] == exact[key] % q for key in table)
            stats.update(ripple=1, ripple_scalings=len(table))

    radius = (n*max([1]+[abs(x) for row in rows for x in row]))**h
    rounds = c(2*radius+1)
    b = c(search(rounds))
    qs = bank(rounds)[:rounds]
    assert len(qs) == rounds

    def read_at(q):
        z, out = schedule.run(rows, q, bits=b, stats=stats)
        assert z == total % q and all(out[key] == exact[key] % q for key in table)
        return out.__getitem__

    result = solve(b, b*rounds+1, qs, read_at, radius, list(table), exact, stats) if qs else {}
    assert result == table
    for role in range(h):
        assert sum(result[role, x] for x in order) == total
    stats.update(entries=len(table), row_sums=h, rounds=rounds)
    check_output(result, radius, stats)


def exhaustive():
    order = (3, 0, 1, 2)
    edges = [(x, y) for x, y in product(order, repeat=2) if x != y]
    rows1 = [[1, -2, 1, 0], [1, 2, 1, 1], [0, 1, -1, 2], [0, -2, 2, -4]]
    rows2 = [[2, 3, -1, -2], [-1, 3, 1, 2], [1, 0, 2, -3], [2, -3, -1, 1]]
    stats = Counter()
    for mask in range(1 << len(edges)):
        graph = [[] for _ in order]
        for i, (x, y) in enumerate(edges):
            if mask >> i & 1:
                graph[x].append(y)
        schedule = Schedule(graph, 2, stats)
        for rows in (rows1, rows2):
            total, exact = literal(graph, order, rows)
            for q in (None, 2, 3):
                z, out = schedule.run(rows, q)
                assert z == (total % q if q else total)
                for key in product(order, repeat=2):
                    assert out[key] == (exact[key] % q if q else exact[key])
                stats.update(comparisons=len(out))
    assert stats['hosts'] == 4096 and stats['comparisons'] == 4096*2*3*16
    print('exhaustive directed hosts', stats)


def main():
    check_aliases()
    for name, inputs in [('previous', chain(cases(), more_cases())), ('stress', stress())]:
        stats = Counter()
        for case in inputs:
            check(*case, stats, ripple=name == 'previous')
        assert stats['sweeps'] == stats['rounds'] == stats['reciprocals']
        assert stats['scalings'] == stats['queries']
        assert stats['entries'] == stats['output_words']
        assert stats['pushes'] == stats['pops']
        print(name, stats)
    exhaustive()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
