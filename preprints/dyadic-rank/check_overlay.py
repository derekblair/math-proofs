"""Check instruction delivery and reverse frames in the same cells.

Run with python3 -B and assertions enabled. Size the workspace from the
expression trees, then compare emission with the full tape. The word solver
reads only the packed store after emission. Extra tags detect stale reads.
"""
from collections import Counter
from itertools import chain, product

from check_archive import bank, c, search
from check_compact import more_cases, solve
from check_controller import field_words, retreat
from check_direct import before
from check_joint import cases, check_output, literal
from check_pair import compile_host, factor, stress
from check_segments import advance, pack, previous, restore, split, unpack


def direct_pairs(graph, p):
    n = len(graph)
    for x, y in product(range(n), repeat=2):
        images = sorted(a for a in set(graph[x]) if a not in (x, y) and y in graph[a])
        if x != y and len(images) >= p:
            yield x, y, images


def formulas(n, p, pairs, *, tail_first=False):
    """Literals are integers, leaves are singletons, binary nodes are triples."""

    def gather(terms):
        acc = 0
        # Lean collect makes the head the right child of the tail's sum.
        for term in reversed(terms) if tail_first else terms:
            acc = ('add', acc, term)
        return acc

    def inject(rows):
        if not rows:
            return 1
        first, *tail = rows
        free = ('mul', gather(first), inject(tail))
        collisions = []
        for i, row in enumerate(tail):
            merged = [('mul', a, b) for a, b in zip(first, row, strict=True)]
            collisions.append(inject(tail[:i]+[merged]+tail[i+1:]))
        return 'add', free, ('mul', gather(collisions), -1)

    for x, y, images in pairs:
        rows = [[(i*n+a,) for a in images] for i in range(2, p+2)]
        yield 'mul', ('mul', (x,), (n+y,)), inject(rows)


def emit(tree, j):
    if isinstance(tree, int):
        yield 'const', j, tree, None
    elif len(tree) == 1:
        yield 'const', j, 1, None
        yield 'mul', j, j, tree[0]
    else:
        op, left, right = tree
        yield from emit(left, j)
        yield from emit(right, j+1)
        yield op, j, j, j+1


def survey(trees, width):
    """Advance the cursor directly on the tree. A leaf needs two instructions."""
    fee = 1  # Last pair test

    def tick(pos):
        nonlocal fee
        fee += width
        nxt = advance(width, pos)
        assert nxt < 1 << width
        return nxt

    def visit(tree, pos):
        if isinstance(tree, int):
            return tick(pos)
        if len(tree) == 1:
            return tick(tick(pos))
        _, left, right = tree
        return tick(visit(right, visit(left, pos)))

    high = 0
    for tree in reversed(trees):  # measureParts visits the tail first
        top = tick(visit(tree, 0))  # Include the stop record
        high = top if before(width, high, top) else high
        fee += 2*(width+1)+1
    return high, fee


class Overlay:
    def __init__(self, graph, p, stats, pairs=None):
        n = len(graph)
        self.base = (p+2)*n
        self.cells = self.base+3*p+2
        source = direct_pairs(graph, p) if pairs is None else pairs
        self.trees = list(formulas(n, p, source, tail_first=pairs is not None))
        coeff = factor(p, 2)+7
        self.capacity = (n+1)*coeff
        self.width = c(self.capacity+1)
        self.depth, fee = survey(self.trees, self.width)
        if pairs is None:
            program, counts = compile_host(graph, p)
            parts = split(program, self.base, self.cells-self.base)
            for tree, ref in zip(self.trees, parts, strict=True):
                assert list(emit(tree, self.base)) == ref
            lengths = list(map(len, parts))
            self.bound = counts['volume']*coeff
            assert not p or self.bound <= 2*counts['walks']*coeff
        else:
            lengths = [sum(1 for _ in emit(tree, self.base)) for tree in self.trees]
            self.bound = sum(len(images)+1 for _, _, images in pairs)*coeff
        self.length = sum(lengths)
        e = len(lengths)
        assert self.depth == max(lengths, default=-1)+1
        assert self.depth <= min(self.capacity, self.length+e)
        assert fee == 1+(self.length+e)*self.width+e*(2*(self.width+1)+1)
        assert self.length+e <= self.bound
        stats.update(hosts=1, empty=not lengths, pairs=e, instructions=self.length,
                     survey=fee, occupied=self.depth, reserved=self.capacity)

    def fixed_memory(self, bits):
        # The tag and payload deliberately differ from the all-zero stop payload.
        poison = (1 << (2+3*c(self.cells)+2*bits))-1
        return [(None, poison)]*self.capacity

    def initialize(self, bits, stats):
        """Append exactly the surveyed number of stops, even for an empty bank."""
        width = self.width
        payload = 3*c(self.cells)+2*bits
        stop, port = 3 << payload, 2+payload+width+1
        mem, i, fee = [], 0, 0
        while True:
            fee += width+1
            if not before(width, i, self.depth):
                break
            assert i == len(mem) < self.depth
            mem.append((None, stop))
            i = advance(width, i)
            fee += port+width
        assert i == len(mem) == self.depth
        assert fee == self.depth*(port+2*width+1)+width+1
        stats.update(initializations=1, initialized=i, init_fee=fee)
        return mem

    def programs(self, stats):
        """Stream one instruction iterator per pair into the shared store."""
        for tree in self.trees:
            yield emit(tree, self.base)

    def sweep(self, rows, q, bits, mem, stats, ripple=False):
        assert 2 <= q <= 1 << bits
        minus = retreat(bits+1, q)
        assert minus == q-1 < 1 << bits
        addr, width = c(self.cells), self.width
        assert self.depth <= len(mem) <= self.capacity < 1 << width
        stop = 3 << (3*addr+2*bits)
        reg, port = bits+addr+1, 2+3*addr+2*bits+width+1
        r = [x % q for row in rows for x in row] + [0]*(self.cells-self.base)
        adj = [0]*self.cells
        if ripple:
            plus, times = field_words(bits, q)
            multiply = lambda x, y: times(x, bits, y)
        else:
            plus = lambda x, y: (x+y) % q
            multiply = lambda x, y: (x*y) % q
        add, mul = 2*(bits+1), 4*(bits+1)*bits
        writes = reads = pops = literals = total = columns = extra = 0
        access = 1  # Final pair test
        e = 0
        for program in self.programs(stats):
            e += 1
            code, frame = object(), object()
            i = 0
            for op, j, a, b in program:
                u = 0
                if op == 'const':
                    assert a in (0, 1, -1)
                    u = 0 if a == 0 else 1 if a == 1 else minus
                    assert u == a % q
                    a = b = j
                    literals += 1
                assert self.base <= j < self.cells and 0 <= a < self.cells and 0 <= b < self.cells
                mem[i] = code, pack(addr, bits, op, j, a, b, u, 0)
                i = advance(width, i)
                writes += 1
                extra += port+width+2
            assert i < len(mem) < 1 << width
            mem[i] = code, stop
            extra += port
            i = 0
            while True:
                mark, word = mem[i]
                assert mark is code
                extra += port
                if word >> (3*addr+2*bits) == 3:
                    assert word == stop and reads == writes
                    break
                op, j, a, b, u, v = unpack(addr, bits, word)
                if op == 'const':
                    assert a == b == j and v == 0
                    r[j], u = u, 0
                elif op == 'add':
                    r[j] = plus(r[a], r[b])
                    columns += 3*add
                else:
                    u, v = r[a], r[b]
                    r[j] = multiply(u, v)
                    columns += 3*mul+2*add
                assert 0 <= r[j] < q
                mem[i] = frame, pack(addr, bits, op, j, a, b, u, v)
                i = advance(width, i)
                reads += 1
                access += 3*reg+port+width+1
            total += r[self.base]  # Diagnostic only
            adj[self.base] = 1
            access += reg+2  # Seed, successful pair test and forward stop test
            while True:
                pos = previous(width, i)
                access += width+1
                if pos is None:
                    assert i == 0 and pops == reads
                    break
                i = pos
                mark, word = mem[i]
                assert mark is frame
                restore(adj, unpack(addr, bits, word), plus, multiply)
                pops += 1
                access += 6*reg+port
            assert not any(adj[self.base:])
        assert writes == reads == pops == self.length
        assert extra == reads*(2*port+width+2)+e*2*port
        assert access == reads*(9*reg+2*port+2*(width+1))+e*(reg+width+3)+1
        rate = 3*(add+mul)+9*reg+4*port+3*width+4
        limit = reads*rate+e*(reg+width+3+2*port)+1
        assert extra+access+columns <= limit <= self.bound*rate+1
        stats.update(sweeps=1, segments=e, literals=literals, writes=writes, reads=reads,
                     pops=pops, prepare=bits+2, delivery=extra, body_limit=limit,
                     body_used=extra+access+columns, scalings=self.base)
        out = {divmod(i, len(rows[0])): multiply(r[i], adj[i]) for i in range(self.base)}
        return total % q, out


def compare(plan, rows, q, bits, mem, stats, total, exact, ripple=False):
    z, out = plan.sweep(rows, q, bits, mem, stats, ripple)
    assert z == total % q and all(v == exact[j] % q for j, v in out.items())
    return out.__getitem__


def check(graph, order, rows, stats, tight, make_plan=Overlay):
    plan = make_plan(graph, len(rows)-2, stats)
    total, exact = literal(graph, order, rows)
    if tight is not None:
        for q in (2, 3, 7, 17):
            bits = c(q)
            mem = plan.initialize(bits, tight)
            compare(plan, rows, q, bits, mem, tight, total, exact, ripple=True)
    radius = (len(graph)*max([1]+[abs(x) for row in rows for x in row]))**len(rows)
    t = c(2*radius+1)
    bits, qs = c(search(t)), bank(t)[:t]
    mem = plan.initialize(bits, stats)
    fixed = plan.fixed_memory(bits)

    def read_at(q):
        read = compare(plan, rows, q, bits, mem, stats, total, exact)
        reference = compare(plan, rows, q, bits, fixed, Counter(), total, exact)
        assert all(read(j) == reference(j) for j in keys)
        return read

    keys = list(product(range(len(rows)), range(len(graph))))
    result = solve(bits, bits*t+1, qs, read_at, radius, keys, exact, stats) if qs else {}
    assert result == {j: exact[j] for j in keys}
    for role in range(len(rows)):
        assert sum(result[role, x] for x in order) == total
    check_output(result, radius, stats)
    stats.update(entries=len(keys), row_sums=len(rows))


def exhaustive(make_plan=Overlay):
    order = (3, 0, 1, 2)
    edges = [(x, y) for x in order for y in order if x != y]
    tables = ([[1, -2, 1, 0], [1, 2, 1, 1], [0, 1, -1, 2], [0, -2, 2, -4]],
              [[2, 3, -1, -2], [-1, 3, 1, 2], [1, 0, 2, -3], [2, -3, -1, 1]])
    stats = Counter()
    for mask in range(1 << len(edges)):
        graph = [[] for _ in order]
        for i, (x, y) in enumerate(edges):
            if mask >> i & 1:
                graph[x].append(y)
        plan = make_plan(graph, 2, stats)
        mem = plan.fixed_memory(3)
        for rows in tables:
            total, exact = literal(graph, order, rows)
            for q in (2, 3, 5):
                compare(plan, rows, q, 3, mem, stats, total, exact)
    assert stats['hosts'] == 4096 and stats['scalings'] == 4096*2*3*16
    print('exhaustive directed hosts', stats)


def main():
    tight = Counter()
    for name, inputs in [('previous', chain(cases(), more_cases())), ('stress', stress())]:
        stats = Counter()
        for case in inputs:
            check(*case, stats, tight if name == 'previous' else None)
        assert stats['initializations'] == stats['hosts']
        assert stats['initialized'] == stats['occupied']
        assert stats['sweeps'] == stats['reciprocals'] == stats['openings']
        assert stats['entries'] == stats['output_words'] and stats['scalings'] == stats['queries']
        print(name, stats)
    assert tight['sweeps'] == 56 and tight['scalings'] == 656
    print('tight ripple', tight)
    exhaustive()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
