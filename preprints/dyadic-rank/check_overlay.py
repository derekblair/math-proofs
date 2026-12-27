"""Check instruction delivery and reverse frames in the same cells.

Run with python3 -B and assertions enabled. Compare the expression emitter
with the full tape once per host. The word solver reads only the packed
store after emission. The extra object tags detect stale reads in the test.
"""
from collections import Counter
from itertools import chain, product

from check_archive import bank, c, search
from check_compact import more_cases, solve
from check_controller import field_words, retreat
from check_joint import cases, check_output, literal
from check_pair import compile_host, factor, stress
from check_segments import advance, pack, previous, restore, split, unpack


def formulas(graph, p):
    """Literals are integers, leaves are singletons, binary nodes are triples."""
    n = len(graph)

    def gather(terms):
        acc = 0
        for term in terms:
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

    for x, y in product(range(n), repeat=2):
        images = sorted(a for a in set(graph[x]) if a not in (x, y) and y in graph[a])
        if x != y and len(images) >= p:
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


class Overlay:
    def __init__(self, graph, p, stats):
        n = len(graph)
        self.base = (p+2)*n
        self.cells = self.base+3*p+2
        self.trees = list(formulas(graph, p))
        program, counts = compile_host(graph, p)
        parts = split(program, self.base, self.cells-self.base)
        for tree, ref in zip(self.trees, parts, strict=True):
            assert list(emit(tree, self.base)) == ref
        self.length = sum(map(len, parts))
        self.peak = max(map(len, parts), default=0)
        coeff = factor(p, 2)+7
        self.capacity = (n+1)*coeff
        self.bound = counts['volume']*coeff
        assert self.length+len(parts) <= self.bound
        assert not p or self.bound <= 2*counts['walks']*coeff
        assert self.peak+1 <= self.capacity
        stats.update(hosts=1, empty=not parts, pairs=len(parts), instructions=self.length,
                     occupied=self.peak+bool(parts), reserved=self.capacity)

    def memory(self, bits, tight=False):
        # The tag and payload deliberately differ from the all-zero stop payload.
        poison = (1 << (2+3*c(self.cells)+2*bits))-1
        size = self.peak+1 if tight else self.capacity
        return [(None, poison)]*size

    def sweep(self, rows, q, bits, mem, stats, ripple=False):
        assert 2 <= q <= 1 << bits
        minus = retreat(bits+1, q)
        assert minus == q-1 < 1 << bits
        addr, width = c(self.cells), c(len(mem)+1)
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
        for tree in self.trees:
            code, frame = object(), object()
            i = 0
            for op, j, a, b in emit(tree, self.base):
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
        e = len(self.trees)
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


def check(graph, order, rows, stats, tight):
    plan = Overlay(graph, len(rows)-2, stats)
    total, exact = literal(graph, order, rows)
    if tight is not None:
        for q in (2, 3, 7, 17):
            bits = c(q)
            mem = plan.memory(bits, tight=True)
            compare(plan, rows, q, bits, mem, tight, total, exact, ripple=True)
    radius = (len(graph)*max([1]+[abs(x) for row in rows for x in row]))**len(rows)
    t = c(2*radius+1)
    bits, qs = c(search(t)), bank(t)[:t]
    mem = plan.memory(bits)

    def read_at(q):
        return compare(plan, rows, q, bits, mem, stats, total, exact)

    keys = list(product(range(len(rows)), range(len(graph))))
    result = solve(bits, bits*t+1, qs, read_at, radius, keys, exact, stats) if qs else {}
    assert result == {j: exact[j] for j in keys}
    for role in range(len(rows)):
        assert sum(result[role, x] for x in order) == total
    check_output(result, radius, stats)
    stats.update(entries=len(keys), row_sums=len(rows))


def exhaustive():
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
        plan = Overlay(graph, 2, stats)
        mem = plan.memory(3)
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
