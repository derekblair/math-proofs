"""Compile full extrema tables, then compare every signed pair with literal sums."""

from array import array
from collections import Counter, defaultdict
from functools import cache
from itertools import product

from jump_count_program_replay import Plan, value as decode_word
from jump_extrema_tables_replay import coalesce, reference, union
from jump_orientation_replay import evaluate
from jump_required_subsets_signed_replay import cover_reduction, direct, weak_orders
from jump_slot_leaves_replay import three_grids


def views(colors):
    pins = tuple(product(sorted(set(colors.values())), (0, 1)))
    for ranks in weak_orders(len(pins)):
        for flags in product((False, True), repeat=len(pins)):
            yield tuple(zip(pins, ranks, flags))


def compress(ranks):
    index = {x: i for i, x in enumerate(sorted(set(ranks)))}
    return tuple(index[x] for x in ranks)


@cache
def compatible(left, right):
    """Bucket all joint orders by their two restrictions, keeping multiplicity."""
    orders = defaultdict(list)
    for z in weak_orders(left + right):
        u, v = compress(z[:left]), compress(z[left:])
        negative = (len(set(z)) + len(set(u)) + len(set(v))) % 2
        orders[u, v].append((z, negative))
    return orders


def merged(s, t):
    u = tuple(r for _, r, _ in s)
    v = tuple(r for _, r, _ in t)
    for z, negative in compatible(len(s), len(t))[u, v]:
        # The first and second halves are separate palettes until coalescing.
        yield coalesce((p, r, flag) for (p, _, flag), r in zip(s + t, z)), negative


def connect(view, i, j):
    a, b = (i, 1), (j, 0)
    tokens = {p: (r, h) for p, r, h in view}
    if a not in tokens or b not in tokens or tokens[a][0] < tokens[b][0]:
        return view, 0
    if tokens[a][0] == tokens[b][0] and tokens[a][1] and tokens[b][1]:
        return tuple((p, r, h and p not in (a, b)) for p, r, h in view), 1
    return None


def fork_terms(lines, left, right, n, stats):
    for s, xs in left.items():
        targets = [(ys, list(merged(s, t))) for t, ys in right.items()]
        for i, x in enumerate(xs):
            for ys, orders in targets:
                for j, y in enumerate(ys[:n+1-i]):
                    for view, negative in orders:
                        lines[view, i+j].extend((x[negative], y[0]))
                        stats["fork products"] += 1
                        stats["negative fork products"] += negative
    # A joint order fixes both restricted orders. Every flag assignment and
    # degree pair with i+j <= n must then yield exactly one product.
    pins = len(next(iter(left))) + len(next(iter(right)))
    expected = len(weak_orders(pins)) * 2**pins * ((n+1)*(n+2)//2)
    assert sum(map(len, lines.values())) == 2 * expected


def cells():
    # Consecutive pairs of names. The six-pin fork alone emits millions of pairs.
    return array("I")


class Compiler:
    def __init__(self, n, k, stats):
        self.n = n
        self.palette = range(k)
        self.stats = stats
        self.plan = []
        self.tables = []

    def batch(self, colors, lines):
        degrees = range(self.n + 1)
        rows = {s: [None] * len(degrees) for s in views(colors)}
        pins = 2 * len(set(colors.values()))
        assert len(rows) == len(weak_orders(pins)) * 2**pins
        for s in reversed(rows):
            for j in reversed(degrees):
                newest = len(self.plan) + 1
                line = lines.pop((s, j), ())
                self.plan.append(array("I", (newest - x for x in line)))
                self.plan.append((newest + 1, 0))  # (-1) times the preceding cell
                rows[s][j] = newest + 1, newest + 2
                self.stats["empty sums"] += not line
        assert not lines
        return rows

    def emit(self, term, later):
        op, *args = term
        colors, edges, _ = evaluate(term, self.palette, True)
        active = tuple(sorted((x, y) for x, y in edges if not later(colors[x], colors[y])))
        lines = defaultdict(cells)
        if op == "empty":
            lines[(), 0].extend((1, 1))
        elif op == "leaf":
            _, label = args
            s = tuple(((label, d), 0, True) for d in (0, 1))
            lines[s, 0].extend((0, 1))
        elif op == "fork":
            left = self.emit(args[0], later)
            right = self.emit(args[1], later)
            fork_terms(lines, left, right, self.n, self.stats)
        else:
            i, j, child = args
            if op == "paint":
                def new(c):
                    return j if c == i else c

                child_rows = self.emit(child, lambda a, b: later(new(a), new(b)))
            else:
                assert op == "link"
                child_rows = self.emit(child, lambda a, b: (a, b) == (i, j) or later(a, b))
                self.stats["shadowed links"] += later(i, j)
            for s, names in child_rows.items():
                if op == "paint":
                    target = coalesce(((new(k), d), r, h) for (k, d), r, h in s), 0
                else:
                    target = (s, 0) if later(i, j) else connect(s, i, j)
                if target is None:
                    continue
                view, extra = target
                for degree, pair in enumerate(names[:self.n+1-extra]):
                    lines[view, degree+extra].extend((pair[extra], 1))
                    self.stats["tie products"] += extra
        rows = self.batch(colors, lines)
        self.tables.append((rows, tuple(sorted(colors.items())), active))
        self.stats[op] += 1
        return rows


def run(program, root, expected):
    n, plan, stats = program.n, program.plan, program.stats
    mask = (1 << (2*n+1)) - 1
    integers, words = [-1, 1], [mask, 1]

    def line(offsets):
        total = word = 0
        nonzero = False
        assert len(offsets) % 2 == 0
        it = iter(offsets)
        for a, b in zip(it, it):
            x, y = -1-a, -1-b
            term = integers[x] * integers[y]
            nonzero |= term != 0
            total += term
            word = (word + words[x] * words[y]) & mask
        assert word == total & mask
        stats["cancellations"] += nonzero and total == 0
        return total, word

    for offsets in plan:
        total, word = line(offsets)
        integers.append(total)
        words.append(word)
    for rows, colors, active in program.tables:
        literal = reference(colors, active).copy()
        for view, names in rows.items():
            for j, (a, b) in enumerate(names):
                value = literal.pop((view, j), 0)
                assert (integers[a], integers[b]) == (value, -value)
                assert (words[a], words[b]) == (value & mask, -value & mask)
                stats["signed pairs"] += 1
        assert not literal
    tags = [(len(plan) + 1 - pair[0], j)
            for names in root.values() for j, pair in enumerate(names)]
    # Also run the digit-by-digit adder and multiplier on the smallest plans.
    if n <= 2:
        bit_plan = Plan(2*n+1)
        for offsets in plan:
            it = iter(offsets)
            bit_plan.push(zip(it, it))
        assert bit_plan.ints == integers
        assert list(map(decode_word, bit_plan.words)) == words
        stats["bitwise lines"] += len(plan)
        for j in range(n+1):
            assert bit_plan.finish(n, [(i, d == j) for i, d in tags]) == expected[j]
            stats["bitwise bins"] += 1
    hist = Counter()
    for degree in range(n+1):
        out = cells()
        for addr, j in tags:
            if j == degree:
                out.extend((len(plan) + n % 2, addr))
        total, word = line(out)
        assert total == word == expected[degree]
        if word:
            hist[degree] = word
        stats["bins"] += 1
    assert max(n-1-max(hist), 0) == max(n-1-max(expected), 0)
    stats["lines"] += len(plan)
    stats["programs"] += 1
    return hist


def examples():
    yield "empty", 0
    yield "link", 1, 0, ("fork", ("empty", 0), ("leaf", 0, 0))
    for a, b in product((1, 2), repeat=2):
        lower = union([("leaf", i, 0) for i in range(a)])
        upper = union([("leaf", i, 1) for i in range(a, a+b)])
        both = "fork", lower, upper
        yield "paint", 1, 0, ("link", 0, 1, ("link", 0, 1, both))

    def edge(x):
        return "link", 2, 1, ("fork", ("leaf", x, 2), ("leaf", x+1, 1))

    # One shadowed edge, one fresh edge, and a paint on the path to the link.
    yield "link", 0, 1, ("fork", ("paint", 2, 0, edge(0)), ("leaf", 2, 0))
    # Both children already have positive-degree entries. Their names must differ.
    yield "fork", ("paint", 2, 1, edge(0)), ("paint", 2, 1, edge(2))


def main():
    stats = Counter()
    bipartite = {}
    for term in examples():
        colors, edges, size = evaluate(term, range(3), True)
        n = len(colors)
        assert set(colors) == set(range(n)) and set(cover_reduction(n, edges)) == edges
        program = Compiler(n, 3, stats)
        if n:
            root = program.emit(term, lambda _i, _j: False)
            assert len(program.tables) == size
        else:
            root = {(): [(1, 0)]}  # read the initial +1 without writing any cells
        hist = run(program, root, direct(n, edges))
        if term[0] == "paint":
            # The four complete bipartite orders are already in the suite.
            a = len({x for x, _ in edges})
            bipartite[a, n-a] = hist
    assert stats["lines"] == 2 * stats["signed pairs"]
    # Adding one private sink to the tail of the single edge gives K(1,2).
    # A private source at its head gives K(2,1). Each sample reuses an
    # actual compiled histogram at all three evaluation points.
    for outgoing in (False, True):
        slots = [(0, True) if outgoing else (1, False)]

        def sample(counts):
            extra, = counts
            return bipartite[1, 1+extra] if outgoing else bipartite[1+extra, 1]

        for bit in (0, 1):
            assert three_grids(sample, 2, slots, [bit]) == {bit: 1}
            stats["conditioned histograms"] += 1
    print(dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
