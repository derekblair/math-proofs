"""Compare pending-pair search with closure on concrete coloured graphs.

A key records a partial colouring (-1 outside the support) and the label
pairs still to be joined. The oracle computes minimum node counts on
actual edge sets independently of pending pairs. Check all keys and
interpret every retained tape in the named postorder syntax. Through
two vertices compare the ordered banks, including tied shortest tapes.
"""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product


def subsets(xs):
    xs = tuple(xs)
    for size in range(len(xs)+1):
        yield from map(frozenset, combinations(xs, size))


def partitions(s):
    # Swapping children preserves both colours and the induced graph.
    for left in subsets(s):
        if left and left != s and min(s) in left:
            yield left, s-left


def concrete(n, k, directed, allowed=None):
    """Build all possible coloured graphs and minimize their node counts."""
    out = defaultdict(dict)
    done = {}
    for support in subsets(range(n)):
        costs = {}
        if len(support) <= 1:
            for i in range(k):
                c = tuple(i if x in support else -1 for x in range(n))
                costs[c, frozenset()] = 1
        # Any fork with an empty child can be replaced by its other child.
        for left, right in partitions(support):
            for (a, g), ca in done[left].items():
                for (b, h), cb in done[right].items():
                    pair = tuple(map(max, a, b)), g | h
                    value = ca + cb + 1
                    costs[pair] = min(costs.get(pair, value), value)
        todo = list(costs)
        while todo:
            c, edges = todo.pop()
            value = costs[c, edges]+1
            for i, j in permutations(range(k), 2):
                paint = tuple(j if t == i else t for t in c)
                arcs = {(x, y) for x in support for y in support
                        if c[x] == i and c[y] == j}
                if not directed:
                    arcs |= {(y, x) for x, y in arcs}
                for pair in ((paint, edges), (c, edges | arcs)):
                    # Edges never disappear. For a single target we can
                    # skip all graphs that already have a forbidden edge.
                    if allowed is not None and not pair[1] <= allowed:
                        continue
                    if pair not in costs or value < costs[pair]:
                        costs[pair] = value
                        todo.append(pair)
        done[support] = costs
        for (c, edges), value in costs.items():
            out[c][edges] = value
    return out


def interpret(tape, n, k, directed):
    stack = []
    for op, i, j in tape:
        if op == 2:
            b, h = stack.pop()
            a, g = stack.pop()
            if not a.keys().isdisjoint(b):
                return None
            stack.append((a | b, g | h))
            continue
        assert 0 <= i < k
        if op == 0:
            stack.append(({}, set()))
        elif op == 1:
            assert 0 <= j < n
            stack.append(({j: i}, set()))
        else:
            assert 0 <= j < k
            colours, edges = stack[-1]
            if op == 3:
                for x in colours:
                    if colours[x] == i:
                        colours[x] = j
            else:
                assert op == 4
                if i == j:
                    return None
                for x, y in product(colours, repeat=2):
                    if (colours[x], colours[y]) == (i, j):
                        edges.add((x, y))
                        if not directed:
                            edges.add((y, x))
    (colours, edges), = stack
    return tuple(colours.get(x, -1) for x in range(n)), edges


def literal_pool(n, k, bank):
    """All constructors in the Lean pool, including both orders of forks."""
    for i in range(k):
        yield ((0, i, 0),)
    for x, i in product(range(n), range(k)):
        yield ((1, i, x),)
    for op in (3, 4):
        for i, j, t in product(range(k), range(k), bank):
            yield t + ((op, i, j),)
    for a, b in product(bank, repeat=2):
        yield a + b + ((2, 0, 0),)


def assignments(xs, ys):
    """Enumerate numerical association lists, extending the tail first."""
    rows = [()]
    for x in reversed(xs):
        rows = [((x, y),) + r for r in rows for y in ys]
    return rows


def ordered_rows(n, k, pairs):
    # Direct mixed-radix order. The first argument varies fastest.
    futures = sorted(pairs, key=lambda f: sum(1 << (i*k+j) for i, j in f))
    keys = [(c[::-1], f) for c in product(range(-1, k), repeat=n) for f in futures]
    colours = assignments(range(n), range(k+1))
    joins = assignments(tuple(product(range(k), repeat=2)), (False, True))
    rows = [(dict(c), dict(f)) for c, f in product(colours, joins)]
    assert [(tuple(c[x]-1 for x in range(n)), frozenset(p for p in f if f[p]))
            for c, f in rows] == keys
    return keys, rows


def clean(tape):
    names = [x for op, _, x in tape if op == 1]
    return len(set(names)) == len(names) and all(
        op != 4 or i != j for op, i, j in tape)


def matches(tape, n, k, directed, graph, pairs, cap, keys, rows):
    """Cross-check the support and future test with a numerical row scan."""
    result = interpret(tape, n, k, directed)
    assert clean(tape) == (result is not None)
    if result is None or len(tape) > cap:
        return [], []
    c, edges = result
    s = [x for x in range(n) if c[x] >= 0]
    target = {(x, y) for x in s for y in s if (x, y) in graph}
    semantic = [(c, f) for f in pairs if edges | {
        (x, y) for x in s for y in s if (c[x], c[y]) in f} == target]

    # Read directed arcs, then include the reverse on undirected queries.
    raw, arcs = interpret(tape, n, k, True)
    digits = [i+1 for i in raw]
    hits = []
    for index, (shade, later) in enumerate(rows):
        if any(shade[x] != digits[x] for x in range(n)):
            continue
        if all(((x, y) in graph) == ((x, y) in arcs or
               (not directed and (y, x) in arcs) or later[i-1, j-1])
               for x, i in enumerate(digits) if i
               for y, j in enumerate(digits) if j):
            hits.append(index)
    assert {keys[i] for i in hits} == set(semantic)
    return semantic, hits


def pick(tapes):
    best = None
    for tape in reversed(tapes):
        if best is None or len(tape) <= len(best):
            best = tape
    return best


def literal(n, k, directed, graph, pairs, cap, stats):
    """Compare first-minimum choices and full ordered banks at every round."""
    keys, rows = ordered_rows(n, k, pairs)
    cache, bank = {}, []
    for _ in range(cap):
        best, total = {}, 0
        passing = [[] for _ in rows]
        for tape in literal_pool(n, k, bank):
            total += 1
            if tape not in cache:
                cache[tape] = matches(tape, n, k, directed, graph, pairs, cap, keys, rows)
            semantic, hits = cache[tape]
            for key in semantic:
                if key not in best or len(tape) < len(best[key]):
                    best[key] = tape
            for index in hits:
                passing[index].append(tape)
        m = len(bank)
        assert total == k + n*k + 2*k*k*m + m*m
        stats["literal rounds"] += 1
        stats["pool entries"] += total
        winners = [pick(ts) for ts in passing]
        assert winners == [best.get(key) for key in keys]
        stats["rows checked"] += len(winners)
        stats["ties with distinct minima"] += sum(
            any(len(t) == len(w) and t != w for t in ts)
            for ts, w in zip(passing, winners) if w is not None)
        bank = [w for w in winners if w is not None]
    final = [t for t in bank if interpret(t, n, k, directed)[1] == graph
             and sum(op == 1 for op, _, _ in t) == n]
    answer = pick(final)
    assert answer == min(final, key=len, default=None)
    assert (len(answer) if answer is not None else None) == min(
        (len(t) for (c, f), t in best.items() if -1 not in c and not f), default=None)
    return {key: len(tape) for key, tape in best.items()}


def paints(c, k):
    """All nontrivial inverse paints, including partial splits of one class."""
    for i in set(range(k))-set(c):
        for j in set(c)-{-1}:
            for part in subsets(x for x in range(len(c)) if c[x] == j):
                if part:
                    yield i, j, tuple(i if x in part else a for x, a in enumerate(c))


def predecessors(c, f, support, target, k, directed):
    """Each alternative gives child keys and the instruction after them."""
    for left, right in partitions(support):
        if all(((x, y) in target) == ((c[x], c[y]) in f)
               for x in support for y in support if (x in left) != (y in left)):
            children = tuple((tuple(a if x in part else -1 for x, a in enumerate(c)), f)
                             for part in (left, right))
            yield children, (2, 0, 0)
    for i, j, child in paints(c, k):
        m = [j if a == i else a for a in range(k)]
        pull = frozenset((a, b) for a, b in product(range(k), repeat=2)
                         if (m[a], m[b]) in f)
        yield ((child, pull),), (3, i, j)
    for i, j in permutations(range(k), 2):
        child = f | ({(i, j)} if directed else {(i, j), (j, i)})
        if child != f:
            yield ((c, child),), (4, i, j)


def saturate(live, rules, cap):
    """Synchronous rounds, stopping only at a fixed point or the node cap."""
    rounds = int(bool(live))
    improvements = Counter()
    while rounds < cap:
        new = dict(live)
        for key, choices in rules.items():
            limit = len(live[key]) if key in live else cap+1
            for children, op in choices:
                if all(child in live for child in children):
                    tape = sum((live[child] for child in children), ()) + (op,)
                    if len(tape) < limit:
                        new[key] = tape
                        limit = len(tape)
        if new == live:
            break
        improvements.update((len(t), len(new[key])) for key, t in live.items()
                            if t != new[key])
        rounds += 1
        live = new
    return live, rounds, improvements


def compare(n, k, directed, graph, oracle, stats):
    live, rules, expected = {}, {}, {}
    pairs = tuple(subsets(product(range(k), repeat=2)))
    cap = n*n + 3*n + 1
    for c in product(range(-1, k), repeat=n):
        s = frozenset(x for x in range(n) if c[x] >= 0)
        target = {(x, y) for x, y in graph if x in s and y in s}
        for f in pairs:
            key = c, f
            future = {(x, y) for x in s for y in s if (c[x], c[y]) in f}
            value = min((v for g, v in oracle.get(c, {}).items()
                         if g | future == target), default=None)
            if value is not None:
                expected[key] = value
            if not k or not future <= target:
                continue
            if len(s) <= 1:
                if future == target:
                    live[key] = ((1, c[min(s)], min(s)),) if s else ((0, 0, 0),)
            else:
                rules[key] = list(predecessors(c, f, s, target, k, directed))
    live, rounds, improvements = saturate(live, rules, cap)
    assert {q: len(t) for q, t in live.items()} == expected
    if n <= 2:
        assert literal(n, k, directed, graph, pairs, cap, stats) == expected
    for (c, f), tape in live.items():
        actual, edges = interpret(tape, n, k, directed)
        assert actual == c
        s = {x for x in range(n) if c[x] >= 0}
        future = {(x, y) for x in s for y in s if (c[x], c[y]) in f}
        assert edges | future == {(x, y) for x, y in graph if x in s and y in s}
        assert len(tape) <= len(s)**2 + 3*len(s) + 1 <= cap
    length = min((len(t) for (c, f), t in live.items() if -1 not in c and not f),
                 default=None)
    assert length == min((gs[graph] for c, gs in oracle.items()
                          if -1 not in c and graph in gs), default=None)
    stats["inputs"] += 1
    stats["keys"] += (k+1)**n * 2**(k*k)
    stats["witnesses"] += len(live)
    stats["accepted"] += length is not None
    for (old, new), count in improvements.items():
        stats[f"improved {old} to {new}"] += count
    stats["max rounds"] = max(stats["max rounds"], rounds)
    stats["max nodes"] = max(stats["max nodes"], max(expected.values(), default=0))
    return length


def graphs(n, directed):
    if n <= 2:
        # Include loops and asymmetric targets in the undirected mode.
        yield from subsets(product(range(n), repeat=2))
    elif directed:
        yield from subsets(permutations(range(n), 2))
    else:
        for edges in subsets(combinations(range(n), 2)):
            yield edges | frozenset((y, x) for x, y in edges)


if __name__ == "__main__":
    # Illegal operations below a legal root never reach later banks.
    for tape in [((0, 0, 0), (4, 0, 0), (3, 0, 0)),
                 ((1, 0, 0), (1, 1, 0), (2, 0, 0), (4, 0, 1))]:
        assert not clean(tape) and interpret(tape, 1, 2, True) is None
    stats = Counter()
    for directed in (False, True):
        for n in range(4 if directed else 5):
            for k in range(3):
                oracle = concrete(n, k, directed)
                for graph in graphs(n, directed):
                    compare(n, k, directed, graph, oracle, stats)
    assert stats["ties with distinct minima"] > 0
    print("exhaustive", dict(sorted(stats.items())))
    controls = Counter()
    cycle = frozenset({(0, 1), (1, 2), (2, 0)})
    for k in (2, 3):
        length = compare(3, k, True, cycle, concrete(3, k, True), controls)
        assert length == (8 if k == 3 else None)
    print("directed triangle", dict(sorted(controls.items())))
    # A first witness can have fewer levels but more nodes than a later one.
    graph = frozenset({(2, 3), (3, 2), (1, 3), (2, 0)})
    replacement = Counter()
    oracle = concrete(4, 3, True, allowed=graph)
    best = compare(4, 3, True, graph, oracle, replacement)
    assert best == 10 and replacement["improved 13 to 12"] > 0
    print("replacement", dict(sorted(replacement.items())))
    # Both orientations come from the same strict order. The comparison
    # uses only its covers, never the transitive edge from 0 to 2.
    chain = frozenset({(0, 1), (1, 2)})
    for directed in (False, True):
        graph = chain if directed else chain | {(1, 0), (2, 1)}
        sample = Counter()
        lengths = [compare(3, k, directed, graph,
                           concrete(3, k, directed, allowed=graph), sample)
                   for k in range(4)]
        assert lengths == ([None, None, None, 7] if directed
                           else [None, None, 6, 6])
        print("three-chain", directed, lengths, dict(sorted(sample.items())))
