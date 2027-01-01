"""Replay the postorder bag output of the first accepted separator schedule.

Keep only the pending jobs and the completed bags for large examples.
On small examples also project the full numerical journal. Decode without
access to the separator choices, and compare widths with exact elimination.
"""

from collections import Counter
from functools import cache
from itertools import combinations, product
from random import Random

from jump_probe_cost_replay import probe
from jump_required_subsets_signed_replay import cover_reduction
from jump_schedule_search_replay import split
from jump_target_trace_replay import trace


def exact_width(n, graph):
    """Minimize peak degree over all choices of the next eliminated vertex."""
    @cache
    def best(adj):
        if not adj:
            return 0
        width = len(adj) - 1
        for x, row in enumerate(adj):
            degree = sum(row)
            if degree >= width:
                continue
            rest = [i for i in range(len(adj)) if i != x]
            child = tuple(tuple(i != j and (adj[i][j] or row[i] and row[j])
                                for j in rest) for i in rest)
            width = min(width, max(degree, best(child)))
        return width

    width = best(tuple(tuple((x, y) in graph for y in range(n)) for x in range(n)))
    best.cache_clear()
    return width


def record(n, graph, k):
    """Execute 3n+1 ticks, collecting just the tag and bag on a stack decrease."""
    pending = [(True, n, set(range(n)), set())]
    saved, tape = [], []
    for _ in range(3*n+1):
        if not pending:
            continue
        before = len(pending)
        visit, fuel, region, boundary = pending.pop()
        if not visit:
            saved.pop()
            saved.pop()
            saved.append(sorted(region))
        elif fuel == 0 or len(region) <= 5*k+1:
            saved.append(sorted(region))
        else:
            marks = boundary | set(sorted(region-boundary)[:4*k+1-len(boundary)])
            sep, a, b = split(graph, region, marks, k)
            bag = marks | sep
            left, right = a | sep, b | sep
            pending.extend([(False, 0, bag, set()),
                            (True, fuel-1, right, right & bag),
                            (True, fuel-1, left, left & bag)])
        if len(pending) < before:
            tape.append((visit, tuple(saved[-1])))
    assert not pending and len(saved) == 1
    return tape


def decode(tape):
    """Reading backwards encounters each right child before its left sibling."""
    stream = iter(reversed(tape))
    bags = {}

    def read(path):
        tip, bag = next(stream)
        bags[path] = bag
        if not tip:
            read(path + (True,))
            read(path + (False,))

    read(())
    assert next(stream, None) is None
    return bags


def read(tape):
    """Push leaves and combine two subtrees, rejecting underflow and leftovers."""
    stack = []
    for leaf, bag in tape:
        if leaf:
            stack.append((bag, ()))
        elif len(stack) >= 2:
            right, left = stack.pop(), stack.pop()
            stack.append((bag, (left, right)))
        else:
            return None
    return stack[0] if len(stack) == 1 else None


def write(tree):
    bag, children = tree
    for child in children:
        yield from write(child)
    yield (not children, bag)


def check_tags(stats):
    """Generate the language by tree shape, then test every bit string through length 13."""
    shapes = [{(True,)}]
    for forks in range(1, 7):
        shapes.append({left + right + (False,) for i in range(forks)
                       for left in shapes[i] for right in shapes[forks-1-i]})
    valid = set().union(*shapes)
    assert len(valid) == 197
    for n in range(14):
        for bits in product((False, True), repeat=n):
            tape = [(leaf, (i,)) for i, leaf in enumerate(bits)]
            tree = read(tape)
            assert (tree is not None) == (bits in valid)
            if tree is not None:
                assert list(write(tree)) == tape
                stats["valid tags"] += 1
            else:
                stats["rejected tags"] += 1


def inspect(n, edges, t, tape, forks):
    assert len(tape) == 2*forks+1 <= 2*n+1
    assert list(write(read(tape))) == tape
    bags = decode(tape)
    for bag in bags.values():
        assert tuple(sorted(set(bag))) == bag and len(bag) <= 5*(t+1)+1
    assert set().union(*bags.values()) == set(range(n))
    # The routed traversal gives the stronger property of coverage at a leaf.
    leaves = [bag for p, bag in bags.items() if p + (False,) not in bags]
    for x, y in edges:
        assert any(x in bag and y in bag for bag in leaves)
    for x in range(n):
        occurrences = {p for p, bag in bags.items() if x in bag}
        home = min(occurrences, key=len)
        for p in occurrences:
            assert p[:len(home)] == home
            assert all(p[:i] in occurrences for i in range(len(home), len(p)))
    return max(map(len, bags)), max(map(len, bags.values()))


def report_size(guess, width, tape):
    """Count unary leaves and pairing nodes, including both list terminators."""
    records = 1
    for tip, bag in tape:
        row = 1 + sum(v + 2 for v in bag)
        records += 1 + (1 + (int(tip) + 1) + row)
    return 1 + (guess + 1) + 1 + (width + 1) + records


def cases():
    for n in range(6):
        pairs = tuple(combinations(range(n), 2))
        for edges in sorted({cover_reduction(n, [e for e, b in zip(pairs, bits) if b])
                             for bits in product((False, True), repeat=len(pairs))}):
            yield n, edges
    # All subgraphs of the 3-by-4 biclique, just above the first split threshold.
    pairs = tuple(product(range(3), range(3, 7)))
    for bits in product((False, True), repeat=len(pairs)):
        yield 7, tuple(e for e, b in zip(pairs, bits) if b)
    rng = Random(19650)
    for n in (7, 8, 9, 10):
        for _ in range(20):
            labels = rng.sample(range(n), n)
            arcs = (e for e in combinations(labels, 2) if rng.randrange(3) == 0)
            yield n, cover_reduction(n, arcs)
    for n in (7, 9, 12, 25, 41):
        yield n, ()
        yield n, tuple((i, i+1) for i in range(n-1))
        yield n, tuple((0, i) for i in range(1, n))
    # A failure below the root and two successive rejections.
    yield 9, tuple(product(range(3), range(5, 9)))
    yield 12, tuple(product(range(6), range(6, 12)))


def main():
    stats = Counter()
    check_tags(stats)
    for n, edges in cases():
        graph = set(edges) | {(y, x) for x, y in edges}
        for t in range(n+1):
            ok, _, forks, _ = probe(n, graph, t)
            if ok:
                break
            stats["failed guesses"] += 1
            stats["failed below root"] += int(forks > 0)
        assert ok
        tape = record(n, graph, t+1)
        depth, size = inspect(n, edges, t, tape, forks)
        if n <= 12:
            w = exact_width(n, graph)
            stats["elimination checks"] += 1
        else:
            # The larger examples are edgeless graphs, paths and stars.
            w = int(bool(edges))
        measured = max(0, size-1)
        assert t <= w <= measured <= 5*(t+1)
        cost = report_size(t, measured, tape)
        assert cost <= (2*n+1)*(n*n+n+4) + 4*n + 6
        stats["max report size"] = max(stats["max report size"], cost)
        stats["size tight"] += int(cost == (2*n+1)*(n*n+n+4) + 4*n + 6)
        stats["guess below width"] += int(t < w)
        if n <= 5 or (n in (7, 9) and edges == tuple((i, i+1) for i in range(n-1))):
            events, _ = trace(n, graph, t+1, dict.fromkeys(edges, 0), Counter())
            assert tape == [(tip, bag) for tip, _, bag, _ in events]
            stats["numerical journals"] += 1
        stats["inputs"] += 1
        stats["bags"] += len(tape)
        stats["forks"] += forks
        stats["nested"] += int(depth > 1)
        stats["max depth"] = max(stats["max depth"], depth)
        stats["max size"] = max(stats["max size"], size)
        stats["max guess"] = max(stats["max guess"], t)
    assert stats["failed below root"] and stats["max guess"] >= 2
    assert stats["nested"] and stats["guess below width"] and stats["size tight"]
    print(dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
