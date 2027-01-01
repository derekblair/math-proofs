"""Check local three-colour trials, residual masks, restored tapes and guard.

Use inverse construction on actual colours to obtain shortest tapes.
Check the interval trials independently by closing exterior rows. Tied
witnesses can differ from those of the ordered numerical table.
"""

from collections import Counter
from functools import cache
from itertools import permutations, product

from jump_assembly_replay import groups, least, target
from jump_band_replay import layered, sweep
from jump_expression_search_replay import interpret, predecessors, subsets
from jump_exterior_search_replay import rows, search, signature
from jump_exterior_span_replay import intervals, optimum
from jump_forest_palette_replay import rebuild
from jump_probe_discovery_replay import discover
from jump_probe_table_replay import graph as adjacency
from jump_profiles_replay import covers, inflate, orders, quotient, rename
from jump_two_replay import allowed, assemble, induced, read


def supports(tape):
    stack = []
    for op, _, j in tape:
        if op in (0, 1):
            stack.append(frozenset([j]) if op else frozenset())
        if op == 2:
            stack.append(stack.pop() | stack.pop())
        yield stack[-1]
    assert len(stack) == 1


def trial(n, d, graph, guide):
    ids = {s: rows(n, s, graph) for s in guide}

    @cache
    def solve(c, future):
        s = frozenset(x for x in range(n) if c[x] >= 0)
        if s not in guide or signature(3, ids[s], c) is None:
            return None
        if any((c[x], c[y]) in future and (x, y) not in graph for x in s for y in s):
            return None
        if len(s) == 1:
            x, = s
            return ((1, c[x], x),)
        best = None
        for children, op in predecessors(c, future, s, graph, 3, d):
            # A full-class rename can be done by permuting the child colours.
            if op[0] == 3 and len(set(children[0][0])) == len(set(c)):
                continue
            if op[0] == 4 and any(a not in c for a in op[1:]):
                continue
            tape = ()
            for child, required in children:
                edges = frozenset((i, j) for i, j in required if i in child and j in child)
                part = solve(child, edges)
                if not part:
                    break
                tape += part
            else:
                tape += (op,)
                if best is None or len(tape) < len(best):
                    best = tape
        return best

    candidates = (solve(c, frozenset()) for c in product(range(3), repeat=n)
                  if tuple(dict.fromkeys(c)) == tuple(range(len(set(c)))))
    result = min(filter(None, candidates), key=len, default=None)
    solve.cache_clear()
    length, _ = search(n, 3, d, graph, guide, Counter())
    assert length == (len(result) if result else None)
    if result:
        assert set(supports(result)) <= guide
        read(result, n, 3, d, graph)
    return result


@cache
def local(n, order, d):
    labels, roots, edges, reduced = quotient(n, order, Counter())
    r = len(roots)
    graph = target(edges, d)
    if allowed(n, r, 4, 0):
        blocks = [(g, quotient(len(g), induced(g, order), Counter())) for g in groups(n, edges)]
        k, tape = assemble(blocks, d)
        return 'small', k, tape, 0
    band, raw, _ = sweep(r, reduced)
    if band <= 1:
        return 'band', band+2, inflate(labels, raw), 0
    forest = rebuild(r, reduced, Counter())
    if forest is not None:
        return 'forest', 3, inflate(labels, forest), 0
    natural = intervals(range(n))
    tape = trial(n, d, graph, natural)
    assert (tape is not None) == (optimum(n, graph, natural) == 3)
    if tape:
        return 'interval', 3, tape, 0
    masks = set(subsets(range(r)))
    assert len(masks) == 2**r
    k, raw = least(r, d, target(reduced, d))
    assert k == optimum(r, target(reduced, d), masks) >= 3
    assert set(supports(raw)) <= masks
    tape = inflate(labels, raw)
    assert len(tape) == len(raw) + 2*(n-r)
    return 'quotient', k, tape, r


def guard(n, residual, upper, degree):
    reserve = (n+1)**degree
    remaining = reserve
    for _ in range(max(0, residual-upper**2)):
        remaining //= 2
    passed = remaining >= 1
    assert passed == (2**residual <= 2**(upper**2)*reserve)
    return passed


def check(n, order, stats):
    edges = covers(n, order)
    parts = groups(n, edges)
    stats['orders'] += 1
    results = []
    for d in (False, True):
        branches, tape, k, residual = set(), [], 1, 0
        lengths, previous = [], []
        for i, names in enumerate(parts):
            assert not names or i == max(names)
            m = len(names)
            branch, j, raw, r = local(m, induced(names, order), d)
            read(raw, m, j, d, target(induced(names, edges), d))
            if names:
                branches.add(branch)
                stats[branch] += 1
            else:
                assert branch == 'small' and j == 1 and r == 0
                stats['absent indices'] += 1
            if r:
                stats['expanded quotients'] += m > r
            lengths.append(len(list(subsets(range(r)))))
            assert lengths[-1] == 2**r
            profiles = r
            if branch == 'interval':
                profiles = len(quotient(m, induced(names, order), Counter())[1])
            previous.append((j+1)**profiles)
            assert lengths[-1] <= previous[-1]
            moved = [(op, a, names[b] if op == 1 else b) for op, a, b in raw]
            c, g = interpret(moved, n, j, d)
            assert [x for x in range(n) if c[x] >= 0] == names
            assert g == rename(target(induced(names, edges), d), names)
            tape.extend(moved)
            k, residual = max(k, j), max(residual, r)
        assert len(lengths) == n
        assert 2**residual <= sum(lengths)+1
        assert 2**residual <= max(previous, default=0)+1
        assert sum(lengths) <= n * 2**residual
        stats['binary rows'] += sum(lengths)
        stats['saturated rows'] += sum(previous)
        tape.append((0, 0, 0))
        tape.extend([(2, 0, 0)]*n)
        graph = target(edges, d)
        read(tape, n, k, d, graph)
        if n <= 6:
            assert k == optimum(n, graph, set(subsets(range(n))))
            stats['whole minima'] += 1
        assert guard(n, residual, k, 0)
        stats['readings'] += 1
        results.append((k, residual, branches))
    return results


def controls(stats):
    cycle = frozenset({(0, 1), (1, 2), (0, 2), (3, 2), (3, 4), (0, 4)})
    shuffled = rename(cycle, (0, 1, 3, 4, 2))
    names = [0, 1, 2, 3, 4, 4]
    copied = frozenset((i, j) for i, j in product(range(6), repeat=2)
                       if (names[i], names[j]) in shuffled)
    assert check(5, cycle, stats) == [(3, 0, {'interval'})]*2
    assert check(5, shuffled, stats) == [(3, 5, {'quotient'})]*2
    assert check(6, copied, stats) == [(3, 5, {'quotient'})]*2
    # Interleave the vertex names, retaining the local numbering within each part.
    parts = [cycle, copied, layered(range(5)), layered([0, 2, 3, 4, 1]), {(0, 1)}]
    mixed = frozenset((5*x+i, 5*y+i) for i, rel in enumerate(parts) for x, y in rel)
    assert check(27, mixed, stats) == [(3, 5, {'interval', 'quotient', 'small',
                                              'band', 'forest'})]*2
    stats['interleaved readings'] += 2


def repair_five():
    """Reproduce all losses of the previous combined guide and read a repair.

    Only a connected order with five different profiles can miss the
    four-profile cutoff on five names. In that case the second guide
    uses the natural order. A combined miss cannot pass the natural
    three-colour trial. This leaves the forest and quotient branches.
    """
    stats = Counter()
    n = 5
    full = set(subsets(range(n)))
    natural = intervals(range(n))
    for order in {rename(r, p) for r in orders(n) for p in permutations(range(n))}:
        stats['orders'] += 1
        labels, roots, arcs, reduced = quotient(n, order, Counter())
        if len(roots) != n or groups(n, arcs)[-1] != list(range(n)):
            continue
        assert labels == tuple(range(n)) and reduced == arcs
        first, _ = discover(tuple(adjacency(n, arcs)))
        band, raw, _ = sweep(n, reduced)
        second = [x for op, _, x in raw if op == 1]
        assert second == list(range(n))
        guide = intervals(first) | intervals(second)
        for d in (False, True):
            stats['readings'] += 1
            graph = target(arcs, d)
            upper = optimum(n, graph, guide)
            exact = optimum(n, graph, full)
            assert exact <= upper
            if upper == exact:
                continue
            assert upper == exact + 1 and exact >= 3 and band > 1
            assert optimum(n, graph, natural) >= upper
            tape = rebuild(n, arcs, Counter())
            if tape is not None:
                residual, k = 0, 3
                stats['forest'] += 1
            else:
                residual = n
                k, tape = least(n, d, graph)
                stats['quotient'] += 1
            assert k == exact and guard(n, residual, upper, 0)
            read(tape, n, k, d, graph)
            stats['directed' if d else 'undirected'] += 1
    assert stats['orders'] == 4231 and stats['readings'] == 3840
    assert stats['directed'] == 622 and stats['undirected'] == 164
    assert stats['forest'] == 448 and stats['quotient'] == 338
    return stats


def tails():
    """Real guard transitions, using palette certificates on the larger orders.

    Removing the tail from a guided tape intersects every support with
    the initial five names. These intersections are again intervals.
    Compute the two lower bounds only on those five vertices and check
    upper tapes on the whole order. No exhaustive search or shortest
    witness claim on sixteen or more profiles is needed.
    """
    cycle = frozenset({(0, 1), (1, 3), (0, 2), (4, 2), (4, 3)})
    for d in (False, True):
        g = target(cycle, d)
        assert optimum(5, g, intervals(range(5))) == 4
        assert optimum(5, g, set(subsets(range(5)))) == 3
    # Both prefixes retire the first four names into colour zero and
    # leave vertex four alone in colour one.
    four = [(1, 0, 0), (1, 1, 1), (2, 0, 0), (4, 0, 1),
            (1, 2, 2), (2, 0, 0), (4, 0, 2), (1, 3, 3), (2, 0, 0),
            (4, 1, 3), (3, 1, 0), (3, 3, 2), (1, 1, 4), (2, 0, 0),
            (4, 1, 2), (3, 2, 0)]
    three = [(1, 2, 0), (1, 1, 2), (2, 0, 0), (4, 2, 1),
             (1, 0, 1), (1, 1, 3), (2, 0, 0), (4, 0, 1), (2, 0, 0),
             (4, 2, 0), (3, 2, 0), (1, 2, 4), (2, 0, 0), (4, 2, 1),
             (3, 1, 0), (3, 2, 1)]
    for n, e, passed in ((16, 0, True), (17, 0, False), (20, 1, True), (21, 1, False)):
        edges = cycle | {(i, i+1) for i in range(4, n-1)}
        order = edges | {(0, 3)} | {(i, j) for i in range(4, n) for j in range(i+2, n)}
        labels, roots, whole, reduced = quotient(n, order, Counter())
        assert whole == reduced == edges and len(roots) == n
        assert groups(n, edges)[-1] == list(range(n))
        assert not allowed(n, n, 4, 0) and rebuild(n, edges, Counter()) is None
        first, _ = discover(tuple(adjacency(n, edges)))
        band, sweep_tape, _ = sweep(n, reduced)
        second = [v for op, _, v in inflate(labels, sweep_tape) if op == 1]
        assert band > 1 and first == second == list(range(n))
        guide = intervals(first) | intervals(second)
        assert {s & frozenset(range(5)) for s in guide} == intervals(range(5))
        tail = []
        for x in range(5, n):
            tail.extend([(1, 2, x), (2, 0, 0), (4, 1, 2), (3, 1, 0), (3, 2, 1)])
        assert set(supports(four+tail)) <= guide
        assert not set(supports(three+tail)) <= guide
        for d in (False, True):
            read(four+tail, n, 4, d, target(edges, d))
            read(three+tail, n, 3, d, target(edges, d))
        assert guard(n, n, 4, e) == passed
        print('pentagon with tail, both readings', n, 'degree', e,
              'exact palette 3' if passed else 'fallback palette 4')


def boundaries():
    tests = Counter()
    for n in (0, 1, 5, 10, 15, 16, 31, 63, 127, 128):
        for s in range(n+1):
            for upper in range(1, min(n+1, 8)+1):
                for e in range(4):
                    accepted = guard(n, s, upper, e)
                    tests['accept' if accepted else 'fallback'] += 1
                    if s > upper**2 and 2**(s-upper**2) == (n+1)**e:
                        assert accepted and not guard(n, s+1, upper, e)
                        tests['positive equality'] += 1
    assert guard(10, 9, 3, 0) and not guard(10, 10, 3, 0)
    assert guard(10, 10, 3, 1) and guard(10, 10, 4, 0)
    assert all(tests[k] for k in ('accept', 'fallback', 'positive equality'))
    for n in range(65):
        for s in range(n+1):
            for k in range(3, 8):
                for upper in range(k+1, 10):
                    for e in range(3):
                        if 2**max(0, s-(k+1)**2) <= (n+1)**e:
                            assert guard(n, s, upper, e)
                            tests['strict gap'] += 1
                        if s <= 16 or (s <= 20 and e == 1):
                            assert guard(n, s, upper, e)
    return tests


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    counts = Counter()
    for n in range(5):
        for rel in {rename(r, p) for r in orders(n) for p in permutations(range(n))}:
            check(n, rel, counts)
    assert counts['orders'] == 243 and counts['whole minima'] == 486
    print('all labelled through four', dict(sorted(counts.items())))
    extra = Counter()
    controls(extra)
    print('controls', dict(sorted(extra.items())))
    print('five-name repairs', dict(sorted(repair_five().items())))
    tails()
    print('guard arithmetic', dict(sorted(boundaries().items())))
