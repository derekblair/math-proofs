"""Replay the one-way exterior test and stable choice on numerical tapes.

Compare the entire ordered table each round with a sparse implementation
that expands wildcards only on unused colours. A second search, with
exact occupied colours, checks lengths on the canonical supports.
"""

from collections import Counter
from functools import cache
from itertools import product

from jump_assembly_replay import target
from jump_expression_search_replay import assignments, clean, interpret, literal_pool, pick
from jump_exterior_search_replay import futures, rows, search, signature
from jump_profiles_replay import rename, shortest


def numerical(n, k, directed, graph, guide, stats):
    """All slots in order, including malformed supports and duplicates."""
    shades = assignments(range(k), range(k+1))
    bits = assignments(tuple(product(range(k), repeat=2)), (False, True))
    slots = [(s, dict(a), dict(f)) for s, a, f in product(guide, shades, bits)]
    assert len(slots) == len(guide)*(k+1)**k * 2**(k*k)
    cap = n*n+3*n+1

    @cache
    def passing(tape):
        if len(tape) > cap or not clean(tape):
            return ()
        # Read directed instructions before symmetrising in the pair test.
        c, arcs = interpret(tape, n, k, True)
        s = tuple(x for x in range(n) if c[x] >= 0)
        ps = [(tuple(z for z in range(n) if z not in s and (x, z) in graph),
               tuple(z for z in range(n) if z not in s and (z, x) in graph)) for x in s]
        distinct = [p for i, p in enumerate(ps) if p not in ps[i+1:]]
        addresses = [distinct.index(p)+1 for p in ps]
        hits = []
        for i, (mask, shade, later) in enumerate(slots):
            if mask != s or any(shade[c[x]] != r for x, r in zip(s, addresses)):
                continue
            if all(((x, y) in graph) == ((x, y) in arcs or
                   (not directed and (y, x) in arcs) or later[c[x], c[y]])
                   for x in s for y in s):
                hits.append(i)
        return tuple(hits)

    def advance(bank):
        choices = [[] for _ in slots]
        total = 0
        for tape in literal_pool(n, k, bank):
            total += 1
            stats['over cap'] += len(tape) > cap
            for i in passing(tape):
                choices[i].append(tape)
        assert total == k*(n+1) + 2*k*k*len(bank) + len(bank)**2
        winners = {}
        for i, candidates in enumerate(choices):
            if candidates:
                t = pick(candidates)
                winners[i] = t
                if any(len(u) == len(t) and u != t for u in candidates):
                    stats['distinct ties'] += 1
                used = set(interpret(t, n, k, directed)[0]) - {-1}
                allowed = {x for x, digit in slots[i][1].items() if digit}
                assert used <= allowed
                if used < allowed:
                    stats['unused permissions'] += 1
                    if any(used < set(interpret(u, n, k, directed)[0]) - {-1}
                           for u in set(candidates)):
                        stats['dropped colours'] += 1
        stats['pool entries'] += total
        stats['slots'] += len(slots)
        stats['rounds'] += 1
        return winners

    return advance


def sparse(n, k, directed, graph, guide):
    """Preserve first ties by skipping only repetitions of identical tapes."""
    count = 1 << (k*k)
    width = (k+1)**k * count
    offsets = {}
    for i, s in enumerate(guide):
        offsets.setdefault(s, []).append(i*width)

    @cache
    def places(tape):
        if len(tape) > n*n+3*n+1:
            return ()
        got = interpret(tape, n, k, directed)
        if got is None:
            return ()
        c, arcs = got
        s = tuple(x for x in range(n) if c[x] != -1)
        if s not in offsets:
            return ()
        code = signature(k, rows(n, set(s), graph), c)
        if code is None or max(code, default=0) > k:
            return ()
        # Unlike the occupied-colour table, every zero in code is free.
        free = [(x,) if x else range(k+1) for x in code]
        numbers = [sum(x*(k+1)**i for i, x in enumerate(a)) for a in product(*free)]
        fs = tuple(futures(k, s, graph, c, arcs))
        return tuple(b+z*count+f for b, z, f in product(offsets[s], numbers, fs))

    def advance(bank):
        winners = {}
        for tape in literal_pool(n, k, tuple(dict.fromkeys(bank))):
            for i in places(tape):
                if i not in winners or len(tape) < len(winners[i]):
                    winners[i] = tape
        return dict(sorted(winners.items()))

    return advance


def trial(n, k, directed, graph, guide, stats, dense):
    advance = sparse(n, k, directed, graph, guide)
    if dense:
        literal = numerical(n, k, directed, graph, guide, stats)
    bank = []
    for _ in range(n*n+3*n+1):
        result = advance(bank)
        new = list(result.values())
        if dense:
            expected = literal(bank)
            assert result == expected and new == list(expected.values())
        elif new == bank:
            break
        bank = new
    good = []
    for t in dict.fromkeys(bank):
        c, edges = interpret(t, n, k, directed)
        if -1 not in c and edges == graph:
            good.append(t)
    tape = pick(good)
    valid = [frozenset(s) for s in guide if tuple(x for x in range(n) if x in s) == s]
    length, _ = search(n, k, directed, graph, valid, Counter())
    assert length == (len(tape) if tape else None)
    stats['trials'] += 1
    stats['dense trials'] += dense
    return tape


def solve(n, directed, graph, guide, stats, dense=False):
    for k in range(n+2):
        tape = trial(n, k, directed, graph, guide, stats, dense)
        if tape or k == n+1:
            return k, n, tape or ()


def small(stats):
    assert solve(0, True, frozenset(), [()], stats, True) == (1, 0, ((0, 0, 0),))
    assert solve(0, False, frozenset(), [], stats, True) == (1, 0, ())
    assert solve(1, True, frozenset(), [(1,), (0, 0)], stats, True) == (2, 1, ())
    assert solve(1, True, frozenset(), [(0,), (0,), ()], stats, True)[0] == 1
    # An empty graph permits either colour and both colour classes.
    # A slot authorising both can keep the first monochromatic tape.
    guide = [(0,), (1,), (0, 1)]
    for masks, x in [(guide, 0), (guide[::-1], 1)]:
        t = trial(2, 2, False, frozenset(), masks, stats, True)
        assert t == ((1, 0, x), (1, 0, 1-x), (2, 0, 0))
    for d in (False, True):
        g = target(frozenset({(0, 1)}), d)
        noisy = [(1, 0), (0, 1, 2), (1,), (1,)] + guide
        k, _, tape = solve(2, d, g, noisy, stats, True)
        assert (k, len(tape)) == (2, 4)
        # Reordered or duplicated members of a mask do not give a set code.
        for bad in ([(0,), (0, 1)], [(1,), (0,), (1, 0), (0, 1, 1)]):
            assert solve(2, d, g, bad, stats) == (3, 2, ())
        # The two endpoints of this chain have different exterior rows
        # only when the directions of the contacts are distinguished.
        chain = target(frozenset({(0, 2), (2, 1)}), d)
        guide = [(0,), (1,), (2,), (0, 1), (0, 1, 2)]
        t = trial(3, 2, d, chain, guide, stats, True)
        assert (t is None) if d else len(t) == 6
    assert stats['dropped colours'] and stats['distinct ties']


def boundary(stats):
    # One extra step from a synthetic bank. The only way to finish is
    # a link, which brings the tape to exactly H = 11 or one step over.
    g = frozenset({(0, 1)})
    guide = [(0, 1)]
    literal = numerical(2, 2, True, g, guide, stats)
    advance = sparse(2, 2, True, g, guide)
    for padding in (7, 8):
        t = ((1, 0, 0), (1, 1, 1), (2, 0, 0)) + ((3, 0, 0),)*padding
        result = literal([t])
        assert result == advance([t])
        good = [u for u in result.values() if interpret(u, 2, 2, True)[1] == g]
        if padding == 7:
            assert pick(good) == t+((4, 0, 1),)
        else:
            assert not good
    assert stats['over cap']
    # Rows A,B,A give numbers 2,1,2 when retaining last occurrences.
    g = frozenset({(1, 3)})
    guide = [(0, 1, 2)]
    t = ((1, 0, 0), (1, 1, 1), (2, 0, 0), (1, 0, 2), (2, 0, 0))
    result = numerical(4, 2, True, g, guide, stats)([t])
    assert result == sparse(4, 2, True, g, guide)([t])
    assert result == {(2+3*1)*16: t+((3, 0, 0),)}


def intervals(stats):
    n = 4
    matching = frozenset({(0, 2), (1, 3)})
    for d in (False, True):
        g = target(matching, d)
        assert not shortest(n, 1, d, g) and len(shortest(n, 2, d, g)) == 9
        for order, expected in [((0, 1, 2, 3), (3, 10)), ((0, 2, 1, 3), (2, 9))]:
            guide = [tuple(sorted(order[i:j])) for i in range(n) for j in range(i+1, n+1)]
            k, _, tape = solve(n, d, g, guide, stats)
            assert (k, len(tape)) == expected
            # Renumber the graph instead of moving the supports.
            if order != tuple(range(n)):
                moved = rename(g, tuple(order.index(x) for x in range(n)))
                natural = [tuple(range(i, j)) for i in range(n) for j in range(i+1, n+1)]
                assert solve(n, d, moved, natural, stats) == (
                    k, n, tuple((op, i, order.index(j) if op == 1 else j) for op, i, j in tape))
            stats['interval comparisons'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    for check in (small, boundary, intervals):
        counts = Counter()
        check(counts)
        print(check.__name__, dict(sorted(counts.items())))
