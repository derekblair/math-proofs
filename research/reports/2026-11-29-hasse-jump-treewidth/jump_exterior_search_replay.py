"""Shortest tapes with a prescribed list of admissible supports.

Use exterior rows in place of partial colourings. Compare every key on
small powersets with closure on concrete coloured graphs. For restricted
support lists, compare the final length with an independent inverse
search which keeps the old partial colouring and the full future.
"""

from collections import Counter, deque
from functools import cache
from itertools import permutations, product

from jump_assembly_replay import target
from jump_cut_palette_replay import trees
from jump_expression_search_replay import concrete, interpret, predecessors, subsets
from jump_profiles_replay import covers, orders, shortest


def rows(n, s, graph):
    """Number last occurrences from one. Zero means a colour is absent."""
    outside = sorted(set(range(n)) - s)
    row = {x: tuple(((x, z) in graph, (z, x) in graph) for z in outside)
           for x in sorted(s)}
    last = {r: x for x, r in row.items()}
    ids = {r: i for i, r in enumerate(sorted(last, key=last.get), 1)}
    return {x: ids[r] for x, r in row.items()}


def signature(k, ids, c):
    result = [0]*k
    for x, r in ids.items():
        if result[c[x]] not in (0, r):
            return None
        result[c[x]] = r
    return tuple(result)


def futures(k, s, graph, c, edges):
    """A missing edge forces its bit. A non-edge forbids its bit."""
    required, allowed = 0, (1 << (k*k))-1
    for x, y in product(s, repeat=2):
        bit = 1 << (k*c[x]+c[y])
        if (x, y) not in graph:
            if (x, y) in edges:
                return
            allowed &= ~bit
        elif (x, y) not in edges:
            required |= bit
    if required & ~allowed:
        return
    free = allowed ^ required
    mask = free
    while True:
        yield mask | required
        if not mask:
            break
        mask = (mask-1) & free


def search(n, k, directed, graph, guide, stats):
    """Close each support under unary steps after all its proper splits.

    Ties can use any witness. A retained tape can serve many futures.
    Ignore duplicate tapes, empty forks and paints with no effect.
    """
    full = frozenset(range(n))
    cap = n*n+3*n+1
    bank, tapes = {}, {}
    for s in sorted(set(guide), key=lambda a: (len(a), sorted(a))):
        assert s <= full
        ids = rows(n, s, graph)
        if len(set(ids.values())) > k:
            stats['overloaded supports'] += 1
            continue
        queue = deque()
        if not s and k:
            queue.append(((0, 0, 0),))
        if len(s) == 1:
            queue.extend(((1, i, min(s)),) for i in range(k))
        for left in tapes:
            if left and left < s and min(s) in left and s-left in tapes:
                queue.extend(a+b+((2, 0, 0),)
                             for a in tapes[left] for b in tapes[s-left])
        seen, colours, local = set(), {}, {}
        while queue:
            tape = queue.popleft()
            if tape in seen or len(tape) > cap:
                continue
            seen.add(tape)
            c, edges = interpret(tape, n, k, directed)
            assert {x for x, i in enumerate(c) if i >= 0} == s
            code = signature(k, ids, c)
            if code is None:
                continue
            retained = False
            for f in futures(k, s, graph, c, edges):
                key = code, f
                old = local.get(key)
                if old is not None:
                    if colours[old] != c:
                        stats['colour collisions'] += 1
                        if s != full and len(set(ids.values())) > 1:
                            stats['mixed exterior collisions'] += 1
                        if s != full and any((c[x] == c[y]) !=
                                             (colours[old][x] == colours[old][y])
                                             for x, y in product(s, repeat=2)):
                            stats['different partitions below root'] += 1
                    if len(tape) >= len(old):
                        continue
                    stats['shorter replacements'] += 1
                local[key] = tape
                retained = True
            if retained:
                colours[tape] = c
                for i, j in permutations(range(k), 2):
                    if i in c:
                        queue.append(tape+((3, i, j),))
                        if j in c:
                            queue.append(tape+((4, i, j),))
        assert len(local) <= (k+1)**k * 2**(k*k)
        tapes[s] = tuple(dict.fromkeys(local.values()))
        bank.update({(s, code, f): t for (code, f), t in local.items()})
    assert len(bank) <= len(guide)*(k+1)**k * 2**(k*k)
    best = min((t for (s, _, f), t in bank.items() if s == full and f == 0),
               key=len, default=None)
    if best:
        c, got = interpret(best, n, k, directed)
        assert -1 not in c and got == graph
    stats['trials'] += 1
    stats['retained keys'] += len(bank)
    return len(best) if best else None, {key: len(t) for key, t in bank.items()}


def project(n, k, graph, oracle):
    """Independently enumerate every future and test the completed graph."""
    expected = {}
    for c, costs in oracle.items():
        s = frozenset(x for x in range(n) if c[x] >= 0)
        ext = {x: (frozenset(y for i, y in graph if i == x and y not in s),
                   frozenset(y for y, j in graph if j == x and y not in s))
               for x in sorted(s)}
        types = list(dict.fromkeys(reversed(ext.values())))[::-1]
        by_colour = [{types.index(ext[x])+1 for x in s if c[x] == i} for i in range(k)]
        if any(len(t) > 1 for t in by_colour):
            continue
        code = tuple(max(t, default=0) for t in by_colour)
        goal = {(x, y) for x, y in graph if x in s and y in s}
        for f in range(1 << (k*k)):
            extra = {(x, y) for x in s for y in s if f >> (k*c[x]+c[y]) & 1}
            for edges, length in costs.items():
                if edges | extra == goal:
                    key = s, code, f
                    expected[key] = min(expected.get(key, length), length)
    return expected


def restricted(n, k, directed, graph, guide):
    """Old inverse rules on actual partial colourings, with a support guard."""
    if not k:
        return None

    @cache
    def solve(c, f):
        s = frozenset(x for x in range(n) if c[x] >= 0)
        if s not in guide or any((x, y) not in graph and (c[x], c[y]) in f
                                 for x in s for y in s):
            return None
        if len(s) <= 1:
            return 1
        best = None
        for children, op in predecessors(c, f, s, graph, k, directed):
            # Moving a whole class to a fresh name is a free permutation.
            if op[0] == 3 and len(set(children[0][0])) == len(set(c)):
                continue
            if op[0] == 4 and any(i not in c for i in op[1:]):
                continue
            costs = [solve(*child) for child in children]
            if None not in costs:
                total = sum(costs)+1
                best = total if best is None else min(best, total)
        return best

    # Colour permutations preserve every support restriction.
    lengths = (solve(c, frozenset()) for c in product(range(k), repeat=n)
               if tuple(dict.fromkeys(c)) == tuple(range(len(set(c)))))
    result = min(filter(None, lengths), default=None)
    solve.cache_clear()
    return result


def powersets(stats):
    for n in range(5):
        guide = list(subsets(range(n)))
        for rel in orders(n):
            for directed in (False, True):
                graph = target(covers(n, rel), directed)
                for k in range(4):
                    length, bank = search(n, k, directed, graph, guide, stats)
                    old = shortest(n, k, directed, graph)
                    assert length == (len(old) if old else None)
                    if k <= 2 or n <= 2:
                        oracle = concrete(n, k, directed, allowed=graph)
                        assert bank == project(n, k, graph, oracle)
                        stats['complete comparisons'] += 1
                        stats['compared keys'] += len(bank)
                    if length:
                        stats['minimum palettes'] += 1
                        break
                else:
                    raise AssertionError('Expected a palette through three')
    assert stats['colour collisions'] and stats['shorter replacements']
    assert stats['different partitions below root']


def guides(stats):
    n = 4
    for directed in (False, True):
        for edges in ([(0, 1), (2, 3)], [(0, 1), (1, 2), (2, 3)]):
            graph = target(frozenset(edges), directed)
            for k in (2, 3):
                old = shortest(n, k, directed, graph)
                guides = list(trees(n))
                guides += [guides[0][:-1], (), guides[1]+guides[2]+guides[1]]
                for guide in guides:
                    length, _ = search(n, k, directed, graph, guide, stats)
                    assert length == restricted(n, k, directed, graph, guide)
                    if length:
                        assert old and length >= len(old)
                        stats['longer tapes' if length > len(old) else 'optimal tapes'] += 1
                    elif old and len(guide) == 2*n-1:
                        stats['tree failures despite unrestricted success'] += 1
    assert stats['tree failures despite unrestricted success']
    assert stats['optimal tapes'] and stats['longer tapes']
    assert stats['mixed exterior collisions']


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    for check in (powersets, guides):
        counts = Counter()
        check(counts)
        print(check.__name__, dict(sorted(counts.items())))
