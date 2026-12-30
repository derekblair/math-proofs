"""Check the actual peel-prefix guide against subsets and a palette oracle.

Use the minimum sufficient allowance on the small paths so the unrestricted
power set is unavailable at the initial step. Test long paths symbolically
by their projections to avoid materializing exponentially many core sets.
"""

from collections import Counter
from itertools import permutations, product
from random import Random

from jump_assembly_replay import target
from jump_core_grid_replay import instance
from jump_core_windows_replay import ambiguity
from jump_expression_search_replay import interpret, subsets
from jump_exterior_span_replay import optimum
from jump_forest_palette_replay import peel
from jump_pendant_replay import FORK, arm, highest, join, path
from jump_profiles_replay import rename
from jump_local_supports_replay import supports
from jump_two_replay import read


def directory(n, order, b):
    result = {frozenset(), *(frozenset([i]) for i in range(n))}
    for length in range(len(order)+1):
        prefix = order[:length]
        live = tuple(x for x in range(n) if x not in prefix)
        free = set()
        for i, h in product(range(len(live)+1), repeat=2):
            win = live[i:i+h] if b >= 2**h else ()
            free.update(frozenset(live[:i]) | s for s in subsets(win))
        assert free == {s for s in subsets(live) if 2**ambiguity(live, s) <= b}
        for i in range(length+1):
            result.update(s | frozenset(prefix[:i]) for s in free)
    return result


def banks(counts):
    for n in range(8):
        full = set(subsets(range(n)))
        for xs in permutations(range(n)):
            for j in range(n+1):
                first = xs[:j]
                tails = {frozenset(first[:i]) for i in range(j+1)}
                allowed = {s for s in full if len(s) <= 1 or s.intersection(first) in tails}
                assert len(allowed) == (j+1)*2**(n-j) + max(0, j-1)
                counts['support tests'] += len(full)
                counts['listed'] += len(allowed)
                if n <= 5:
                    bank = directory(n, first, 2**(n-j))
                    assert allowed <= bank <= full
                    counts['directories'] += 1
                    counts['proper'] += len(bank) < len(full)


def small(counts):
    for n in (6, 7):
        for order in (list(range(n)), list(reversed(range(n))), list(range(0, n, 2))+list(range(1, n, 2))):
            names = order[::-1]
            # Either endpoint of a path can be the first greedy leaf.
            if names[0] > names[-1]:
                names.reverse()
            branches = frozenset(zip(names, names[1:]))
            gone = [x for x, *_ in peel(n, branches)[0]]
            assert gone[:n-5] == names[:n-5]
            free = set(subsets(range(n)))
            bank = directory(n, gone, 32)
            for bits in product((0, 1), repeat=n-1):
                arcs = path(names, bits)
                tape = arm(names, arcs, 0, 1, 2)
                assert set(supports(tape)) <= bank
                for d in (False, True):
                    graph = target(arcs, d)
                    read(tape, n, 3, d, graph)
                    counts['tapes'] += 1
                    if d or not any(bits):
                        assert optimum(n, graph, bank) == optimum(n, graph, free) == 3
                        counts['oracle pairs'] += 1
                        counts['proper oracle pairs'] += len(bank) < len(free)


def grids(counts):
    rng = Random(19688)
    for m in (3, 4, 6, 12, 18):
        for t in (0, 1, 3, 4, 5, 9, 50):
            n = m*m+t
            _, arcs = instance(m, t)
            for _ in range(4):
                order = list(range(n))
                rng.shuffle(order)
                gone, live = peel(n, rename(arcs, order))
                assert [x for x, *_ in gone] == order[:m*m-1:-1]
                assert set(live) == set(order[:m*m])
                prefix = [x for x, *_ in gone[:max(0, t-4)]]
                assert n-len(prefix) == m*m+min(t, 4)
                for j in range(t+1):
                    suffix = set(order[m*m+j:])
                    assert suffix.intersection(prefix) == set(prefix[:t-j])
                    counts['projections'] += 1
                counts['grid orders'] += 1


def many(counts):
    """Shorten and restore arms at a common centre in every possible order."""
    rng = Random(88196)
    for degree in (2, 3, 4):
        for _ in range(6):
            lengths = [rng.randrange(5, 12) for _ in range(degree)]
            n = sum(lengths)+1
            names = list(range(n))
            rng.shuffle(names)
            centre = names.pop()
            rays = [[centre]+[names.pop() for _ in range(size)] for size in lengths]
            arcs = set().union(*(path(r, rng.choices([True, False], k=len(r)-1)) for r in rays))
            # The induced initial arm gives the matching three-colour lower bound.
            core = [(1, 1, centre)]
            for r in rays:
                core += arm(r[4:0:-1], arcs, 2, 0, 1)
                core += [FORK, join(centre, r[1], 1, 2, arcs), (3, 2, 0)]
            for d, order in product((False, True), permutations(rays)):
                tape = core
                active = {centre}.union(*(set(r[:5]) for r in rays))
                graph = target(arcs, d)
                for r in order:
                    shades, edges = interpret(tape, n, 3, d)
                    assert active == {i for i, c in enumerate(shades) if c >= 0}
                    assert edges == {(x, y) for x, y in graph if {x, y} <= active}
                    at, colours, hit, dormant = highest(tape, r[:5])
                    i = min(hit)
                    z = next(v for v in (r[1], r[4]) if v in dormant)
                    live, dead = colours[r[i+1]], colours[z]
                    spare, = {0, 1, 2}-{live, dead}
                    drop = set(r[i+1:5])
                    kept = [(0, a, 0) if op == 1 and b in drop else (op, a, b)
                            for op, a, b in tape[:at]]
                    tape = kept+arm(r[:i:-1], arcs, live, dead, spare)+[FORK]+tape[at:]
                    active.update(r[5:])
                    for support in supports(tape):
                        added = support.intersection(r[5:])
                        assert len(support) <= 1 or added == set(r[len(r)-len(added):])
                        counts['supports'] += 1
                    counts['steps'] += 1
                read(tape, n, 3, d, graph)
                counts['recoveries'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for test in (banks, small, grids, many):
        stats = Counter()
        test(stats)
        print(test.__name__, dict(sorted(stats.items())))
