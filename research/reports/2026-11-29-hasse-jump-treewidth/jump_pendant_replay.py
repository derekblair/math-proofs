"""Splice longer paths into named expressions at an actual link.

Exercise every possible nonempty last-link footprint on four path
edges in both readings, including a second copy of the same link.
The path and cycle controls have certified minimum palettes using an
independent search over all fork partitions. Grid sweeps are witnesses
only. Check all touched edges and all available dormant vertices.
"""

from collections import Counter
from itertools import product

from jump_assembly_replay import target
from jump_band_replay import sweep
from jump_core_grid_replay import instance
from jump_expression_search_replay import interpret, subsets
from jump_exterior_span_replay import optimum
from jump_local_supports_replay import supports
from jump_profiles_replay import rename, trim
from jump_two_replay import read


FORK = (2, 0, 0)


def join(u, v, a, b, arcs):
    assert ((u, v) in arcs) != ((v, u) in arcs)
    return (4, a, b) if (u, v) in arcs else (4, b, a)


def path(names, bits):
    return {(u, v) if bit else (v, u)
            for (u, v), bit in zip(zip(names, names[1:]), bits, strict=True)}


def arm(names, arcs, live, dead, spare, initial=None):
    """Expose the last vertex, retire all others, use only three colours."""
    assert len({live, dead, spare}) == 3
    program = [(1, live, names[0])] if initial is None else list(initial)
    for u, v in zip(names, names[1:]):
        program.extend([(1, spare, v), FORK, join(u, v, live, spare, arcs),
                        (3, live, dead), (3, spare, live)])
    return program


def highest(tape, chain):
    """Find the last relevant rectangle in postorder, including repeats."""
    stack, hits = [], {}
    for at, (op, a, b) in enumerate(tape):
        if op in (0, 1):
            stack.append({b: a} if op else {})
        elif op == 2:
            right = stack.pop()
            stack[-1].update(right)
        elif op == 3:
            stack[-1] = {x: b if c == a else c for x, c in stack[-1].items()}
        else:
            assert op == 4
            colours = stack[-1]
            touched = {i for i, (x, y) in enumerate(zip(chain, chain[1:]))
                       if {colours.get(x), colours.get(y)} == {a, b}}
            if touched:
                hits[at] = dict(colours), touched
    at = max(hits)
    colours, touched = hits[at]
    assert set(chain) <= colours.keys()
    assert len(touched) == 1 or (len(touched) == 2 and max(touched) == min(touched)+1)
    a, b = tape[at][1:]
    dormant = [z for z in chain[1:] if colours[z] not in (a, b)]
    assert chain[1] in dormant or chain[4] in dormant
    return at, colours, touched, dormant


def exercise(tape, chain, n, k, arcs, directed, lengths, stats):
    read(tape, n, k, directed, target(arcs, directed))
    at, colours, touched, dormant = highest(tape, chain)
    stats['inputs'] += 1
    stats['double hits'] += len(touched) == 2
    stats['redundant copies'] += at > 0 and tape[at-1] == tape[at]
    stats['proper contexts'] += at+1 < len(tape)
    for bits in lengths:
        extra = list(range(n, n+len(bits)))
        more = arcs | path([chain[-1]]+extra, bits)
        goal = target(more, directed)
        size = n+len(bits)
        for i, z in product(sorted(touched), dormant):
            y = chain[i+1]
            live, dead = colours[y], colours[z]
            spare = min(set(range(k))-{live, dead})
            drop = set(chain[i+1:])
            # Remove the old suffix while retaining the old instruction
            # positions. The replacement fork sits just below the link.
            kept = [(0, a, 0) if op == 1 and b in drop else (op, a, b)
                    for op, a, b in tape[:at]]
            suffix = chain[i+1:]+extra
            graft = arm(suffix[::-1], more, live, dead, spare)
            new = kept + graft + [FORK] + tape[at:]
            assert len(new) == len(tape)+5*len(suffix)-3
            read(new, size, k, directed, goal)
            # The converse direction by restriction reuses the same palette.
            read(trim(list(range(n)), new), n, k, directed, target(arcs, directed))
            # Outside the original instance each new support is empty,
            # a singleton or a suffix of the new names in path order.
            for support in supports(new):
                added = support.intersection(extra)
                assert len(support) <= 1 or not added or added == set(range(min(added), size))
                stats['supports'] += 1
            stats['extensions'] += 1
            stats['retained dormant vertex'] += z not in drop
            stats['removed dormant vertex'] += z in drop
    return tuple(sorted(touched))


def cycle():
    """Eight-cycle with vertex zero exposed, all other vertices retired."""
    arcs = {(i, (i+j) % 8) for i in range(0, 8, 2) for j in (-1, 1)}
    tape = [(1, 1, 0), (1, 2, 1), FORK, (4, 1, 2)]
    tape = arm(list(range(1, 8)), arcs, 2, 0, 3, tape)
    tape += [(4, 1, 2), (3, 2, 0)]
    return tape, arcs


def arrange(core, chain, arcs, first, pair):
    """Construct any one-edge or two-edge join footprint on the path."""
    left = arm(chain[:first+1], arcs, 1, 0, 2, core)
    if pair:
        u, v, w = chain[first:first+3]
        right = arm(chain[first+2:][::-1], arcs, 1, 0, 2)
        return left + right + [FORK, (1, 2, v), FORK, join(u, v, 1, 2, arcs)]
    u, v = chain[first:first+2]
    right = arm(chain[first+1:][::-1], arcs, 2, 0, 1)
    return left + right + [FORK, join(u, v, 1, 2, arcs)]


def exact(directed):
    """Full partition searches before and after an extension by one edge."""
    stats = Counter()
    for n in (5, 6):
        full = set(subsets(range(n)))
        for bits in product((False, True), repeat=n-1):
            graph = target(path(list(range(n)), bits), directed)
            assert optimum(n, graph, full) == 3
            stats['path minima'] += 1
    tape, arcs = cycle()
    graph = target(arcs, directed)
    assert optimum(8, graph, set(subsets(range(8)))) == 4
    assert interpret(tape, 8, 4, directed) == ((1,)+(0,)*7, graph)
    stats['cycle minima'] += 1
    return stats


def controls(directed, with_cycle):
    # An induced five-vertex path or eight-cycle proves optimality
    # before and after every extension checked in this routine.
    stats, seen = Counter(), set()
    core, edges = cycle() if with_cycle else ([(1, 1, 0)], set())
    n, k = (12, 4) if with_cycle else (5, 3)
    chain = [0]+list(range(n-4, n))
    for bits in product((False, True), repeat=4):
        arcs = edges | path(chain, bits)
        for pair in (False, True):
            for i in range(4-int(pair)):
                if pair and directed and bits[i] == bits[i+1]:
                    continue
                tape = arrange(core, chain, arcs, i, pair)
                for repeat in (False, True):
                    program = tape + tape[-1:]*repeat
                    hit = exercise(program, chain, n, k, arcs, directed,
                                   [(False,), (True,), (True, False, False, True)], stats)
                    assert hit == ((i, i+1) if pair else (i,))
                    seen.add(hit)
    assert len(seen) == 7
    assert stats['double hits'] and 2*stats['redundant copies'] == stats['inputs']
    assert stats['retained dormant vertex'] and stats['removed dormant vertex']
    return stats


def grids(directed):
    stats = Counter()
    for m in (3, 4, 6, 12):
        size = m*m
        n = size+4
        _, arcs = instance(m, 4)
        # Use the smaller palette sweep from the free tip into the grid.
        order = list(range(n-1, size-1, -1))+list(range(size))
        band, raw, _ = sweep(n, rename(arcs, [order.index(x) for x in range(n)]))
        assert band == m
        tape = [(op, a, order[b] if op == 1 else b) for op, a, b in raw]
        chain = [0]+list(range(size, n))
        exercise(tape, chain, n, band+2, arcs, directed,
                 [(True, False)*r for r in (1, m, 2*m+1)], stats)
    assert stats['proper contexts'] == stats['inputs']
    return stats


def successive(directed):
    """Undo one deletion at a time, moving the five-vertex stem each time."""
    counts = Counter()
    for first in range(4):
        for bits in product((False, True), repeat=4):
            core, edges = cycle()
            chain = [0, 8, 9, 10, 11]
            arcs = edges | path(chain, bits)
            tape = arrange(core, chain, arcs, first, False)
            initial = len(tape)
            for j in range(32):
                new = 12+j
                stem = chain[-5:]
                at, colours, hits, dormant = highest(tape, stem)
                i = min(hits)
                z = next(x for x in (stem[1], stem[4]) if x in dormant)
                live, dead = colours[stem[i+1]], colours[z]
                spare = min(set(range(4))-{live, dead})
                removed = set(stem[i+1:])
                kept = [(0, a, 0) if op == 1 and b in removed else (op, a, b)
                        for op, a, b in tape[:at]]
                chain.append(new)
                arcs.update(path(chain[-2:], [bits[j % 4] != bool(j % 3)]))
                segment = [new]+stem[:i:-1]
                graft = arm(segment, arcs, live, dead, spare)
                result = kept+graft+[FORK]+tape[at:]
                increase = len(result)-len(tape)
                assert increase == 5*len(segment)-3 <= 22
                assert len(result) <= initial+22*(j+1)
                read(result, new+1, 4, directed, target(arcs, directed))
                counts['steps'] += 1
                counts['inserted instructions'] += increase
                tape = result
            counts['runs'] += 1
    return counts


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    for d in (False, True):
        print('directed', d)
        print('full searches', dict(sorted(exact(d).items())))
        for use_cycle in (False, True):
            print('cycle core', use_cycle, dict(sorted(controls(d, use_cycle).items())))
        print('grids', dict(sorted(grids(d).items())))
        print('successive', dict(sorted(successive(d).items())))
