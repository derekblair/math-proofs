"""Undo depth and sibling cuts on arbitrary oriented pendant trees.

Work directly on named postorder tapes. Check both directions by an
independent interpreter. Small controls also use unrestricted partition
search. Large instances exercise reconstruction, not exact search.
"""

from collections import Counter, defaultdict
from itertools import product
from random import Random

from jump_assembly_replay import target
from jump_band_replay import sweep
from jump_core_grid_replay import instance
from jump_expression_search_replay import clean, interpret, subsets
from jump_exterior_span_replay import optimum
from jump_forest_palette_replay import peel
from jump_pendant_replay import FORK, arrange, cycle, join, path


def verify(tape, live, k, arcs, directed):
    assert clean(tape)
    colours, edges = interpret(tape, max(live)+1, k, directed)
    assert {x for x, a in enumerate(colours) if a >= 0} == live
    assert edges == target({(u, v) for u, v in arcs if u in live and v in live}, directed)


def erase(tape, drop):
    return [(0, a, 0) if op == 1 and b in drop else (op, a, b)
            for op, a, b in tape]


def forest(parent, live):
    children = defaultdict(list)
    for y, x in parent.items():
        if y in live:
            assert x in live
            children[x].append(y)
    return children


def below(x, children):
    return {x}.union(*(below(y, children) for y in children[x]))


def rooted(x, children, arcs, live, dead, spare):
    """Only x finishes live. Alternate the two nonretired colours."""
    assert len({live, dead, spare}) == 3
    term = [(1, live, x)]
    for y in children[x]:
        term.extend(rooted(y, children, arcs, spare, dead, live))
        term.extend([FORK, join(x, y, live, spare, arcs), (3, spare, dead)])
    return term


def last(tape, pairs):
    """Find the highest rectangle hitting a watched edge, even redundantly."""
    stack, hit = [], None
    for pos, (op, a, b) in enumerate(tape):
        if op in (0, 1):
            stack.append({b: a} if op else {})
        elif op == 2:
            rhs = stack.pop()
            stack[-1].update(rhs)
        elif op == 3:
            stack[-1] = {x: b if c == a else c for x, c in stack[-1].items()}
        else:
            assert op == 4
            colours = stack[-1]
            matches = [(x, y) for x, y in pairs if {colours.get(x), colours.get(y)} == {a, b}]
            if matches:
                hit = pos, dict(colours), matches
    assert hit is not None
    return hit


def tip(tape, chain, children, arcs, counts):
    spine = list(zip(chain, chain[1:]))
    pos, colours, hits = last(tape, spine)
    assert len(chain) == 5 and set(chain) <= colours.keys()
    # A later link can involve a side child. In that case the two
    # participating colours are unique and vacant after restriction.
    incident = [(x, y) for x in chain[1:] for y in children[x]]
    top, c, contacts = last(tape, spine + incident)
    if top == pos:
        x, y = hits[0]
        a, spare = colours[y], colours[x]
        b = next(colours[z] for z in (chain[1], chain[4]) if colours[z] not in (a, spare))
        drop = below(y, children)
        graft = rooted(y, children, arcs, a, b, spare) + [FORK]
        kept = erase(tape, drop)
        counts['spine'] += 1
        return kept[:pos] + graft + kept[pos:]

    w, t = contacts[0]
    assert w in chain[1:] and t not in chain
    assert all(x == w for x, _ in contacts)
    live, a = c[w], c[t]
    b = next(c[z] for z in chain[1:] if z != w)
    assert len({live, a, b}) == 3
    drop = below(w, children) - {w}
    assert {z for z in c if z not in drop and c[z] in (live, a)} == {w}
    kept = erase(tape, drop)
    graft = []
    for y in children[w]:
        graft.extend(rooted(y, children, arcs, a, b, live))
        graft.extend([FORK, join(w, y, live, a, arcs), (3, a, b)])
    counts['side'] += 1
    counts['side position '+str(chain.index(w))] += 1
    return kept[:top] + graft + kept[top+1:]


def siblings(tape, w, pair, child, roots, children, arcs, counts):
    """Replace the two roots and one private child by a whole forest."""
    pos, c, hits = last(tape, [(w, x) for x in pair])
    y = hits[0][1]
    assert set(pair) <= c.keys()
    if len(hits) == 1:
        z, = set(pair) - {y}
        counts['single'] += 1
    else:
        y = pair[1]   # pair[0] is the parent of the private child
        z = child
        assert z in c
        counts['double'] += 1
    assert (y, z) not in arcs and (z, y) not in arcs
    a, b, spare = c[y], c[z], c[w]
    assert len({a, b, spare}) == 3
    drop = set(pair) | {child}
    assert {u for u in c if u not in drop and c[u] == spare} == {w}
    counts['shared live'] += any(c[u] == a for u in c.keys() - drop)
    counts['shared retired'] += any(c[u] == b for u in c.keys() - drop)
    counts['private child added later'] += child not in c
    kept = erase(tape, drop)
    graft = []
    for x in roots:
        graft.extend(rooted(x, children, arcs, a, b, spare))
        graft.append(FORK)
    return kept[:pos] + graft + kept[pos:]


def twins(tape, x, extra):
    at, = [i for i, (op, _, v) in enumerate(tape) if op == 1 and v == x]
    a = tape[at][1]
    graft = []
    for y in sorted(extra):
        graft.extend([(1, a, y), FORK])
    return tape[:at+1] + graft + tape[at+1:]


def shrink(parent, core, arcs, directed):
    """First trim tips, then examine same-direction groups from the top."""
    live = set(core) | parent.keys()
    changes = []
    depth = dict.fromkeys(core, 0)
    for v in reversed(parent):
        depth[v] = depth[parent[v]] + 1
    for v in parent:
        if depth[v] > 4:
            chain = []
            w = v
            for _ in range(5):
                w = parent[w]
                chain.append(w)
            changes.append(('tip', {v}, chain[::-1]))
            live.remove(v)
    for w in sorted(live, key=depth.get):
        if w not in live:
            continue
        children = forest(parent, live)
        groups = defaultdict(list)
        for y in children[w]:
            groups[directed and (w, y) in arcs].append(y)
        for roots in groups.values():
            if len(roots) < 2:
                continue
            first = next((y for y in roots if children[y]), None)
            if first is None:
                drop = set(roots[1:])
                changes.append(('twins', drop, roots[0]))
            else:
                pair = [first, next(y for y in roots if y != first)]
                child = children[first][0]
                drop = set().union(*(below(y, children) for y in roots)) - set(pair) - {child}
                if drop:
                    changes.append(('siblings', drop, (w, pair, child, roots)))
            live -= drop
    assert len(live) <= (31 if directed else 6)*len(core)
    return live, changes


def compose(core_tape, k, core, arcs, parent, directed, counts):
    live, changes = shrink(parent, core, arcs, directed)
    children = forest(parent, live)
    # Here colour zero is never linked in the core tape. This supplies
    # examples; the reconstruction itself has no such restriction.
    tape = []
    for op, a, x in core_tape:
        if op == 1:
            spare = next(i for i in range(k) if i not in (0, a))
            tape.extend(rooted(x, children, arcs, a, 0, spare))
        else:
            assert op != 4 or (a != 0 and x != 0)
            tape.append((op, a, x))
    verify(tape, live, k, arcs, directed)
    counts['kernels'] += 1
    counts['discarded vertices'] += len(parent)+len(core)-len(live)
    for kind, extra, data in reversed(changes):
        old = live.copy()
        live.update(extra)
        previous = len(tape)
        children = forest(parent, live)
        if kind == 'tip':
            tape = tip(tape, data, children, arcs, counts)
        elif kind == 'siblings':
            tape = siblings(tape, *data, children, arcs, counts)
        else:
            assert kind == 'twins'
            tape = twins(tape, data, extra)
            counts['twins'] += 1
        assert len(tape) <= previous+4*len(live)
        verify(tape, live, k, arcs, directed)
        verify(erase(tape, extra), old, k, arcs, directed)
        counts['restorations'] += 1
    assert live == set(core) | parent.keys()


def spines(directed):
    counts = Counter()
    chain = list(range(5))
    for bits in product((False, True), repeat=4):
        arcs = path(chain, bits)
        parent = {v: v-1 for v in chain[1:]}
        for j, side, new in product(range(1, 5), (False, True), (False, True)):
            # Root the temporary expression at an arbitrary internal
            # vertex so a final repeated link goes off the spine there.
            outward = {i: i+1 if i < j else i-1 for i in chain if i != j}
            tree = forest(outward, set(chain))
            tape = rooted(j, tree, arcs, 1, 0, 2)
            more = arcs | path([j, 5], [side]) | path([4, 6], [new])
            contact = join(j, 5, 1, 2, more)
            tape += [(1, 2, 5), FORK, contact, contact]
            children = forest(parent | {5: j, 6: 4}, set(range(7)))
            verify(tape, set(range(6)), 3, more, directed)
            result = tip(tape, chain, children, more, counts)
            verify(result, set(range(7)), 3, more, directed)
            verify(erase(result, {6}), set(range(6)), 3, more, directed)
        # Keep side branches at every internal position. Every one-
        # and two-edge footprint allowed by the orientation is used.
        for double in (False, True):
            for j in range(4-int(double)):
                if double and directed and bits[j] == bits[j+1]:
                    continue
                raw = arrange([(1, 1, 0)], chain, arcs, j, double)
                extra = {i+4: i for i in chain[1:]}
                more = arcs | {(x, y) for y, x in extra.items()} | {(9, 4)}
                branches = forest(extra, set(range(9)))
                tape = []
                for op, a, x in raw:
                    if op == 1:
                        tape.extend(rooted(x, branches, more, a, 3, (a+1) % 3))
                    else:
                        tape.append((op, a, x))
                tape.append(tape[-1])
                children = forest(parent | extra | {9: 4}, set(range(10)))
                verify(tape, set(range(9)), 4, more, directed)
                result = tip(tape, chain, children, more, counts)
                verify(result, set(range(10)), 4, more, directed)
                verify(erase(result, {9}), set(range(9)), 4, more, directed)
    assert counts['spine'] and all(counts['side position '+str(j)] for j in range(1, 5))
    return counts


def fans(directed):
    counts = Counter()
    # 0 attaches two roots 1 and 2, with private child 3 of 1.
    # Vertex 4 stays in the context and can share a linked colour.
    for u, v, h, extra in product((False, True), repeat=4):
        if directed and (u != v or u != extra):
            continue
        arcs = (path([0, 1, 3], [u, h]) | path([0, 2], [v]) |
                path([0, 4], [u]) | path([0, 5], [extra]) |
                {(6, 3), (2, 7), (8, 2), (9, 5), (9, 10)})
        children = forest({1: 0, 2: 0, 3: 1, 5: 0, 6: 3, 7: 2, 8: 2,
                           9: 5, 10: 9}, set(range(11)))
        for both, late, order in product((False, True), repeat=3):
            if both and (late or order):
                continue
            labels = {0: 1, 1: 2, 2: 2 if both else 3}
            first, last_root = (1, 2) if order else (2, 1)
            alias = 2 if both else 3
            tape = [(1, 1, 0)]
            root = [(1, 2, 1)]
            link = join(1, 3, 2, 0, arcs)
            if not late:
                root += [(1, 0, 3), FORK, link]
            tape += root + [FORK, (1, labels[2], 2), FORK, (1, alias, 4), FORK]
            if not both:
                tape.append(join(0, first, 1, labels[first], arcs))
            end = join(0, last_root, 1, labels[last_root], arcs)
            tape += [end, end]
            if late:
                tape += [(1, 0, 3), FORK, link, link]
            verify(tape, set(range(5)), 4, arcs, directed)
            result = siblings(tape, 0, [1, 2], 3, [1, 2, 5], children, arcs, counts)
            verify(result, set(range(11)), 4, arcs, directed)
            verify(erase(result, set(range(5, 11))), set(range(5)), 4, arcs, directed)
    assert all(counts[key] for key in ('single', 'double', 'shared live',
                                       'shared retired', 'private child added later'))
    return counts


def mixtures(directed):
    counts = Counter()
    rng = Random(89196)
    for m in (0, 3, 4, 6):
        if m == 0:
            raw, edges = cycle()
            c, k = 8, 4
        else:
            _, edges = instance(m, 0)
            c = m*m
            band, raw, _ = sweep(c, edges)
            k = band+2
        for trial in range(8):
            arcs = set(edges)
            for v in range(c, c+32+trial):
                if v < c+8:
                    w = v-1 if v > c else 0
                elif v < c+15:
                    w = 0
                elif v < c+20:
                    w = 1
                else:
                    w = rng.randrange(v)
                arcs.add((w, v) if rng.randrange(2) else (v, w))
            removed, core = peel(c+32+trial, arcs)
            assert core == list(range(c))
            parent = {y: x for y, x, _ in removed}
            compose(raw, k, core, arcs, parent, directed, counts)
            if m == 0:
                counts['cycle kernels'] += 1
    assert all(counts[key] for key in ('spine', 'single', 'twins'))
    return counts


def exact(directed):
    counts = Counter()
    # Independent minima before and after two kinds of one-vertex edits.
    for stem in ([0, 1, 2, 3, 4], [2, 0, 1, 3]):
        for bits in product((False, True), repeat=len(stem)-1):
            arcs = path(stem, bits)
            if len(stem) == 4 and directed and bits[0] == bits[1]:
                continue
            for x in [4] if len(stem) == 5 else [0, 1, 2, 3]:
                for bit in (False, True):
                    if directed and len(stem) == 4 and x == 0 and bit != bits[1]:
                        continue
                    n = len(stem)
                    larger = arcs | path([x, n], [bit])
                    for size, edges in ((n, arcs), (n+1, larger)):
                        guide = set(subsets(range(size)))
                        assert optimum(size, target(edges, directed), guide) == 3
                    counts['matched minima'] += 1
    raw, arcs = cycle()
    verify(raw, set(range(8)), 4, arcs, directed)
    assert optimum(8, target(arcs, directed), set(subsets(range(8)))) == 4
    counts['cycle minimum'] += 1
    return counts


def sizes(directed):
    # Saturate the retained size recurrence. The central vertex stands
    # for a single attachment site, with its other neighbours omitted.
    parent, arcs = {}, set()

    def add(w, forward):
        v = 1+len(parent)
        parent[v] = w
        arcs.add((w, v) if forward else (v, w))
        return v

    def grow(w, height):
        for forward in ((False, True) if directed else (False,)):
            x = add(w, forward)
            if height == 2:
                add(w, forward)
                add(x, forward)
            elif height > 2:
                grow(x, height-1)

    grow(0, 4)
    live, changes = shrink(dict(reversed(parent.items())), [0], arcs, directed)
    assert not changes and len(live) == (31 if directed else 6)
    return {'retained per site': len(live)}


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    for mode in (False, True):
        print('directed', mode)
        for run in (spines, fans, mixtures, exact, sizes):
            print(run.__name__, dict(sorted(run(mode).items())))
