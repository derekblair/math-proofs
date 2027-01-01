"""Check splitting at a clique plus d names with d+1 full components.

Compare every minimum-exception first choice with elimination. Separately
recover nonhosted cuts by a multiway vertex-deletion table on a guide.
Graph vertices are one-bit integers and vertex sets are masks.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product

from jump_leaf_adhesion_replay import graph, induced
from jump_leaf_almost_replay import apices, exact
from jump_leaf_guide_replay import check, pairs
from jump_leaf_mixed_replay import bag_list, edges_of, names
from jump_width_holes_replay import components, neighbourhood
from jump_width_profiles_replay import bits, subsets


def cross(a, b):
    return frozenset(x | y for x in bits(a) for y in bits(b))


def full(adj, cut):
    return [p for p in components(adj, sum(adj) ^ cut) if neighbourhood(adj, p) == cut]


def exceptions(cut, edges):
    q = max((q for q in subsets(cut, 0) if pairs(q) <= edges), key=int.bit_count)
    return cut ^ q


def candidates(adj, edges):
    """Independent literal search, including the empty separator."""
    result = {}
    for cut in subsets(sum(adj), 0):
        count = len(full(adj, cut))
        if count >= 2:
            z = exceptions(cut, edges)
            if count > z.bit_count():
                result[cut] = z
    return result


def multiway(tree, edges, remove, reps, budget):
    """Return a minimum deletion separating fixed representatives, if cheap.

    A row records the colours on the parent intersection. Colour zero
    means deleted. Each deletion is charged only at the highest bag.
    """
    fixed = {v: i for i, v in enumerate(bits(reps), 1)}
    colours = range(len(fixed)+1)

    def visit(t, parent):
        b = t[0] & ~remove
        children = [visit(c, b) for c in t[1:]]
        overlap = tuple(bits(parent & b))
        local = [tuple(bits(e)) for e in induced(b, edges)]
        table = {}
        for row in product(*[(fixed[x],) if x in fixed else colours for x in bits(b)]):
            label = dict(zip(bits(b), row))
            if any(label[x] and label[y] and label[x] != label[y] for x, y in local):
                continue
            deleted = sum(x for x in bits(b & ~parent) if not label[x])
            for shared, child in children:
                key = tuple(label[x] for x in shared)
                if key not in child:
                    break
                assert not deleted & child[key]
                deleted |= child[key]
            else:
                key = tuple(label[x] for x in overlap)
                if deleted.bit_count() <= budget and (
                        key not in table or deleted.bit_count() < table[key].bit_count()):
                    table[key] = deleted
        return overlap, table

    return visit(tree, 0)[1].get(())


def recover(tree, edges, stats):
    """Recover all eligible cuts without listing subsets of the full graph."""
    vertices = names(tree)
    adj = graph(vertices, edges)
    check(tree, vertices, edges, vertices.bit_count())
    hosted = {s for b in bag_list(tree) for s in subsets(b, 0)}
    cliques = [s for s in hosted if pairs(s) <= edges]
    found = set(hosted)
    for q in cliques:
        found.update(q | x for x in bits(vertices ^ q))
    for reps in hosted:
        d = reps.bit_count()-1
        if d < 2 or pairs(reps) & edges:
            continue
        for q in cliques:
            if q & reps or not q or (vertices & ~(q | reps)).bit_count() < d:
                continue
            for z in bits(vertices & ~(q | reps)):
                remove = q | z
                chosen = multiway(tree, edges, remove, reps, d-1)
                # Independent comparison on small cases, including failures.
                legal = [s for s in subsets(vertices & ~(remove | reps), 0)
                         if s.bit_count() < d and all((p & reps).bit_count() <= 1
                         for p in components(adj, vertices & ~(remove | s)))]
                stats['multiway queries'] += 1
                if chosen is None:
                    assert not legal
                    stats['rejections'] += 1
                    continue
                assert chosen in legal and chosen.bit_count() == min(map(int.bit_count, legal))
                cut = remove | chosen
                if len(full(adj, cut)) >= d+1:
                    found.add(cut)
                    if cut not in hosted and exceptions(cut, edges).bit_count() == d:
                        # An actual transversal gives a unique deletion.
                        if sum(bool(p & reps) for p in full(adj, cut)) == d+1:
                            assert legal == [chosen]
                            stats['unique recoveries'] += 1
    found = {s for s in found if len(full(adj, s)) >= max(2, exceptions(s, edges).bit_count()+1)}
    assert found == candidates(adj, edges).keys()
    stats['nonhosted'] += sum(s not in hosted and not apices(s, edges) for s in found)


def children(adj, edges, cut, z):
    """One minor per component. Verify the image of the entire edge set."""
    pieces = list(components(adj, sum(adj) ^ cut))
    donors = full(adj, cut)
    assert pairs(cut ^ z) <= edges and len(donors) >= max(2, z.bit_count()+1)
    for c in pieces:
        keep = cut | c
        fibres = tuple(zip(bits(z), (p for p in donors if p != c)))
        assert len(fibres) == z.bit_count()

        def image(mask, keep=keep, fibres=fibres):
            return (mask & keep) | sum(x for x, p in fibres if mask & p)

        child = induced(keep, edges) | pairs(cut)
        assert {f for e in edges if (f := image(e)).bit_count() == 2} == child
        yield keep, child, image


def pair_cut(adj, edges, s, x, y):
    return any(apices(t, edges) and all(not (p & x and p & y)
               for p in components(adj, sum(adj) ^ t)) for t in subsets(s, 0))


def transfer(adj, cut, z, promises, keep, target, image, stats):
    """Check the projected promise for all original abundant separators."""
    child = graph(keep, target)
    for s, extra in promises.items():
        if extra.bit_count() < 2:
            assert apices(image(s), target)
            continue
        t = image(s)
        assert t.bit_count() <= s.bit_count()
        crossing = sum(bool(p & s) for p in components(adj, sum(adj) ^ cut)) > 1
        if crossing:
            assert len(full(adj, cut)) == len(full(adj, s)) == z.bit_count()+1
            assert z.bit_count() == extra.bit_count()
            assert z & t == z
            stats['crossing images'] += 1
        elif s & ~cut and not s & ~keep:
            assert s == t and len(full(child, t)) >= len(full(adj, s))
            stats['preserved full counts'] += 1
            continue
        else:
            assert pairs(t) <= target
        # Opposite open ends came from different components before the split.
        for a, b in combinations(components(adj, sum(adj) ^ s), 2):
            for x, y in product(bits(a & keep & ~t), bits(b & keep & ~t)):
                assert pair_cut(child, target, t, x, y)
                stats['pair cuts'] += 1


@lru_cache(maxsize=4096)
def solve(n, vertices, edges):
    adj = graph(vertices, edges)
    options = candidates(adj, edges)
    if not options:
        return exact(n, edges)
    cut = min(options, key=lambda s: options[s].bit_count())
    return max(solve(n, k, h) for k, h, _ in children(adj, edges, cut, options[cut]))


def trial(n, edges, stats):
    vertices = (1 << n)-1
    adj = graph(vertices, edges)
    options = candidates(adj, edges)
    w = exact(n, edges)
    stats['graphs'] += 1
    if not options:
        return
    d = min(z.bit_count() for z in options.values())
    for cut, z in options.items():
        if z.bit_count() != d:
            continue
        assert cut.bit_count() <= w
        branch = list(children(adj, edges, cut, z))
        assert sum(len(pairs(k) - h) for k, h, _ in branch) < len(pairs(vertices) - edges)
        answer = max(solve(n, k, h) for k, h, _ in branch)
        assert answer == w
        stats['first splits'] += 1
        stats['multiple exceptions'] += int(d >= 2)
        for keep, h, image in branch:
            transfer(adj, cut, z, options, keep, h, image, stats)
            stats['minor maps'] += 1


def sweep():
    stats = Counter()
    for n in range(6):
        possible = pairs((1 << n)-1)
        for r in range(len(possible)+1):
            for es in combinations(possible, r):
                trial(n, frozenset(es), stats)
    for b in (3, 4):
        possible = cross(7, ((1 << b)-1) << 3)
        for r in range(len(possible)+1):
            for es in combinations(possible, r):
                trial(3+b, frozenset(es), stats)
    print('all graphs through five and fixed 3 by 3, 3 by 4 shores', dict(sorted(stats.items())))


def path(bags):
    tree = (bags[-1],)
    for b in reversed(bags[:-1]):
        tree = (b, tree, (0,))
    return tree


def examples():
    stats = Counter()
    for q in (3, 4, 5):
        left = (1 << q)-1
        right = left << q
        edges = cross(left, right)
        tree = path([left | y for y in bits(right)])
        recover(tree, edges, stats)
        assert exact(2*q, edges) == q
        trial(2*q, edges, stats)
        adj = graph(left | right, edges)
        # A split at the unhosted shore crosses every nonempty adhesion.
        for keep, h, image in children(adj, edges, right, exceptions(right, edges)):
            def project(t):
                return (image(t[0]),) + tuple(project(c) for c in t[1:])
            sub = project(tree)
            check(sub, keep, h, q+1)
            assert list(edges_of(sub)) == [image(s) for s in edges_of(tree)]
            stats['projected guides'] += 1
    # Add a private tail and allow a nontrivial clique in the cut.
    for left in (7, 15):
        q = left.bit_count()
        right = 7 << q
        tail = 1 << (q+3)
        edges = cross(left, right) | {tail | 1}
        if q == 4:
            edges |= {3}
        tree = path([right | 1 | tail, right | 3] + [right | x for x in bits(left & ~3)])
        recover(tree, edges, stats)
        trial(q+4, edges, stats)
    # Two crossing four-name cuts share vertex 1. Their clique parts are
    # {1,2} and {1,16}. Each pair of exceptions has a private common
    # neighbour also adjacent to 1. Open ends can survive in the same child.
    edges = cross(2, 1 | 16 | 32 | 64) | cross(16, 1 | 2 | 4 | 8)
    for i, (x, y) in enumerate(product((4, 8), (32, 64))):
        edges |= cross(128 << i, 1 | x | y)
    assert candidates(graph(2047, edges), edges) == {15: 12, 113: 96}
    trial(11, edges, stats)
    assert stats['crossing images'] and stats['pair cuts']
    assert stats['nonhosted'] and stats['unique recoveries'] and stats['rejections']
    print('recovery and crossing', dict(sorted(stats.items())))


def strict():
    # Four layers of three plus one extra common neighbour at each internal layer.
    # A disjoint K_{9,10} pins the width at nine, so improvement adds no core edge.
    layers = [7 << (3*i) for i in range(4)]
    tips = [1 << 12, 1 << 13]
    core = (1 << 12)-1
    vertices = (1 << 14)-1
    edges = frozenset().union(*(cross(a, b) for a, b in zip(layers, layers[1:])),
                              *(cross(a, b) for a, b in zip(layers[1:3], tips)))
    adj = graph(vertices, edges)
    tree = (layers[0] | layers[1],
            (layers[1] | layers[2], (layers[2] | layers[3],), (layers[2] | tips[1],)),
            (layers[1] | tips[0],))
    check(tree, vertices, edges, 6)
    assert max(m.bit_count() for m in adj.values()) <= 9
    for s in edges_of(tree):
        assert not apices(s, edges) and len(full(adj, s)) >= 3
    holes = 0
    for cut in subsets(core, 0):
        if cut.bit_count() < 3 or apices(cut, edges):
            assert len(list(components(adj, core ^ cut))) == 1
            holes += 1
    w = exact(14, edges)
    assert w == solve(14, vertices, edges) <= 5
    assert exact(19, cross(511, 1023 << 9)) == 9
    print('four layers of three', 'core width with tips', w, 'core deletions', holes, 'pinned width', 9)


def sharp():
    # Three rows, three centres and a two-edge bridge joining the first two rows.
    rows = [[1 << (3*i+j) for j in range(3)] for i in range(3)]
    centres = [1 << j for j in range(9, 12)]
    middle = 1 << 12
    edges = frozenset(a | b for row in rows for a, b in zip(row, row[1:]))
    edges |= {x | c for row in rows for x, c in zip(row, centres)}
    edges |= {middle | row[0] for row in rows[:2]}
    s = sum(centres)
    adj = graph((1 << 13)-1, edges)
    assert max(v.bit_count() for v in adj.values()) == 3
    assert exceptions(s, edges).bit_count() == len(full(adj, s)) == 2
    assert exact(13, edges) == 3 and exact(13, edges | pairs(s)) == 4
    print('two full components for two exceptions', 'width before 3, after 4')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    sweep()
    examples()
    strict()
    sharp()
