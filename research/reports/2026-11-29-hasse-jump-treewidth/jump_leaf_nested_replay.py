"""Place names at old guide bags using simultaneous minimum separations.

Compare ordered separations with endpoint deletion. Then project the
placements to the pieces of the improved graph by composing minor maps.
Vertex sets use bit masks. Guide nodes use integer indices in preorder.
"""

from collections import Counter
from functools import cache
from itertools import combinations

from jump_leaf_abundant_replay import candidates, children, cross
from jump_leaf_adaptive_replay import improved
from jump_leaf_adhesion_replay import graph
from jump_leaf_almost_replay import apices, exact
from jump_leaf_guide_replay import check, guides, pairs
from jump_leaf_majority_replay import cut_prices, separations
from jump_leaf_mixed_replay import bag_list
from jump_width_holes_replay import components
from jump_width_profiles_replay import bits


def le(s, t):
    return not s[0] & ~t[0] and not t[1] & ~s[1]


@cache
def least(vertices, edges, left, right):
    price = cut_prices(vertices, edges)(vertices ^ right, vertices ^ (left | right), 0)
    opts = [(x | cut, y | cut) for x, y, cut in separations(vertices, edges)
            if cut.bit_count() == price and not x & right and not y & left]
    # Compute the meet and independently test leastness and optimality.
    a, b = vertices, 0
    for x, y in opts:
        a &= x
        b |= y
    assert (a, b) in opts and all(le((a, b), s) for s in opts)
    return (a, b), len(opts)


def index(tree):
    bags, parent, below = {}, {}, {}

    def visit(t, p):
        i = len(bags)
        bags[i], parent[i] = t[0], p
        below[i] = {i}
        for child in t[1:]:
            below[i].update(visit(child, i))
        return below[i]

    visit(tree, None)
    return bags, parent, below


def clusters(parent, marked):
    # Marked edges are identified by their lower endpoints.
    groups = {}
    for i in parent:
        j = i
        while j in marked:
            j = parent[j]
        groups.setdefault(j, set()).add(i)
    return groups.values()


def place(bags, parent, below, cuts, cluster, fibres, edges, budget, stats):
    """Return to bags of the original guide, with no need for projected edges there."""
    inside = [i for i in cluster if parent[i] in cluster]
    blocks = {i: 0 for i in cluster}
    for x, fibre in fibres.items():
        z = next(v for v in bits(fibre) if any(bags[i] & v for i in cluster))
        allowed = {i for i in cluster if bags[i] & z}
        highest = min(allowed)
        for i in inside:
            a, b = cuts[i]
            if not b & z:
                allowed &= below[i]
            if not a & z:
                allowed -= below[i]
        assert allowed
        blocks[min(allowed)] |= x
        stats['placements'] += 1
        stats['moved from highest'] += highest not in allowed
        stats['changed representative'] += x != z
    for i, block in blocks.items():
        assert block.bit_count() <= bags[i].bit_count()

    covers = {}
    for i in inside:
        a, b = cuts[i]
        cover = sum(x for x, f in fibres.items() if f & a & b)
        assert cover.bit_count() <= budget
        side = sum(blocks[j] for j in cluster & below[i])
        assert all(e & cover for e in edges if e & side and e & ~side)
        covers[i] = cover
        stats['tree cuts'] += 1
        stats['nonempty crossings'] += any(e & side and e & ~side for e in edges)

    def visit(i):
        kids = [j for j in inside if parent[j] == i]
        cover = covers.get(i, 0)
        for j in kids:
            cover |= covers[j]
        assert cover.bit_count() <= 3 * budget
        # Test the block itself and every binary intermediate union.
        part = blocks[i]
        assert all(e & cover for e in edges if e & part and e & ~part)
        for j in kids:
            other = visit(j)
            assert not part & other
            part |= other
            assert all(e & cover for e in edges if e & part and e & ~part)
            stats['binary joins'] += 1
        return part

    assert visit(min(cluster)) == sum(fibres)
    stats['placements of whole pieces'] += 1


@cache
def pieces(vertices, edges):
    """Use minimum-exception splits without reading any guide or prices."""
    adj = graph(vertices, edges)
    options = candidates(adj, edges)
    if not options:
        return ({x: x for x in bits(vertices)}, edges),
    s = min(options, key=lambda x: options[x].bit_count())
    result = []
    for keep, target, image in children(adj, edges, s, options[s]):
        for sub, local in pieces(keep, target):
            fibres = {x: sum(v for v in bits(vertices) if image(v) & f) for x, f in sub.items()}
            assert all(len(list(components(adj, f))) == 1 for f in fibres.values())
            assert all(not f & g for f, g in combinations(fibres.values(), 2))
            assert local == {x | y for x, y in combinations(fibres, 2)
                             if any(e & fibres[x] and e & fibres[y] for e in edges)}
            result.append((fibres, local))
    return tuple(result)


@cache
def reference(n, edges):
    vertices = (1 << n)-1
    w = exact(n, edges)
    h = improved(n, edges, w)
    atoms = pieces(vertices, h)
    assert w == max(exact(n, local) for _, local in atoms)
    return w, h, candidates(graph(vertices, h), h), atoms


def trial(n, tree, edges, stats, threshold=None):
    vertices = (1 << n)-1
    check(tree, vertices, edges, n)
    w, h, eligible, atoms = reference(n, edges)
    bags, parent, below = index(tree)
    cuts, prices, adhesions = {}, {}, {}
    stats['guide graph pairs'] += 1
    for i in range(1, len(bags)):
        s = bags[i] & bags[parent[i]]
        region = 0
        for j in below[i]:
            region |= bags[j]
        left, right = region ^ s, vertices ^ region
        (a, b), count = least(vertices, edges, left, right)
        cuts[i] = (a, b)
        prices[i] = (a & b).bit_count()
        adhesions[i] = s
        stats['minimum cuts'] += 1
        stats['ties'] += count > 1
        stats['below adhesion'] += prices[i] < s.bit_count()
        if prices[i] <= w:
            assert all(e & a == e or e & b == e for e in h)
            stats['forced across old open sides'] += any(e & left and e & right for e in h)
    for i, j in combinations(cuts, 2):
        if j in below[i]:
            assert le(cuts[j], cuts[i])
            stats['descendants'] += 1
        else:
            assert below[i].isdisjoint(below[j]) and le(cuts[i], cuts[j][::-1])
            stats['incomparable'] += 1
    place(bags, parent, below, cuts, below[0], {v: v for v in bits(vertices)},
          edges, max(prices.values(), default=0), stats)

    if threshold is None:
        threshold = max((prices[i] for i, s in adhesions.items()
                         if s not in eligible and not apices(s, h)), default=0)
    if threshold > w:
        return
    marked = {i for i in cuts if prices[i] <= threshold}
    for i in cuts.keys() - marked:
        assert adhesions[i] in eligible or apices(adhesions[i], h)
        stats['several exceptions'] += not apices(adhesions[i], h)
    stats['mixed'] += 0 < len(marked) < len(cuts)
    unions = []
    for group in clusters(parent, marked):
        host = 0
        for i in group:
            host |= bags[i]
        unions.append((host, group))
    assert all(any(e & host == e for host, _ in unions) for e in h)
    for fibres, local in atoms:
        stats['atoms'] += 1
        stats['contracted atoms'] += any(f.bit_count() > 1 for f in fibres.values())
        hosts = [g for host, g in unions if all(f & host for f in fibres.values())]
        assert hosts
        for group in hosts:
            place(bags, parent, below, cuts, group, fibres, local, threshold, stats)


def sweep():
    stats = Counter()
    for parents, limit in [((-1, 0, 0), 4), ((-1, 0, 0, 1, 1), 3)]:
        for n in range(limit+1):
            for tree, possible, _ in guides(n, parents):
                for size in range(len(possible)+1):
                    for es in combinations(sorted(possible), size):
                        trial(n, tree, frozenset(es), stats)
    tree = (5, (7, (11,), (20,)), (37,))
    possible = sorted(frozenset().union(*(pairs(b) for b in bag_list(tree))))
    for size in range(len(possible)+1):
        for es in combinations(possible, size):
            trial(6, tree, frozenset(es), stats)
    assert all(stats[k] for k in ('descendants', 'incomparable', 'ties', 'mixed',
                                  'nonempty crossings', 'moved from highest', 'contracted atoms'))
    print('small guides and fixed nested guide', dict(sorted(stats.items())))


def examples():
    stats = Counter()
    # Improvement need not respect the original guide on a cheap edge.
    trial(5, (29, (30,), (0,)), cross(3, 28), stats, 1)
    assert stats['forced across old open sides'] == 1
    # In K_{4,4} the cut with two vertices of the second shore on
    # each side has price two. Each singleton cut has price one.
    trial(8, (31, (47,), (79, (143,), (0,))), cross(15, 240), stats, 1)
    assert stats['several exceptions'] and stats['mixed'] and stats['contracted atoms']
    assert stats['changed representative']
    print('two bicliques', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    examples()
    sweep()
