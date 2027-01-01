"""Compose total maps down all eligible split paths on small graphs.

All exceptions meeting the full-component bound and all injections of
these exceptions into discarded full components are tested. Unused names
remain in the map, including after their retirement. Vertices are bits.
"""

from collections import Counter
from itertools import combinations, permutations

from jump_leaf_adhesion_replay import graph, induced
from jump_leaf_almost_replay import apices, exact
from jump_leaf_guide_replay import pairs
from jump_width_holes_replay import components, neighbourhood
from jump_width_profiles_replay import bits, subsets


def improved(vertices, edges, k):
    """A pair is added exactly when all affordable deletions leave it linked."""
    adj = graph(vertices, edges)
    add = set(pairs(vertices)) - edges
    for cut in subsets(vertices, 0):
        if cut.bit_count() > k:
            continue
        for c in components(adj, vertices ^ cut):
            add.difference_update(x | y for x in bits(c)
                                  for y in bits(vertices ^ cut ^ c))
    return edges | add


def splits(live, edges, stats):
    adj = graph(live, edges)
    for cut in subsets(live, 0):
        parts = tuple(components(adj, live ^ cut))
        full = [c for c in parts if neighbourhood(adj, c) == cut]
        if len(full) < 2:
            continue
        feasible = [z for z in subsets(cut, 0) if z.bit_count() < len(full)
                    and pairs(cut ^ z) <= edges]
        if not feasible:
            continue
        minimum = min(map(int.bit_count, feasible))
        n = live.bit_length()
        assert exact(n, edges) == max(
            exact(n, induced(part | cut, edges) | pairs(cut)) for part in parts)
        stats['width identities'] += 1
        # Each missing pair is counted in both orders. A child must
        # pay for its incoming edge in addition to its own omissions.
        missing = pairs(live) - edges
        bill = sum(1 + 2 * len(pairs(part | cut) - edges - pairs(cut))
                   for part in parts)
        assert bill <= 2 * len(missing)
        stats['tight split bills'] += bill == 2 * len(missing)
        for z in feasible:
            for part in parts:
                keep = part | cut
                assert keep != live
                target = induced(keep, edges) | pairs(cut)
                choices = [d for d in full if d != part]
                for donors in permutations(choices, z.bit_count()):
                    step = {v: x for x, d in zip(bits(z), donors) for v in bits(d)}
                    stats['child maps'] += 1
                    stats['nonminimum exception choices'] += z.bit_count() > minimum
                    stats['several exceptions'] += z.bit_count() >= 2
                    stats['nonfull children'] += part not in full
                    yield keep, target, step


def trial(n, edges, stats):
    vertices = (1 << n)-1
    k = exact(n, edges)
    original = graph(vertices, edges)
    base = improved(vertices, edges, k)
    adj = graph(vertices, base)
    assert exact(n, base) == k
    stats['graphs'] += 1
    stats['new edges'] += len(base - edges)

    # Check the old open sides, even above the improvement budget.
    screens = []
    for cut in subsets(vertices, 0):
        if not apices(cut, base):
            continue
        sides = set(components(original, vertices ^ cut))
        assert sides == set(components(adj, vertices ^ cut))
        if len(sides) >= 2:
            screens.append((cut, sides))
            stats['separating almost-cliques'] += 1
            stats['above budget'] += cut.bit_count() > k

    seen = set()

    def visit(live, current, image, depth):
        key = live, current, tuple(image.values())
        if key in seen:
            return
        seen.add(key)
        stats['distinct projections'] += 1
        stats['depth two or more'] += depth >= 2
        assert all(image[v] == v for v in bits(live))

        fibres = {}
        for v, label in image.items():
            fibres[label] = fibres.get(label, 0) | v
        for label, fibre in fibres.items():
            assert len(list(components(adj, fibre))) == 1
            stats['retired nontrivial fibres'] += not label & live and fibre != label
        pushed = {image[i] | image[j] for e in base for i, j in [tuple(bits(e))]
                  if live & image[i] and live & image[j] and image[i] != image[j]}
        assert pushed == current

        children = tuple(splits(live, current, stats))
        for keep, target, step in children:
            composed = {v: step.get(label, label) for v, label in image.items()}
            stats['recontracted names'] += sum(label != v and label in step
                                               for v, label in image.items())
            visit(keep, target, composed, depth+1)
        if children:
            return
        stats['terminal projections'] += 1
        for cut, sides in screens:
            blocked = sum({image[v] for v in bits(cut)}) & live
            assert apices(blocked, current)
            owners = {side for side in sides if any(fibres[v] & side
                      for v in bits(live ^ blocked))}
            assert len(owners) <= 1
            stats['terminal cut checks'] += 1

    visit(vertices, base, {v: v for v in bits(vertices)}, 0)


def cycle(s):
    n = 4*s
    vertices = (1 << n)-1
    edges = frozenset((1 << i) | (1 << ((i+1) % n)) for i in range(n))
    adj = graph(vertices, edges)
    assert edges == improved(vertices, edges, 2)
    left = sum(1 << (4*i+1) for i in range(s))
    right = left << 2
    cut = vertices ^ left ^ right
    assert not apices(cut, edges)
    assert all(neighbourhood(adj, c) != cut for c in components(adj, left | right))
    price = min(d.bit_count() for d in subsets(vertices, 0)
                if all(not (c & left and c & right)
                       for c in components(adj, vertices ^ d)))
    assert price == s
    for x in bits(left):
        screen = adj[x]
        assert not screen & ~cut and apices(screen, edges)
        assert all(not (c & x and c & right)
                   for c in components(adj, vertices ^ screen))
    print('Alternating cycle length', n, 'price', price, 'screened pairs', s*s)


def main():
    for s in (2, 3):
        cycle(s)
    stats = Counter()
    for n in range(6):
        possible = sorted(pairs((1 << n)-1))
        for m in range(len(possible)+1):
            for chosen in combinations(possible, m):
                trial(n, frozenset(chosen), stats)
    assert stats['nonminimum exception choices'] and stats['new edges']
    assert stats['recontracted names'] and stats['retired nontrivial fibres']
    print('All labelled graphs through five vertices', dict(sorted(stats.items())))

    stats = Counter()
    biclique = frozenset(x | y for x in bits(7) for y in bits(56))
    trial(6, biclique, stats)
    trial(7, biclique | {1 | 64}, stats)
    assert stats['several exceptions'] and stats['nonfull children']
    print('Three by three biclique with and without a leaf', dict(sorted(stats.items())))


if __name__ == '__main__':
    main()
