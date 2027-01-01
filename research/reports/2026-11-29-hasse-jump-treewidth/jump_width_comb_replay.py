"""A Boolean lattice inside the reachable rows of the forced profile table.

Use one prescribed unary guide on an edgeless graph for each m. Check
individual derivations against the unmodified transitions. We do not run
the full table, optimize the guide or prune rows by dominance.
"""

from collections import Counter
from functools import cache
from itertools import product
from math import comb

from jump_width_guide_replay import _check
from jump_width_loads_replay import below
from jump_width_profiles_replay import forget, mark, shape, typical


def guide_size(m):
    # Start with the 2m permanent names, introduce one isolated vertex,
    # forget it and repeat. The top bag has the permanent names again.
    boundary = (1 << (2*m)) - 1
    tree = (boundary, ())
    count = 4*m**4
    for i in range(2*m, 2*m+count):
        tree = (boundary, ((boundary | (1 << i), (tree,)),))
    return _check(2*m+count, (), 5*m-1, tree)


def comb_row(m, stats):
    """Make each new arm the left child, copying a fork when necessary."""
    tree = (0, (0,), ())
    for j in range(2*m):
        bit = 1 << j
        mask, w, kids = tree
        if j < m:
            new = (mask | bit, w, ())
        else:
            arm = (bit, (0,), ())
            for i in reversed(range(1, m+1)):
                arm = (mask >> i << i, (0,), (arm,))
            new = (mask, w, (arm,) + (kids if len(kids) < 2 else (tree,)))
        assert new in mark(tree, bit, 0, 5*m)
        tree = new
        stats['boundary steps'] += 1
    return tree


def arm_paths(tree):
    """Rightmost arm first, then descend each arm from its first loss."""
    mask, _, kids = tree
    for i in reversed(range(len(kids))):
        child = kids[i]
        if child[0] == mask:
            for path in arm_paths(child):
                yield (i,) + path
        else:
            path = (i,)
            while child[2]:
                yield path
                assert len(child[2]) == 1
                child = child[2][0]
                path += (0,)


def replace(tree, path, change):
    if not path:
        return change(*tree)
    mask, w, kids = tree
    i = path[0]
    new = replace(kids[i], path[1:], change)
    return mask, w, kids[:i] + (new,) + kids[i+1:]


def increments(bits):
    """Yield the unmarked prefix, marked value and unmarked suffix.

    Keep the old valley and raise a copy to the new valley. Keep this
    new valley on the right and raise its left copy to the new peak.
    """
    word = (0,)
    for i, b in enumerate(bits):
        valley = 2*i+1+b
        peak = 4*len(bits)-i
        for x in range(word[-1], valley):
            yield word, x, ()
        for x in range(valley, peak):
            yield word, x, (valley,)
        word += (peak, valley)


@cache
def local_mark(tree, bit, cap, candidate):
    return candidate in mark(tree, bit, 0, cap)


def step(tree, path, bit, cap, pre, x, post, full):
    # With no required neighbours, the first loop of mark lifts *every*
    # child output leaving siblings and parent labels unchanged. Follow
    # those choices directly, then use the generator at the selected node.
    # For the two smallest combs also test whole-tree enumeration on
    # the all-zero and all-one patterns.

    def marked(mask, w, kids):
        assert w in (pre, pre + (x,), pre + (x,) + post)
        child = ((mask, post, kids),) if post else kids
        candidate = mask, pre, ((mask | bit, (x,), child),)
        assert local_mark((mask, w, kids), bit, cap, candidate)
        return candidate

    w = pre + (x+1,) + post
    assert typical(w) == w
    candidate = replace(tree, path, marked)
    if full:
        assert candidate in mark(tree, bit, 0, cap)
    out = forget(candidate, bit)
    assert out == replace(tree, path, lambda mask, _, kids: (mask, w, kids))
    return out


def realize(tree, paths, m, bits, stats):
    full = m <= 2 and len(set(bits)) == 1
    fresh = iter(1 << i for i in range(2*m, 2*m+4*m**4))
    for i, path in enumerate(paths):
        for change in increments(bits[m*i:m*(i+1)]):
            tree = step(tree, path, next(fresh), 5*m, *change, full)
            stats['increments'] += 1
    # Fill out the fixed schedule with fresh terminal tips at a leaf.
    for bit in fresh:
        assert any(forget(u, bit) == tree for u in mark(tree, bit, 0, 5*m))
        stats['padding'] += 1
    return tree


def words(tree):
    yield tree[1]
    for child in tree[2]:
        yield from words(child)


def check(m, patterns):
    stats = Counter()
    tree = comb_row(m, stats)
    paths = tuple(arm_paths(tree))
    assert len(paths) == len(set(paths)) == m*m
    rows = {}
    for bits in patterns:
        out = realize(tree, paths, m, bits, stats)
        assert shape(out) == shape(tree)
        rows[bits] = tuple(words(out))
    assert len(set(rows.values())) == len(rows)
    assert stats['increments'] + stats['padding'] == 4*m**4*len(rows)
    for a, b in product(rows, repeat=2):
        actual = all(below(x, y) for x, y in zip(rows[a], rows[b]))
        assert actual == all(x <= y for x, y in zip(a, b))
        stats['ordered comparisons'] += 1
    middle = sum(sum(bits) == m**3//2 for bits in rows)
    if m <= 2:
        assert len(rows) == 2**(m**3) and middle == comb(m**3, m**3//2)
    print('m', m, 'guide (bag size, nodes)', guide_size(m), 'rows', len(rows),
          'middle', middle, dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    for size in (1, 2):
        check(size, product(range(2), repeat=size**3))
    for size in (3, 4):
        n = size**3
        check(size, [(0,)*n, (1,)*n, tuple(i % 2 for i in range(n)),
                     tuple((i+1) % 2 for i in range(n))])
