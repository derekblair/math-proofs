"""Reconstruct one outgoing tree from zero to six independent inputs.

Enumerate every assignment of two local names to the incoming and
outgoing interfaces. Inputs contain private branches at the root, at
live successors, under padding and at a repeated nonterminal. Verify
the resulting tree directly, including its exact prescribed target.
"""

from collections import Counter
from functools import cache
from itertools import product


PAD = (0, 0)


def target(mask, load):
    children = [(x, 0) for x in (1, 2) if mask & x]
    if len(children) == 1:
        children.append(PAD)
    return 0, load, *children


def private(i, offset):
    return 1 << (2 + 8*i + offset)


def input_tree(i, mask):
    root = private(i, 0)
    kids = []
    for j, x in enumerate((1, 2)):
        face = mask & x
        kids.append((face, (face,), (face | private(i, 1+j),)))
    if mask == 2:
        kids.reverse()
    tree = (root, *kids) if mask else (root,)
    tree = root, tree, (root | private(i, 3),)
    if mask:
        # The extra copy changes the private root. Its padding is
        # itself a hidden attachment at the empty bag.
        outer = private(i, 4)
        tree = outer, tree, (0, (0,), (private(i, 5),))
        tree = outer, tree, (outer | private(i, 6),)
    return tree


def check(tree, cap):
    bag, *kids = tree
    assert bag.bit_count() <= cap
    if not kids:
        return bag, {bag}
    l, r = kids
    a, left = check(l, cap)
    b, right = check(r, cap)
    assert not ((a & b) & ~bag)
    assert not ((bag & a) & ~l[0])
    assert not ((bag & b) & ~r[0])
    return bag | a | b, {bag} | left | right


def realizes(tree, boundary, record):
    """Independent test of all possible hidden and repeated positions."""

    @cache
    def visible(t):
        return t[0] & boundary if len(t) == 1 else (
            t[0] & boundary) | visible(t[1]) | visible(t[2])

    @cache
    def visit(t, s):
        bag = t[0]
        allowed = bag & boundary == s[0] and (bag & ~boundary).bit_count() <= s[1]
        if len(t) == 1:
            return allowed and len(s) == 2
        _, l, r = t
        if bag == l[0] and not visible(r) & ~bag and visit(l, s):
            return True
        if not allowed or len(s) == 2:
            return False
        return ((visit(l, s[2]) and visit(r, s[3])) or
                (visit(l, s) and visit(r, PAD)))

    return visit(tree, record)


def splice(bag, tree, hidden, terminal):
    bare = (bag, (bag,), tree) if terminal else (bag, tree, (0,))
    return bag, bare, hidden


def reconstruct(inputs, masks, out, stats):
    pending, left, right = [], [], []
    roots = [g[0] for g in inputs]
    for i, (g, a) in enumerate(zip(inputs, masks)):
        s = target(a, 1)
        while len(g) == 3 and realizes(g[1], a, s):
            old, g, hidden = g
            pending.append((i, old, hidden))
            stats['restored branches'] += 1
        roots[i] = g[0]
        if not a:
            assert len(g) == 1
            l, r = (0,), (0,)
        elif a == 2:
            _, r, l = g
            stats['right only'] += 1
        else:
            _, l, r = g
        left.append(l)
        right.append(r)

    def column(name, kids):
        z = (name,)
        for k, a in zip(kids, masks):
            if len(k) == 3:
                if not a & name:
                    stats['hidden below padding'] += 1
                z = splice(name, z, k[2], True)
        return z

    x, y = column(1, left), column(2, right)
    bag = sum(roots)
    if not out:
        z = bag, (bag, (bag,), x), y
    elif out == 3:
        z = bag, x, y
    else:
        z = splice(bag, x, y, False) if out == 1 else splice(bag, y, x, False)
    for i, old, hidden in reversed(pending):
        roots[i] = old
        z = splice(sum(roots), z, hidden, not out)
    return z


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions')
    stats = Counter()
    for m in range(7):
        cap = max(m, 2)
        for masks in product(range(4), repeat=m):
            inputs = [input_tree(i, a) for i, a in enumerate(masks)]
            names, old = 3, {0, 1, 2}
            roots = 0
            for a, g in zip(masks, inputs):
                seen, bags = check(g, cap)
                assert seen & names == a
                assert realizes(g, a, target(a, 1))
                roots |= g[0]
                old.update(bags)
                names |= seen
            for out in range(4):
                z = reconstruct(inputs, masks, out, stats)
                seen, bags = check(z, cap)
                assert z[0] == roots and seen == names
                assert all(any(not b & ~w for w in bags) for b in old)
                assert realizes(z, out, target(out, m))
                if m:
                    assert not realizes(z, out, target(out, m-1))
                    stats['smaller root loads rejected'] += 1
                stats['joint trees'] += 1
    print(dict(sorted(stats.items())))


if __name__ == '__main__':
    main()
