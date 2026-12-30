"""Finite checks of load shortening, directory bounds and capped joins."""

from collections import Counter
from itertools import product

from jump_width_profiles_replay import sums, typical


def below(a, b):
    """Can a monotone path cross the grid of cells with a[i] <= b[j]?"""
    above = [True] + [False]*len(b)
    for x in a:
        row = [False]
        for j, y in enumerate(b, 1):
            row.append(x <= y and (above[j-1] or above[j] or row[-1]))
        above = row
    return above[-1]


def first_pair(w):
    """Take the first available edit in lexicographic endpoint order."""
    for i, x in enumerate(w):
        for j in range(i+1, len(w)):
            y = w[j]
            if j == i+1:
                if x == y:
                    return w[:j] + w[j+1:]
            elif all(min(x, y) <= z <= max(x, y) for z in w[i+1:j]):
                return w[:i+1] + w[j:]
    return w


def check_reductions():
    stats = Counter()
    for n in range(9):
        for w in product(range(4), repeat=n):
            out = typical(w)
            assert below(w, out) and below(out, w)
            v = w
            while (next_word := first_pair(v)) != v:
                assert len(next_word) < len(v)
                stats['first-pair edits'] += 1
                v = next_word
            assert out == v
            stats['words'] += 1
            stats['changed'] += out != w
    print('lengths 0 to 8 over 0 to 3', dict(stats))


def check_directories():
    # A reducible prefix remains reducible under every extension.
    stats = Counter()
    for k in range(7):
        pending = [()]
        codes = {}
        longest = count = 0
        while pending:
            w = pending.pop()
            for x in range(k+1):
                v = w + (x,)
                # Only a suffix can introduce a new shortening.
                if w and w[-1] == x:
                    continue
                if any(min(y, x) <= min(v[i+1:-1]) and max(v[i+1:-1]) <= max(y, x)
                       for i, y in enumerate(v[:-2])):
                    continue
                assert first_pair(v) == typical(v) == v
                lo, hi = min(v), max(v)
                assert len(v) <= 2*(hi-lo)+1
                for m, y in enumerate(v):
                    if y != lo:
                        continue
                    left, right = frozenset(v[:m]), frozenset(v[m+1:])
                    assert len(left) + len(right) == len(v)-1
                    reflected = {lo+hi-z for z in right}
                    assert not (left & reflected & {lo, hi})
                    key = (lo, left, right)
                    assert codes.setdefault(key, v) == v
                pending.append(v)
                longest = max(longest, len(v))
                count += 1
        assert longest == 2*k+1 and count <= len(codes) <= (k+1)*4**(k+1)
        stats['words'] += count
        stats['codes'] += len(codes)
    print('all nonempty reduced words for each cap 0 to 6', dict(stats))


def grid_sums(a, b):
    """Independent forward enumeration including path multiplicities."""
    paths = {(0, 0): Counter({(): 1})}
    for i, x in enumerate(a, 1):
        for j, y in enumerate(b, 1):
            here = paths[i, j] = Counter()
            for prev in ((i-1, j), (i, j-1), (i-1, j-1)):
                if prev in paths:
                    for w, count in paths[prev].items():
                        here[w + (x+y,)] += count
    return paths[len(a), len(b)]


def check_joins():
    stats = Counter()
    for k, limit in ((1, 4), (2, 3)):
        words = [w for n in range(1, limit+1) for w in product(range(k+1), repeat=n)]
        for a, b in product(words, repeat=2):
            all_paths = grid_sums(a, b)
            left, right = typical(a), typical(b)
            for cap in range(2*k+1):
                raw = Counter(sums(a, b, cap))
                assert raw == {w: c for w, c in all_paths.items() if max(w) <= cap}
                joined = set(sums(left, right, cap))
                packed = {typical(w) for w in joined}
                for outputs in (joined, packed):
                    # Every old output has a replacement no larger after
                    # stuttering, and conversely. The sets need not coincide.
                    assert all(any(below(t, s) for t in outputs) for s in raw)
                    assert all(any(below(s, t) for s in raw) for t in outputs)
                stats['capped pairs'] += 1
                stats['blocked'] += not raw
                stats['raw paths'] += sum(raw.values())
                stats['distinct output sets changed'] += set(raw) != joined
    assert stats['blocked'] and stats['distinct output sets changed']
    print('binary words through four and ternary through three, all caps', dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    check_directories()
    check_reductions()
    check_joins()
