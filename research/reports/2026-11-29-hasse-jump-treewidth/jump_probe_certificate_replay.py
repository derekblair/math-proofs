"""Independently check lower witnesses and replay the numbered stack.

The validator does not call the terminal search or its pivot code. Its
low-coordinate elimination checks linear independence, the dimension
of the cut and the two spanning families. A witness owner can occur
twice only among required left terminals.
"""
from collections import Counter
from itertools import combinations
from random import Random

from jump_probe_discovery_replay import discover
from jump_terminal_cut_replay import certified_cut


def vertices(mask):
    return [i for i in range(mask.bit_length()) if mask >> i & 1]


def dimension(vectors):
    # Work by deleting a row and clearing its first nonzero coordinate.
    pending = list(vectors)
    rank = 0
    while pending:
        row = pending.pop()
        if row:
            pivot = row & -row
            pending = [v ^ row if v & pivot else v for v in pending]
            rank += 1
    return rank


def valid(rows, left, right, result):
    side, near, far, owners = result
    full = (1 << len(rows))-1
    if any(x < 0 or x > full for x in (side, near, far, left, right)):
        return False
    if left & side != left or right & side or near & side or far & ~side:
        return False
    rank = dimension(rows[i] & ~side for i in vertices(side))
    if any(t.bit_count() != rank or dimension(rows[i] & other for i in vertices(t)) != rank
           for t, other in ((near, side), (far, full ^ side))):
        return False
    seen = set()
    vectors = []
    for x, tag in owners:
        if tag not in (0, 1) or x not in range(len(rows)) or right >> x & 1:
            return False
        if x in seen and not left >> x & 1:
            return False
        seen.add(x)
        vectors.append(rows[x] if tag else 1 << x)
    return len(vectors) == dimension(vectors) == (full ^ right).bit_count()+rank


def stack(rows, stats):
    """Use the lists, all trials, first tie and 2n+1 ticks of Probe.Numeric."""
    n = len(rows)
    jobs, emitted, forks = [(list(range(n)), [])], [], {}
    full = (1 << n)-1

    def bits(s):
        return sum(1 << x for x in s)

    def peel(s, probes):
        return [([s[0]], []), (s[1:], sorted(set(probes) | {s[0]}))]

    for _ in range(2*n+1):
        stats['ticks'] += 1
        s, t = jobs[0] if jobs else ([], [])
        masks = [[]]
        for i in t:
            masks = masks + [w+[i] for w in masks]
        replies = []
        for w in masks:
            a, b = bits(w), bits(t)^bits(w)
            answer = certified_cut(rows, a, b)
            assert valid(rows, a, b, answer)
            side, u, v, _ = answer
            stats['stack certificates'] += 1
            if 3*max(len(w), len(t)-len(w)) <= 2*len(t):
                replies.append((vertices(side), vertices(u), vertices(v)))
        trial = min(replies, key=lambda a: max(len(a[1]), len(a[2])), default=([], [], []))
        if not jobs:
            continue
        jobs.pop(0)
        if len(s) <= 1:
            emitted += s
            continue
        a, u, v = trial
        l = [x for x in s if x in a]
        r = [x for x in s if x not in a]
        near = sorted(set(u) | (set(t) & set(a)))
        far = sorted(set(v) | (set(t) - set(a)))
        if len(t) <= 1:
            children = peel(s, t)
        elif not l or not r:
            children = peel(s, near if l else far)
        else:
            children = [(l, near), (r, far)]
        forks[bits(s)] = tuple(bits(child) for child, _ in children)
        jobs[:0] = children
    assert not jobs and bits(emitted) == full
    assert (emitted, forks) == discover(rows)
    stats['stack outputs'] += 1


def check(rows, stats, pairs):
    for left, right in pairs:
        answer = certified_cut(rows, left, right)
        assert valid(rows, left, right, answer)
        s, u, v, proof = answer
        stats['certificates'] += 1
        if proof:
            assert not valid(rows, left, right, (s, u, v, proof[:-1]))
            stats['short proofs rejected'] += 1
        if u:
            assert not valid(rows, left, right, (s, u & (u-1), v, proof))
            stats['missing tests rejected'] += 1
    stack(rows, stats)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    stats = Counter()
    for n in range(6):
        edges = list(combinations(range(n), 2))
        pairs = [(a, b) for a in range(1 << n) for b in range(1 << n) if not a & b]
        for graph in range(1 << len(edges)):
            rows = [0]*n
            for i in vertices(graph):
                x, y = edges[i]
                rows[x] |= 1 << y
                rows[y] |= 1 << x
            check(rows, stats, pairs)
    print('all simple graphs through five vertices', dict(sorted(stats.items())))
    rng = Random(196801)
    stats = Counter()
    for n in range(6, 14):
        for _ in range(12):
            rows = [0]*n
            for x, y in combinations(range(n), 2):
                if rng.getrandbits(1):
                    rows[x] |= 1 << y
                    rows[y] |= 1 << x
            pairs = []
            for _ in range(64):
                a = rng.getrandbits(n)
                pairs.append((a, rng.getrandbits(n) & ~a))
            check(rows, stats, pairs)
    print('seeded graphs through thirteen vertices', dict(sorted(stats.items())))
    # A free owner with two independent choices gives a false lower
    # bound if the one-per-free-vertex condition is dropped.
    assert not valid([4, 0, 1], 0, 4, (1, 4, 1, ((0, 0), (0, 1), (1, 0))))
