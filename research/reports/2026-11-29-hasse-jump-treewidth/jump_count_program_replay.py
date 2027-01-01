"""Replay fixed-width signed plans against integers and literal extensions."""

from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from math import comb
from random import Random

from jump_prefix_replay import extensions
from jump_required_subsets_signed_replay import cover_reduction, rank_choices


def bits(x):
    return tuple((x >> j) & 1 for j in range(x.bit_length()))


def value(w):
    return sum(d << j for j, d in enumerate(w))


def plus(k, a, b):
    out = []
    carry = 0
    for j in range(k):
        carry += (a[j] if j < len(a) else 0) + (b[j] if j < len(b) else 0)
        out.append(carry & 1)
        carry >>= 1
    return tuple(out)


def times(k, a, b):
    acc = ()
    for d in reversed(b):
        acc = plus(k, (0,) + acc, a if d else ())
    return acc


class Plan:
    """Store in creation order. A line reads relative to the newest cell."""

    def __init__(self, k):
        self.k = k
        self.words = [(1,) * k, (1,) + (0,) * (k - 1) if k else ()]
        self.ints = [-1, 1]

    def line(self, pairs):
        total, acc = 0, (0,) * self.k
        for i, j in pairs:
            a, b = (self.words[-1-u] if u < len(self.words) else () for u in (i, j))
            x, y = (self.ints[-1-u] if u < len(self.ints) else 0 for u in (i, j))
            total += x*y
            acc = plus(self.k, acc, times(self.k, a, b))
            assert len(acc) == self.k and value(acc) == total % (1 << self.k)
        return total, acc

    def push(self, pairs):
        total, word = self.line(pairs)
        self.ints.append(total)
        self.words.append(word)
        return len(self.ints) - 1

    def finish(self, n, flags):
        assert self.k == 2*n+1
        sign = len(self.words) - 2 + n % 2
        total, acc = self.line((sign, i) for i, on in flags if on)
        assert 0 <= total <= 1 << (2*n) and total == value(acc)
        return total


def arithmetic():
    checks = 0
    for k, x, y in product(range(8), range(32), range(32)):
        a, b = bits(x) + (0,)*2, bits(y) + (0,)*(x % 3)
        assert value(plus(k, a, b)) == (x+y) % (1 << k)
        assert value(times(k, a, b)) == x*y % (1 << k)
        checks += 1
    rng = Random(19634)
    for k in (0, 1, 2, 5, 11, 31, 67, 129):
        for _ in range(12):
            p = Plan(k)
            for _ in range(16):
                p.push([(rng.randrange(len(p.words)+3), rng.randrange(len(p.words)+3))
                        for _ in range(rng.randrange(8))])
    print(f"{checks} pairs, 96 random plans of 16 lines")


def check_indices(n, edges, plan, addresses, scores, top, winners, stats):
    """Use every matrix position, including the fixed zeroes at nonedges."""
    offset = {e: i for i, e in enumerate(edges)}
    words = {b: tuple(b[offset[e]] if e in offset else 0
                      for e in product(range(n), repeat=2)) for b in addresses}
    ordered = sorted(words[b] for b in winners)
    m = n*n

    @cache
    def reply(prefix):
        z = plan.finish(n, [(i, scores[b] == top and words[b][:len(prefix)] == prefix)
                            for b, i in addresses.items()])
        out = (bits(z) + (0,)*(m+1))[:m+1]
        assert value(out) == z
        return out

    def walk(arg, seek):
        prefix, lower = (), ()
        for j in range(m):
            z = reply(prefix + (0,))
            boundary = plus(max(len(lower), len(z))+1, lower, z)
            right = value(arg) >= value(boundary) if seek else arg[j]
            prefix += (int(right),)
            lower = boundary if right else lower
            assert len(lower) <= m+j+2
        return prefix, lower

    for i, word in enumerate(ordered):
        _, rank = walk(word, False)
        assert value(rank) == i and walk(rank, True)[0] == word
        stats["indices"] += 1
    reply.cache_clear()


def families():
    stats = Counter()
    for n in range(6):
        pairs = tuple(combinations(range(n), 2))
        graphs = {cover_reduction(n, [e for e, u in zip(pairs, w) if u])
                  for w in product((0, 1), repeat=len(pairs))}
        for edges in sorted(graphs):
            family = {b for w in extensions(n, edges)
                      for b in product(*[(0, 1) if z else (0,) for z in w])}
            # One line per tied subset, one product per contributing weak order.
            groups = defaultdict(list)
            for ranks, _, _, size in rank_choices(n, edges):
                b = tuple(int(ranks[i] == ranks[j]) for i, j in edges)
                groups[b].append((size % 2, len(set(ranks)) % 2))
            p = Plan(2*n+1)
            ids = {}
            for b, terms in groups.items():
                offset = len(ids)
                ids[b] = p.push((offset+i, offset+j) for i, j in terms)
                stats["terms"] += len(terms)
            addresses = {b: len(p.words)-1-i for b, i in ids.items()}
            assert set(addresses) == family
            for j in range(n+1):
                flags = [(i, sum(b) == j) for b, i in addresses.items()]
                assert p.finish(n, flags) == sum(sum(b) == j for b in family)
                stats["bins"] += 1
            m = len(edges)
            for gains in ([1]*m, [0]*m, [-1]*m,
                          [(-2**101, 0, 2**107+1)[i % 3] for i in range(m)]):
                scores = {b: sum(x*y for x, y in zip(b, gains)) for b in family}
                top = max(scores.values())
                winners = [b for b in family if scores[b] == top]
                check_indices(n, edges, p, addresses, scores, top, winners, stats)
                for length in range(m+1):
                    for prefix in product((0, 1), repeat=length):
                        flags = [(i, scores[b] == top and b[:length] == prefix)
                                 for b, i in addresses.items()]
                        got = p.finish(n, flags)
                        assert got == sum(b[:length] == prefix for b in winners)
                        stats["prefixes"] += 1
                        stats["empty"] += got == 0
            stats["orders"] += 1
    print(dict(sorted(stats.items())))


def large():
    # Build 2^(2^16), negate it and cancel before the root sign.
    p = Plan(5)
    p.push([(0, 0), (1, 1)])
    for _ in range(16):
        p.push([(0, 0)])
    peak = p.ints[-1].bit_length()
    p.push([(0, len(p.words)-1)])
    assert p.finish(2, [(0, True), (1, True), (len(p.words)-2, True)]) == 1

    # A chain on 145 vertices has 144 simultaneously realizable covers.
    n = 145
    p = Plan(2*n+1)
    row = [0]  # One vertex, coefficient -1.
    for _ in range(n-1):
        prev = row
        row = []
        for j in range(len(prev)+1):
            end = len(p.words) - 1
            # Multiply by -1 each step so that the next row has the root sign.
            row.append(p.push((end-prev[i], end) for i in (j-1, j) if 0 <= i < len(prev)))
    # Copy the central coefficient to the most recent address.
    end = len(p.words) - 1
    p.push([(end-row[72], end-1)])
    count = p.finish(n, [(0, True)])
    assert count == comb(n-1, 72)
    print(f"cancelled {peak}-bit terms at width 5, {len(p.words)-2} chain lines, "
          f"{count.bit_length()}-bit answer")


if __name__ == "__main__":
    arithmetic()
    families()
    large()
