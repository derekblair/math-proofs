"""Cold semantic replay for the fixed-exterior-order fiber, #262 section 1."""
from collections import Counter, defaultdict
from itertools import combinations, permutations


def generate_posets(n, p=()):
    j = len(p)
    if j == n:
        yield p
        return
    for s in range(1 << j):
        if all(not (s >> t & 1) or not (p[t] & ~s) for t in range(j)):
            yield from generate_posets(n, p + (s,))


def literal_legal(word, pre):
    seen = 0
    for v in word:
        if pre[v] & ~seen:
            return False
        seen |= 1 << v
    return True


def local_words(pre, m, typ):
    """Topological enumeration for induced A plus an ordered chain of typ."""
    mask = (1 << m) - 1
    def walk(left, b, w):
        if left == mask and b == len(typ):
            yield w
            return
        for v in range(m):
            if not left >> v & 1 and not (pre[v] & ~left):
                yield from walk(left | 1 << v, b, w + (v,))
        if b < len(typ):
            v = typ[b]
            if not (pre[v] & mask & ~left):
                yield from walk(left, b + 1, w + (v,))
    return walk(0, 0, ())


def degree(pre):
    n = len(pre)
    return max((sum(not ((pre[max(i,j)] >> min(i,j)) & 1)
                    for j in range(n) if i != j) for i in range(n)), default=0)


def trial(pre, cuts, full, stats, forced_degree=None):
    n = len(pre)
    D = degree(pre) if forced_degree is None else forced_degree
    for m in cuts:
        stats["cuts"] += 1
        tails = defaultdict(set)
        for w in full:
            tails[tuple(v for v in w if v >= m)].add(w)
        s = min(D, n - m)
        buckets = defaultdict(list)
        for b in tails:
            buckets[b[:s]].append(b)
        total, rev = 0, Counter()
        expected = Counter()
        marks = tuple(combinations(range(m), 2))
        for w in full:
            where = {v: i for i, v in enumerate(w)}
            for i, j in marks:
                expected[i,j] += where[j] < where[i]
        for r, betas in buckets.items():
            words = set(local_words(pre, m, r))
            stats["types"] += 1
            stats["short_words"] += len(words)
            total += len(betas) * len(words)
            for b in betas:
                stats["fibers"] += 1
                assert {w + b[s:] for w in words} == tails[b], (pre,m,b)
                for w in tails[b]:
                    u = w[:len(w)-len(b[s:])]
                    assert u in words
                    assert tuple(v for v in u if v < m) == tuple(v for v in w if v < m)
                    stats["bijection_checks"] += 1
            for w in words:
                where = {v: i for i, v in enumerate(w)}
                for i, j in marks:
                    rev[i,j] += len(betas) * (where[j] < where[i])
        assert total == len(full) and rev == expected, (pre,m)
        stats["pair_count_checks"] += len(marks)


def main():
    stats = Counter()
    for n in range(7):
        words = tuple(permutations(range(n)))
        for pre in generate_posets(n):
            full = [w for w in words if literal_legal(w, pre)]
            stats["posets"] += 1
            trial(pre, range(n+1), full, stats)
    try:
        trial((0,0), [1], [(0,1),(1,0)], Counter(), forced_degree=0)
    except AssertionError:
        stats["bad_cap_controls_rejected"] += 1
    else:
        raise AssertionError("the deliberately undersized exterior cap passed")
    print(dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
