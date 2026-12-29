"""Check fixed-arity reuse on the doubled host with python3 -B.

The supplied independent-role program deliberately overwrites an input and
uses initially zero scratch. The checks cover unscaled derivatives at
zero inputs. They make no speed claim for the pair enumeration fixture.
"""
from collections import Counter
from itertools import permutations
from math import factorial, prod
from random import Random

from check_cut_build import Tape
from check_cut_pivot import cuts, depth, rank
from check_cut_quotient import reference
from check_rank_scale import scale


def padded(raw, order, p, stats):
    n, e = len(raw), sum(map(len, raw))
    assert p >= 3 and sorted(order) == list(range(n))
    assert all(x not in row for x, row in enumerate(raw))
    anchor = n+order[n//2] if n else None
    ext = [[anchor]+row for row in raw]
    ext.extend(list(range(n)) if n+i == anchor else [] for i in range(n))
    seq = order+[n+i for i in order]
    assert len(ext) == 2*n and sum(map(len, ext)) == e+2*n
    assert all(x not in row for x, row in enumerate(ext))
    assert [row[1:] for row in ext[:n]] == raw

    def ranks(rows, vs):
        return [rank([rows[x] for x in s], t) for s, t in cuts(vs, depth(len(vs)))]

    old, new = ranks(raw, order), ranks(ext, seq)
    if n:
        assert depth(2*n) == depth(n)+1
        assert new == [1, 1]+old+[0]*len(old)
    r = max([1]+old)
    assert max(new, default=0) <= r
    for bound in (r, r+1, r*17):
        t = scale(bound, p)
        assert (e+2*n)*bound+(2*n+1)*t <= 4*(e*bound+(n+1)*t)
    stats.update(hosts=1, directed_cuts=len(new), repeated=e > sum(len(set(s)) for s in raw),
                 growing_rank=r > 1, shuffled=order != sorted(order))
    return ext, anchor


def independent(ext, p):
    """One numbered tape per host and arity, before any collision decisions."""
    m = len(ext)
    s = (p+2)*m
    code = Tape()
    if not m:
        code.put(0, s, 0)
        return code
    code.put(1, s+2, 0)  # Save the first endpoint in a zero register.
    for x, y in permutations(range(m), 2):
        mid = sorted(a for a in set(ext[x]) if y in ext[a])
        if not mid:
            continue
        code.put(0, s+1, 1)
        code.put(2, s+1, x if x else s+2)
        code.put(2, s+1, m+y)
        for i in range(2, p+2):
            code.put(0, 0, 0)  # Use input zero as scratch.
            for a in mid:
                code.put(1, 0, i*m+a)
            code.put(2, s+1, 0)
        code.put(1, s, s+1)
    return code


def leaves(rows, done=(), sign=1):
    if not rows:
        yield sign, done
        return
    head, *tail = rows
    yield from leaves(tail, done+(head,), sign)
    for i, group in enumerate(tail):
        yield from leaves(tail[:i]+[head+group]+tail[i+1:], done, -sign)


def wrap(n, p, anchor, code, calls):
    """Reset a private file at every call, leaving the source rows intact."""
    out = Tape()
    base = (p+2)*n
    off, s = base+1, 2*base
    scratch = max(code.dst)-s+1
    out.put(0, base, 0)
    for sign, groups in calls:
        before = len(out.ops)
        assert len(groups) <= p
        rows = ((0,), (1,))+groups
        for i in range(p+2):
            for a in range(2*n):
                j = off+i*2*n+a
                if i < len(rows) and a < n:
                    out.put(0, j, 1)
                    for role in rows[i]:
                        out.put(2, j, role*n+a)
                else:
                    out.put(0, j, int(i >= len(rows) and a == anchor))
        for j in range(s, s+scratch):
            out.put(0, off+j, 0)
        for op, j, a in zip(code.ops, code.dst, code.src, strict=True):
            out.put(op, off+j, a+off if op else a)
        if sign < 0:
            out.put(0, off+s+1, -1)
            out.put(2, off+s, off+s+1)
        out.put(1, base, off+s)
        load = s+n*sum(map(len, rows))
        assert len(out.ops)-before == load+scratch+len(code.ops)+1+2*(sign < 0)
    assert min(out.dst) >= base and max(out.dst) < base+len(out.ops)
    return out


def direct(raw, weights, groups):
    """Evaluate a short leaf on the original graph. Differentiate by omission."""
    n = len(raw)
    total, grad = 0, [0]*(n*len(weights))
    for x, y in permutations(range(n), 2):
        mid = [a for a in range(n) if a in raw[x] and y in raw[a]]
        terms = [weights[0][x], weights[1][y]]
        for group in groups:
            terms.append(sum(prod(weights[i][a] for i in group) for a in mid))
        total += prod(terms)
        grad[x] += prod(terms[1:])
        grad[n+y] += terms[0]*prod(terms[2:])
        for j, group in enumerate(groups, 2):
            rest = prod(terms[:j]+terms[j+1:])
            for i in group:
                for a in mid:
                    grad[n*i+a] += rest*prod(weights[k][a] for k in group if i != k)
    return total, grad


def check(raw, p, rng, stats):
    n = len(raw)
    ext, anchor = padded(raw, rng.sample(range(n), n), p, stats)
    code = independent(ext, p)
    roles = [(i,) for i in range(2, p+2)]
    trials = ([[1]*n for _ in range(p+2)],
              [[rng.randint(-2, 2) for _ in raw] for _ in range(p+2)])

    def compare(calls, groups=None):
        tape = wrap(n, p, anchor, code, calls)
        for weights in trials:
            inputs = sum(weights, [])
            if groups is None:
                value, grad, _ = reference(raw, weights, stats)
            else:
                value, grad = direct(raw, weights, groups)
            for q in (2, 17):
                actual, partials = tape.run(inputs, q)
                assert actual == value % q and partials == [g % q for g in grad]
                stats.update(sweeps=1, derivatives=len(grad), live_at_zero=sum(
                    z == 0 and g != 0 for z, g in zip(inputs, partials, strict=True)))
                if actual and groups is None:
                    stats[f'nonzero_injective_{p}'] += 1
                if actual and groups is not None and len(groups) == p-1:
                    stats[f'nonzero_short_{p}'] += 1

    if p <= 5:
        calls = list(leaves(roles))
        assert len(calls) == factorial(p)
        compare(calls)
        stats.update(full=1, calls=len(calls))
    # Include zero survivors as a boundary test, then one representative
    # of each length. Large arities never enumerate the collision tree.
    for j in range(p+1):
        groups = (tuple(range(2, p-j+3)),)+tuple(roles[p-j+1:]) if j else ()
        assert len(groups) == j
        compare([(1, groups)], groups)
        stats['single_leaves'] += 1


def main():
    rng, stats = Random(18298), Counter()
    for n in range(4):
        arcs = list(permutations(range(n), 2))
        for mask in range(1 << len(arcs)):
            raw = [[y for i, (a, y) in enumerate(arcs) if a == x and mask >> i & 1]
                   for x in range(n)]
            check(raw, 3, rng, stats)
    for p in (3, 4, 5, 12, 16):
        n = p+2
        raw = [[y for y in range(n) if x != y] for x in range(n)]
        raw[0] += [1, 1]
        check(raw, p, rng, stats)
        assert stats[f'nonzero_short_{p}']
        if p <= 5:
            assert stats[f'nonzero_injective_{p}']
    for n in (5, 7, 8, 9):
        raw = [[y for y in range(n) if x != y and rng.randrange(3)] for x in range(n)]
        check(raw, 3, rng, stats)
        if n == 9:
            for p in (12, 16):
                check(raw, p, rng, stats)
    assert all(stats[k] for k in ('repeated', 'growing_rank', 'shuffled', 'live_at_zero'))
    print('Doubled hosts and private files', dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
