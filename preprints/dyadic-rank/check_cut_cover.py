"""Check the all-loops quotient against loopless injections with python3 -B.

A direct arc forces the common set to contain both endpoint classes.
Without the arc, all three sets are disjoint. Test both local rules and
the emitted tape, including every unscaled partial derivative at zeros.
"""
from collections import Counter
from itertools import permutations
from math import perm
from random import Random

from check_cut_guard import guard
from check_cut_quotient import classes, reference, reverse
from check_cut_synth import factor, gather, inject, mul, sample


def compile_cover(raw, p, stats):
    n, s = len(raw), len(raw)*(2+p)
    rows = [dict.fromkeys([i]+row) for i, row in enumerate(raw)]
    cols = [[] for _ in rows]
    for i, row in enumerate(rows):
        assert i not in raw[i]
        for a in row:
            cols[a].append(i)
    left, us = classes(rows)
    right, vs = classes(cols)
    dst = [[y for y in row if vs[y]] for row in rows]
    code = []

    def emit(expr, j):
        op, u, *v = expr
        if op == 'const':
            code.append((op, j, u, None))
        elif op == 'leaf':
            code.extend([('const', j, 1, None), ('mul', j, j, u)])
        else:
            emit(u, j)
            emit(v[0], j+1)
            code.append((op, j, j, j+1))

    for side, groups in enumerate((us, vs)):
        for i, group in enumerate(groups):
            emit(gather([('leaf', side*n+x) for x in group]), s+1+side*n+i)
    assert len(code) == 8*n
    terms, count = [], 0
    for i in left:
        buckets = {}
        for a in rows[i]:
            for j in dst[a]:
                buckets.setdefault(j, []).append(a)
                count += 1
        for j, images in buckets.items():
            L, R, A = set(us[i]), set(vs[j]), set(images)
            assert len(images) == len(A) and A == set(rows[i]).intersection(cols[j])
            middle = [[('leaf', (2+h)*n+a) for a in images] for h in range(p)]
            indices = range(len(images))
            if j in rows[i]:
                assert L | R <= A
                masks = [[('leaf', side*n+a) if a in block else ('const', 0)
                          for a in images] for side, block in enumerate((L, R))]
                terms.append(inject(indices, masks+middle))
                stats.update(direct=1, overlap=bool(L & R), strict_mask=L != A or R != A)
            else:
                assert not (L & R or L & A or R & A)
                xy = mul(('leaf', s+1+i), ('leaf', s+1+n+j))
                terms.append(mul(xy, inject(indices, middle)))
                stats.update(indirect=1, enough=len(images) >= p)
    assert count == guard(rows, count, Counter())[0]
    top = s+2*n+1
    emit(gather(terms), top)
    k = len(code)
    code.extend([('const', s, 1, None), ('mul', s, s, top)])
    assert all(s <= j <= s+k and (op == 'const' or
               (0 <= u <= s+k and 0 <= v <= s+k)) for op, j, u, v in code)
    assert len(code) <= 8*n+3+2*count*((factor(p, 2)+7)+(factor(p+2, 2)+7))
    stats.update(programs=1, gates=len(code), visits=count, asymmetric=left != right,
                 repeated=any(len(set(r)) < len(r) for r in raw))
    return code, k, count


def blocks(sizes, arcs=()):
    labels = [i for i, size in enumerate(sizes) for _ in range(size)]
    return [[y for y, j in enumerate(labels) if x != y and (i == j or (i, j) in arcs)]
            for x, i in enumerate(labels)]


def cases():
    for n in range(4):
        edges = list(permutations(range(n), 2))
        for mask in range(1 << len(edges)):
            yield [[y for b, (i, y) in enumerate(edges) if i == x and mask >> b & 1]
                   for x in range(n)], 1
    for p in (2, 3):
        yield blocks([6]), p
        yield blocks([5, 2]), p
        yield blocks([2, 3, 2], {(0, 1), (1, 0), (2, 1)}), p
        yield blocks([2, 3, 2], {(0, 1), (1, 2)}), p
        yield blocks([2, 2, 2], {(0, 1), (1, 2), (2, 0)}), p


def main():
    rng, stats = Random(951823), Counter()
    for raw, p in cases():
        n = len(raw)
        for row in raw:
            if row:
                row.extend(rng.choices(row, k=2))
                rng.shuffle(row)
        code, k, _ = compile_cover(raw, p, stats)
        signed = [[rng.randint(-2, 2) for _ in raw] for _ in range(2+p)]
        alternating = [[1]*n, [(-1)**i for i in range(n)]]+[[1]*n]*p
        for weights in (signed, alternating):
            x = sum(weights, [])
            total, grad, pins = reference(raw, weights, stats)
            assert reverse(code, k, x) == (total, grad)
            assert [a*g for a, g in zip(x, grad, strict=True)] == pins
            stats["zero_nonzero_partial"] += sum(
                not a and g != 0 for a, g in zip(x, grad, strict=True))
            for q in (2, 5):
                assert sample(code, k, q, x) == (total % q, tuple(g % q for g in grad))
                stats["residues"] += 1
    assert all(stats[k] for k in ("strict_mask", "overlap", "enough", "negative",
                                    "asymmetric", "cancelled", "zero_nonzero_partial"))
    print("Loop completion against permutations", dict(stats))

    for sizes in ([64], [1, 3, 5, 9, 14, 32]):
        raw, p = blocks(sizes), 3
        n = len(raw)
        old = guard(raw, 0, Counter())[0]
        code, k, H = compile_cover(raw, p, Counter())
        pins = [perm(m-1, p+1) for m in sizes for _ in range(m)]
        assert H == n and old == sum(m*(m-1)**2 for m in sizes)
        assert reverse(code, k, [1]*(n*(p+2))) == (sum(pins), pins*(p+2))
        print("Clique orders, original and completed expansion, gates, total",
              (sizes, old, H, len(code), sum(pins)))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
