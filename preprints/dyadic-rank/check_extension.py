"""Check the dyadic path bound on raw symmetric lists. Run with python3 -B."""
from collections import Counter, defaultdict
from itertools import combinations
from random import Random

from check_rank_scale import scale
from check_shores import rank
from check_tickets import panel


def vc_one(family, target):
    return all(len({(x in row, y in row) for row in family}) < 4
               for x, y in combinations(target, 2))


def check(raw, order, stats):
    n = len(raw)
    assert sorted(order) == list(range(n))
    full = list(map(frozenset, raw))
    assert all(x not in row and all(x in full[y] for y in row)
               for x, row in enumerate(full))
    maxima = Counter()

    def visit(vs, height):
        assert len(vs) <= 2**height
        seen = {a: set() for a in vs}
        if height:
            mid = len(vs)//2
            left, right = vs[:mid], vs[mid:]
            for src in (left, right):
                seen.update(visit(src, height-1))
            for src, dst in [(left, right), (right, left)]:
                groups = defaultdict(set)
                for x in src:
                    groups[full[x].intersection(dst)].add(full[x])
                r = rank([full[x] for x in src], dst)
                q = len(groups)
                c = max((len(g) for t, g in groups.items() if t), default=0)
                cover = []
                for row in groups:
                    for piece in cover:
                        if vc_one(piece+[row], dst):
                            piece.append(row)
                            break
                    else:
                        cover.append([row])
                assert all(vc_one(piece, dst) and len(piece) <= r+1 for piece in cover)
                assert q <= min(2**r, len(cover)*(r+1))
                stats.update(cuts=1, blank_larger=len(groups.get(frozenset(), ())) > c,
                             multi_piece=len(cover) > 1, multiple_extensions=c > 1)
                for name, value in dict(rank=r, width=q, copies=c, cover=len(cover)).items():
                    maxima[name] = max(maxima[name], value)
                for a in dst:
                    across = {row for t, group in groups.items() if a in t for row in group}
                    assert len(across) <= q*c
                    assert across == {full[x] for x in src if a in full[x]}
                    seen[a].update(across)
                    stats['across'] += 1
        for a in vs:
            assert seen[a] == {full[x] for x in vs if a in full[x]}
            assert len(seen[a]) <= height*maxima['width']*maxima['copies']
            stats['nodes_with_middle'] += 1
        return seen

    h = (max(n, 1)-1).bit_length()
    incident = visit(order, h)
    _, _, left, right = panel(raw, True)
    issues = d = 0
    for a, row in enumerate(full):
        k = len({left[x] for x in row})
        assert k == len({right[y] for y in row}) <= len(incident[a])
        issues += k*k+2*k*len(row)
        d = max(d, k)
    e = sum(map(len, raw))
    r, q, c, m = (maxima[key] for key in ('rank', 'width', 'copies', 'cover'))
    assert issues <= 3*e*d and d <= h*q*c <= h*2**r*c
    r = max(1, r)
    for p in (3, 4, 7):
        quota = e*r+(n+1)*scale(r, p)
        assert n+1+e+issues <= (1+6*h*m*c)*quota
    stats.update(orders=1, vc_one=m <= 1, one_copy=c <= 1, repeated=e > sum(map(len, full)))
    return maxima


def examples():
    stats = Counter()
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            raw = [[] for _ in range(n)]
            for i, (x, y) in enumerate(pairs):
                if mask >> i & 1:
                    raw[x].extend([y, y])
                    raw[y].append(x)
            check(raw, list(range(n)), stats)
            stats['exhaustive'] += 1
    rng = Random(18286)
    for n in (6, 7, 8, 9, 12, 15, 16, 17, 24, 32):
        for prob in (0.1, 0.5, 0.9, 1.0):
            raw = [[] for _ in range(n)]
            for x, y in combinations(range(n), 2):
                if rng.random() < prob:
                    raw[x].append(y)
                    raw[y].append(x)
            order = list(range(n))
            rng.shuffle(order)
            check(raw, order, stats)
    for power in range(1, 7):
        t = 2**power
        raw = [[] for _ in range(2*t)]
        for i in range(t):
            for j in range(i, t):
                raw[2*i].append(2*j+1)
                raw[2*j+1].append(2*i)
        maxima = check(raw, list(range(2*t)), stats)
        assert maxima == dict(rank=1, width=2, copies=t//2, cover=1)
        stats['stairs'] += 1
    assert stats['blank_larger'] and stats['multi_piece'] and stats['multiple_extensions']
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print('sibling traces', dict(examples()))
