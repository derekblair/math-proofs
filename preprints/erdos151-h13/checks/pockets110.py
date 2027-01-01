"""Exact weight checks for the two short layouts. No solver is needed."""
from ast import literal_eval
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from color102 import rows
from short_pockets import maximal_rows, triangle_free


ROOT = Path(__file__).resolve().parents[3] / 'lean' / 'MathProofs' / 'Erdos151'


def literal(tranche, name):
    text = (ROOT / f'RamseyContact{tranche}.lean').read_text()
    _, suffix = text.split(f'def {name} : List ')
    return literal_eval((suffix.split(':=', 1)[1].split(']', 1)[0] + ']').strip())


def independent(g, chosen=0, pool=(1 << 26) - 1):
    """All independent sets, choosing the lowest available index first."""
    yield chosen
    while pool:
        low = pool & -pool
        pool ^= low
        yield from independent(g, chosen | low, pool & ~g[low.bit_length() - 1])


def price(x, weights):
    return sum(w for mask, w in weights if not x & mask)


def passes(ts, weights, bound):
    return (sum(w for _, w in weights) < 7 * bound and
            all(w >= 0 and (a, 7) in ts for a, w in weights) and
            all(price(x, weights) >= bound for x, _ in ts))


def replay(name, bound, expected):
    g = literal(109, name)
    ts = literal(110, name + 'Rows')
    ps = literal(110, name + 'Weights')
    assert len(g) == 26 and all(0 <= m < (1 << 26) and not m >> i & 1
                                for i, m in enumerate(g))
    assert all((x >> j & 1) == (y >> i & 1)
               for i, x in enumerate(g) for j, y in enumerate(g))
    assert sum(map(int.bit_count, g)) == 158 and triangle_free(g)
    assert ts == rows(g) == sorted((x, x.bit_count()) for x in maximal_rows(g))
    assert len(dict(ps)) == len(ps) and all(w > 0 for _, w in ps)
    assert passes(ts, ps, bound)

    # Also check every subrow directly, independently of maximality.
    sets = list(independent(g))
    assert max(map(int.bit_count, sets)) == 7
    assert {x for x in sets if x.bit_count() == 7} == {x for x, s in ts if s == 7}
    assert min(price(x, ps) for x in sets) == min(price(x, ps) for x, _ in ts) == bound
    tight = sum(price(x, ps) == bound for x, _ in ts)
    stats = len(ts), len(ps), sum(w for _, w in ps), bound, 7 * bound
    assert stats == expected

    # Reject an invalid mask, a weak margin, and an inflated minimum.
    assert not passes(ts, [(0, ps[0][1])] + ps[1:], bound)
    assert not passes(ts, ps, bound - 1)
    assert not passes(ts, ps, bound + 1)
    print(name, *stats, tight, len(sets))


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 1:
        raise SystemExit('usage: python3 -IB pockets110.py')
    print('layout rows weights total minimum seven-times-minimum tight all-independent')
    replay('first', 17, (546, 23, 118, 17, 119))
    replay('second', 8, (544, 19, 55, 8, 56))
