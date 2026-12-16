"""Exhaust the mixed case on pages 22–24. Python 3.10+, standard library.

Each array has three positions (the sides) and three entries per position
(the classes). The shared R values at position (k,l) are normalized up to
renaming its three symbols. Throughout, 2 represents -1 in F_3.
"""
from collections import Counter
from itertools import product

F = range(3)
SIGNS = (1, 2)
PATTERNS = ((0, 0, 0), (0, 1, 2), (0, 1, 1), (1, 0, 1), (1, 1, 0))
PAIRS = tuple(product(F, repeat=2))


def agrees_once(rows):
    """Two representatives of different classes have one equal side."""
    return all(sum(v[i] == v[j] for v in rows) == 1 for i, j in PAIRS if i < j)


def compatible(left, right):
    """The two representatives of one class differ at every position."""
    return agrees_once(left) and all(
        sum(p[i] == q[j] for p, q in zip(left, right)) == (i != j)
        for i, j in PAIRS
    )


def companions(rows):
    """Independently choose each of nine entries unequal to its partner."""
    for shifts in product(SIGNS, repeat=9):
        other = tuple(tuple((rows[i][j] + shifts[3*i+j]) % 3 for j in F) for i in F)
        if compatible(other, rows):
            yield other


def by_symbol(rows, s, offset):
    """Reindex classes x by c = s*x + offset."""
    return tuple(tuple(v[s*(c-offset) % 3] for c in F) for v in rows)


def on_diagonals(a):
    # First index k, second index l. The diagonal label is -k-l.
    return tuple(tuple(a[k][(-d-k) % 3] for k in F) for d in F)


def completions(r, options, s, t, z):
    """Build L in A and B. Check the two diagonal representatives."""
    left = [[by_symbol(v, 1, k) for v in options[row]] for k, row in enumerate(r)]
    right = [[by_symbol(v, s, t*(l+z)) for v in options[col]]
             for l, col in enumerate(zip(*r))]
    for a in product(*left):
        da = on_diagonals(a)
        if not all(map(agrees_once, da)):
            continue
        allowed = [[v for v in choices if all(v[k][c] != a[k][l][c] for k, c in PAIRS)]
                   for l, choices in enumerate(right)]
        for b in product(*allowed):
            db = on_diagonals(tuple(zip(*b)))
            if all(compatible(u, v) for u, v in zip(db, da)):
                yield a, b


def omissions(r, a, b, s, t, z):
    """H is the third side value after deleting the L,R pair."""
    ha = {(k, l, x): (-r[k][l][x] - a[k][l][(x+k) % 3]) % 3
          for k, l, x in product(F, repeat=3)}
    hb = {(k, l, x): (-r[k][l][x] - b[l][k][(s*x+t*(l+z)) % 3]) % 3
          for k, l, x in product(F, repeat=3)}
    return ha, hb


def fits(ha, hb, slope, j):
    """The six omitted triples on side j must be distinct Latin lines."""
    positions = [(k, (k-j) % 3) for k in F]
    lines = {tuple(ha[k, l, (k+i) % 3] for k, l in positions) for i in F}
    lines.update(tuple(hb[k, l, (slope*l+i) % 3] for k, l in positions) for i in F)
    return len(lines) == 6 and any(
        all((p*x + q*y + u) % 3 == w for x, y, w in lines)
        for p, q, u in product(SIGNS, SIGNS, F)
    )


def remaining(ha, hb, slope):
    """Try each choice of one H per square for one further spread."""
    return any(all(ha[k, l, (k+i) % 3] != hb[k, l, (slope*l+j) % 3]
                   for k, l in PAIRS) for i, j in PAIRS)


def check():
    options = {line: tuple(companions(line)) for line in product(PATTERNS, repeat=3)
               if agrees_once(line)}
    grids = [r for r in product(options, repeat=3) if all(map(agrees_once, zip(*r)))]
    counts = Counter()
    for r in grids:
        for s, t, z in product(SIGNS, SIGNS, F):
            for a, b in completions(r, options, s, t, z):
                counts[s, t, 'diagonals'] += 1
                ha, hb = omissions(r, a, b, s, t, z)
                if all(fits(ha, hb, s*t, j) for j in F):
                    counts[s, t, 'lines'] += 1
                    if remaining(ha, hb, s*t):
                        counts[s, t, 'spread'] += 1
    print('R grids', len(grids))
    print('s t diagonals lines spread')
    for s, t in product(SIGNS, repeat=2):
        print(s, t, *(counts[s, t, test] for test in ('diagonals', 'lines', 'spread')))
    if len(grids) != 18 or counts != Counter({
        (1, 1, 'diagonals'): 360, (1, 2, 'diagonals'): 144,
        (2, 2, 'diagonals'): 24, (2, 2, 'lines'): 6,
    }):
        raise ValueError("Mixed case counts changed")


if __name__ == '__main__':
    check()
