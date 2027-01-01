"""Test the chain guard and shared collision sums. Run with python3 -B.

Compare the local guard with all triples on small list systems, including
loops. Check admitted tapes by permutation enumeration, packed replay and
a separate binomial oracle for the increasing tournament.
"""
from collections import Counter
from math import comb, factorial
from random import Random

from check_bias_readback import adc
from check_cut_guard import guard, replay
from check_cut_quotient import reference, reverse
from check_cut_synth import add, gather, mul, sample


def accepts(adj, stats=None):
    """Run the whole inspection even on rejection, retaining the last carry."""
    width = len(adj).bit_length()
    base = 1 << width
    columns = overflow = 0
    degrees = []
    for row in adj:
        d = 0
        for _ in row:
            d, cells = adc(width, d, 0, 1)
            columns += cells
        assert d == len(row)
        degrees.append(d)
    ok = True
    for x, row in enumerate(adj):
        ok &= x not in row
        if not row:
            continue
        y, *tail = row
        for a in reversed(tail):
            word, cells = adc(width, degrees[y], base-1-degrees[a], 1)
            columns += cells
            if word < base:
                y = a
        assert degrees[y] == max(degrees[a] for a in row)
        required, cells = adc(width, degrees[y], 0, 1)
        overflow += required >= base
        columns += cells
        ok &= degrees[x] == required
        for a in row:
            ok &= a == y or a in adj[y]
    assert columns == 2*sum(degrees)*width
    if stats is not None:
        stats.update(columns=columns, carries=overflow, zero_width=width == 0)
    return ok


def law(adj):
    return all(x not in row and all(y in row for a in row for y in adj[a])
               and all(a == y or y in adj[a] or a in adj[y] for a in row for y in row)
               for x, row in enumerate(adj))


def cases():
    census = Counter()
    for n in range(5):
        for mask in range(1 << (n*n)):
            adj = [{y: None for y in range(n) if mask >> (x*n+y) & 1} for x in range(n)]
            ok = accepts(adj, census)
            assert ok == law(adj)
            census.update(tested=1, accepted=ok, loops=any(i in row for i, row in enumerate(adj)))
            if ok:
                yield [list(row) for row in adj], 1
    print("All binary relations through order four", dict(census))
    # Each nonempty path points toward a root. Include a fork and multiple components.
    for parents in ((1, 2, 3, 4, None), (2, 2, 3, 4, 5, None),
                    (None, 4, 1, 2, 0, 2, None), (3, 3, 3, 4, 5, 6, None),
                    (1, 2, 3, 4, 5, 6, None)):
        raw = []
        for y in parents:
            row = []
            while y is not None:
                row.append(y)
                y = parents[y]
            raw.append(row)
        for p in range(1, 5):
            yield raw, p


def heads(rows):
    """Preorder. Child b starts at one plus b times the common subtree size."""
    if not rows:
        return []
    z, *tail = rows
    result = [z]+heads(tail)
    for i, row in enumerate(tail):
        merged = tail[:]
        merged[i] = [mul(u, v) for u, v in zip(z, row, strict=True)]
        result.extend(heads(merged))
    return result


def compile_chain(raw, p, stats):
    adj = [dict.fromkeys(row) for row in raw]
    assert p > 0 and accepts(adj)
    n, e, f = len(raw), sum(map(len, raw)), sum(map(len, adj))
    s = (2+p)*n
    units, sizes = [0], [1]
    for j in range(p):
        units.append(1+(j+1)*units[-1])
        sizes.append(7+sizes[-1]+1 + (1+j*(sizes[-1]+1)+2)+1)
    pool = heads([[('leaf', (2+i)*n+x) for x in range(n)] for i in range(p)])
    assert len(pool) == units[p]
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

    def slot(side, i, x):
        return s+1+(side*units[p]+i)*n+x

    for side in (0, 1):
        for i, z in enumerate(pool):
            for x, row in enumerate(adj):
                images = [x, *row] if side else list(row)
                emit(gather([z[a] for a in images]), slot(side, i, x))
    prelude = len(code)
    assert prelude <= units[p]*(2*n+(2*f+n)*3*p)

    def inject(x, y, j, i):
        if not j:
            return 'const', 1
        assert i < units[p]
        lo, hi = ('leaf', slot(0, i, x)), ('leaf', slot(1, i, y))
        free = mul(add(lo, mul(hi, ('const', -1))), inject(x, y, j-1, i+1))
        bad = [inject(x, y, j-1, i+1+b*units[j-1]) for b in range(1, j)]
        return add(free, mul(gather(bad), ('const', -1)))

    top = s+1+2*units[p]*n
    body = []
    for x, row in enumerate(adj):
        body.append(gather([mul(mul(('leaf', x), ('leaf', n+y)), inject(x, y, p, 0))
                            for y in row]))
    emit(gather(body), top)
    k = len(code)
    assert k == prelude+1+2*n+f*(sizes[p]+7)
    code.extend([('const', s, 1, None), ('mul', s, s, top)])
    assert all(s <= j <= s+k and (op == 'const' or 0 <= u <= s+k and 0 <= v <= s+k)
               for op, j, u, v in code)
    stats.update(programs=1, repeated=f < e, gates=len(code), prelude=prelude, arcs=f,
                 auxiliary=2*units[p]*n)
    return code, k


def tournament():
    n, p, stats = 42, 3, Counter()
    raw = [list(range(x+1, n)) for x in range(n)]
    cap = comb(n, 2)+n+1
    H, over = guard(raw, cap, Counter())
    Hplus, again = guard([[x]+row for x, row in enumerate(raw)], cap, Counter())
    assert over and again and H == comb(n, 3) and Hplus == comb(n+2, 3)
    code, k = compile_chain(raw, p, stats)
    # Every (p+2)-set can be used in p! ways, with extrema as endpoints.
    start = [comb(n-1-x, p+1)*factorial(p) for x in range(n)]
    end = start[::-1]
    middle = [(comb(n-1, p+1)-comb(x, p+1)-comb(n-1-x, p+1))*factorial(p-1)
              for x in range(n)]
    total = comb(n, p+2)*factorial(p)
    assert reverse(code, k, [1]*(n*(p+2))) == (total, start+end+middle*p)
    print("Increasing tournament", dict(stats, n=n, quota=cap, original=H, completed=Hplus,
                                        total=total, pins=n*(p+2)))


def exception():
    """One reverse arc preserves rank one and defeats all three guards."""
    stats = Counter()
    for c in (1, 2, 4, 8):
        m = 13*c+1
        n = 3*m
        raw = [list(range(x+1, n)) for x in range(n)]
        raw[2].append(0)
        cap = c*(sum(map(len, raw))+n+1)
        assert not accepts(list(map(set, raw)))
        H, over = guard(raw, cap, stats)
        Hplus, again = guard([[x]+row for x, row in enumerate(raw)], cap, stats)
        # The new arc can occur first or last in a walk, never twice.
        assert H == comb(n, 3)+2+(n-1) and Hplus == comb(n+2, 3)+3+n
        assert over and again and cap < m**3 <= min(H, Hplus)
        stats['hosts'] += 1
        stats['largest_order'] = max(n, stats['largest_order'])
    print("Single reverse arc", dict(stats))


def main():
    rng, stats, banks = Random(18296), Counter(), Counter()
    for original, p in cases():
        raw = []
        for row in original:
            xs = row+rng.choices(row, k=2) if row else []
            rng.shuffle(xs)
            raw.append(xs)
        n = len(raw)
        code, k = compile_chain(raw, p, stats)
        signed = [[rng.randint(-2, 2) for _ in raw] for _ in range(2+p)]
        alternating = [[1]*n, [(-1)**i for i in range(n)]]+[[1]*n]*p
        for rows in (signed, alternating):
            x = sum(rows, [])
            total, grad, pins = reference(raw, rows, stats)
            assert reverse(code, k, x) == (total, grad)
            assert [a*g for a, g in zip(x, grad, strict=True)] == pins
            stats['zero_nonzero_partial'] += sum(not a and g != 0 for a, g in zip(x, grad, strict=True))
            for q in (2, 3, 17):
                assert sample(code, k, q, x) == (total % q, tuple(g % q for g in grad))
                stats['residues'] += 1
        if n == 0 or (n in (5, 6) and p == 3):
            replay(raw, p, code, k, rng, banks)
            banks['hosts'] += 1
    assert all(stats[key] for key in ('repeated', 'negative', 'cancelled', 'zero_nonzero_partial'))
    assert banks['pins'] == banks['queries'] and banks['negative'] > 0
    print("Chain programs against permutations", dict(stats))
    print("Packed source through signed queries", dict(banks))
    tournament()
    exception()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
