"""Factor the contact tests through a quotient on the actual crossing edges.

A column is a bit mask, and matrix-vector multiplication is XOR of
the indicated columns. Test the local dimension in addition to the
number of exceptional whole cycles. No basis exchange is required.
"""
from collections import Counter
from itertools import combinations

from jump_width_basis_replay import Basis, submasks
from jump_width_exceptions_replay import restricted
from jump_width_holes_replay import adjacency, bits, components, neighbourhood


def apply(columns, code):
    out = 0
    for i in bits(code):
        out ^= columns[i.bit_length()-1]
    return out


def coordinates(columns):
    """Pivot elimination retaining coordinates in the original columns."""
    pivots = {}

    def reduce(row):
        express = 0
        while row and row.bit_length() in pivots:
            pivot, word = pivots[row.bit_length()]
            row ^= pivot
            express ^= word
        return row, express

    for j, col in enumerate(columns):
        row, code = reduce(col)
        if row:
            pivots[row.bit_length()] = row, code ^ (1 << j)
    return len(pivots), reduce


def check(base, u, s, a, bad, stats):
    cut = 0
    for v in bits(a):
        cut ^= base.incident[v]
    contact = a & neighbourhood(base.adj, s)
    hit = [next(bits(cut & base.incident[v] & sum_edges(base, s))) for v in bits(contact)]
    # The chosen cycles need not remain independent on the crossing coordinates.
    good, extra = [], []
    region = 0
    watch = sum_edges(base, s | neighbourhood(base.adj, u))
    for idx, row in base.cycles.items():
        if idx & bad:
            extra.append(row & cut)
        else:
            good.append(row & cut)
            if row & watch:
                region |= row

    rank, _ = coordinates(good)
    total, _ = coordinates(good + extra)
    local = total-rank
    assert 0 <= local <= bad.bit_count()
    reference = hit[0]
    # Select a quotient basis, then add one reference column.
    keep = good.copy()
    for vector in extra:
        if coordinates(keep)[1](vector)[0]:
            keep.append(vector)
    assert len(keep) == len(good) + local
    other = keep[len(good):] + [reference]
    matrix = good + other
    _, solve = coordinates(matrix)
    rows = []
    blocks = []
    for comp in components(restricted(base, region, a), a):
        if comp & contact:
            blocks.append(comp & contact)
            rows.append(sum_edges(base, comp) & cut)

    def test(word):
        return sum(((word & mask).bit_count() % 2) << i for i, mask in enumerate(rows))

    assert not any(test(m) for m in good)
    reduced = [test(r) for r in other]
    evaluations = set()
    for vertex, h in zip(bits(contact), hit):
        rest, code = solve(h)
        assert not rest and h == apply(matrix, code)
        value = apply(reduced, code >> len(good))
        assert value == test(h) == 1 << next(i for i, comp in enumerate(blocks) if vertex & comp)
        evaluations.add(value)
    assert len(evaluations) == len(rows) <= local+1
    stats['factorizations'] += 1
    stats['unit traces'] += len(hit)
    stats['local saving'] += local < bad.bit_count()
    stats['tight'] += len(rows) == local+1
    stats['nontrivial tight'] += local > 0 and len(rows) == local+1


def sum_edges(base, vertices):
    out = 0
    for v in bits(vertices):
        out |= base.incident[v]
    return out


def main():
    stats = Counter()
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            base = Basis(adjacency(n, [p for j, p in enumerate(pairs) if code >> j & 1]))
            for u in submasks(base.whole):
                for s in submasks(u):
                    if not s:
                        continue
                    full = [a for a in components(base.adj, u ^ s)
                            if neighbourhood(base.adj, a) & u == s]
                    if len(full) >= 2:
                        for a in full:
                            for bad in submasks(sum(base.cycles)):
                                check(base, u, s, a, bad, stats)
    assert stats['nontrivial tight'] and stats['local saving']
    print('all graphs through five, all prefixes and exceptional subfamilies',
          dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
