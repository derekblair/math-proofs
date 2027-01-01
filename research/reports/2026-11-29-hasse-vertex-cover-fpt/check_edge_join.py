"""Price each one-edge batch directly from polynomial minors and submitted slices.

Expand the last column, with the constant column last for augmented
minors. Only after the signed multiplicities are fixed do we compare
the encoded jobs. Read the saved clocks last. This checks how the
counts enter the predictions. It does not recompute the slice amounts.
"""
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import combinations
import json

from check_edge_bounds import baselines
from check_edge_certificates import compare, ordered, read
from check_edge_inspections import BASE, affine, bit_sum, cost, table, visits
from check_edge_scalar import differences
from check_edge_tails import END, HERE, N, decode, dyadic, normalized, shift
from check_grid import valuation_sum
from check_grid_growth import fixed
from check_grid_setup import dimensions
from check_interpolation import at, entries, extend


def negate(p):
    return tuple(-c for c in p)


def signed_visits():
    """Generate each orientation from a sorted row subset, before grouping."""
    d, power = entries(2)
    rows = range(len(d))
    columns = range(len(d[0])-1)

    @cache
    def minor(qs, ps):
        if not ps:
            return (1,)
        last = ps[-1]
        result = [0]*(len(ps)+1)
        for i, q in enumerate(qs):
            sign = (-1)**(i+len(ps)-1)
            extend(minor(qs[:i]+qs[i+1:], ps[:-1]), sign*d[q][last], sign*power[q][last], result)
        return tuple(result)

    for n in range(len(rows)+1):
        for ps in combinations(columns, n):
            if n:
                for qs in combinations(rows, n):
                    yield qs, ps, minor(qs, ps)
            for qs in combinations(rows, n+1):
                # Expanding the last (constant) column gives the sorted
                # determinant. Moving row i to the end changes n-i signs.
                terms = [minor(qs[:i]+qs[i+1:], ps) for i in range(n+1)]
                p = tuple(sum((-1)**(n-i)*c for i, c in enumerate(coeffs))
                          for coeffs in zip(*terms, strict=True))
                for i in range(n+1):
                    oriented = qs[:i]+qs[i+1:]+(qs[i],)
                    yield oriented, ps+(None,), p if (n-i)%2 == 0 else negate(p)
    minor.cache_clear()


def signed_rows():
    """Check each ordered minor against its encoded first-row expansion."""
    codes = {}
    for qs, ps, x in visits(BASE):
        assert (qs, ps) not in codes
        codes[qs, ps] = x
    batches = [Counter() for _ in range(256)]
    for qs, ps, p in signed_visits():
        x = codes.pop((qs, ps), None)
        assert x == at(p, BASE) and decode(x) == p
        batch = sum(1 << j for j in ps if j is not None)//4
        batches[batch][p] += 1
    assert not codes
    return batches


def mask_batches():
    """Consume the last-column expansions in batchCodes order, without sorting."""
    codes = {}
    for qs, ps, p in signed_visits():
        assert (qs, ps) not in codes
        codes[qs, ps] = at(p, BASE)

    def picks(mask, n):
        return tuple(i for i in range(n) if mask & (1 << i))

    for b in range(256):
        batch = []
        for column in range(4*b, 4*b+4):
            ps = picks(column, 10)
            for row in range(64):
                qs = picks(row, 6)
                if len(qs) != len(ps):
                    continue
                tests = [(qs, ps)] if ps else []
                tests.extend((qs+(i,), ps+(None,)) for i in range(6) if i not in qs)
                for rows, cols in tests:
                    x = codes.pop((rows, cols))
                    if not affine(x, cols)[0]:
                        batch.append(x)
        yield batch
    assert not codes


def cancel(codes, guarded):
    """Apply takeOne to the first opposite in the surviving suffix."""
    pairs, singles = [], []
    comparisons = 0
    for x in reversed(codes):
        if guarded and x > 0:
            singles.insert(0, x)
            continue
        for i, y in enumerate(singles):
            comparisons += 1
            if y == -x:
                pairs.insert(0, x)
                singles.pop(i)
                break
        else:
            singles.insert(0, x)
    return pairs, singles, comparisons


def signed_depth(x):
    """Five balanced digits and the final signed carry in Dyadic.decode."""
    carry = x
    digits = []
    for _ in range(5):
        carry, r = divmod(carry+BASE//2, BASE)
        digits.append(r-BASE//2)
    p = (*digits, carry)
    assert at(p, BASE) == x and at(tuple(map(abs, p)), END) < 2**318
    clipped = dyadic(shift(shift(p)), N)
    assert clipped == valuation_sum(decode(x), 2, END)
    return clipped


def check_cancellation(jobs, tail_data):
    before = after = negative = depth = 0
    digest = sha256()
    for b, (xs, js, data) in enumerate(zip(mask_batches(), jobs, tail_data, strict=True)):
        old_pairs, old_singles, old_cost = cancel(xs, False)
        pairs, singles, new_cost = cancel(xs, True)
        assert (pairs, singles) == (old_pairs, old_singles), b
        assert all(x < 0 for x in pairs) and all(x > 0 for x in singles)
        assert [normalized(decode(x)) for x in singles] == js, b
        depths = [signed_depth(x) for x in pairs]
        assert [len(pairs), sum(depths), len(singles)] == data[:3], b
        digest.update((repr((b, pairs, depths, singles))+"\n").encode("ascii"))
        before += old_cost
        after += new_cost
        negative += len(pairs)
        depth += sum(depths)
    print("Negative representatives", negative, "clipped depth", depth,
          "takeOne comparisons", before, "to", after)
    print("Ordered partition SHA-256", digest.hexdigest())


def price(row, jobs, amounts):
    """Count both signs before cancellation, then match singles within this row."""
    visit = [0]*10
    tails = [0]*6
    singles = Counter()
    for p, copies in row.items():
        assert p[-1] and at(tuple(map(abs, p)), END+3) < 2**320
        # From 21 on, the differences have the leading coefficient's sign.
        assert all(d*p[-1] > 0 for d in differences([at(p, 21+i) for i in range(len(p))]))
        prefix = [at(p, i) for i in range(1, 21)]
        assert all(prefix[1:])
        visit[0] += copies
        visit[1] += copies*(prefix[0] == 0)
        visit[2] += copies*sum(x < 0 for x in prefix)
        visit[3] += copies*(p[-1] < 0)
        for j, t in enumerate((1, END+1, END+2, END+3), 4):
            visit[j] += copies*cost(at(p, t))
        if len(p) <= 2:
            # For a negative value inspect the complement of its predecessor.
            slope, start = abs(p[1]) if len(p) == 2 else 0, abs(at(p, 2))
            assert at(p, 2)*p[-1] > 0
            charge = (bit_sum(N, slope, start) if p[-1] > 0
                      else 321*N-bit_sum(N, slope, start-1))
            visit[8] += copies
            visit[9] += copies*charge
        elif p[-1] < 0:
            assert copies <= row[negate(p)]
            tails[0] += copies
            tails[1] += copies*valuation_sum(p, 2, END)
        else:
            left = copies-row[negate(p)]
            if left:
                job = normalized(p)
                q, start, end = job
                singles[job] += left
                tails[2] += left
                tails[3] += left*(start-2)
                tails[4] += left*sum(cost(at(p, t)) for t in range(2, start))
                tails[5] += left*(end-start+1)*at(q, end).bit_length()
    assert singles == Counter(jobs)
    assert visit[0] == visit[8]+2*tails[0]+tails[2]
    positive = sum(copies*sum(amounts[j]) for j, copies in singles.items())
    paired = tails[0]*322*N-tails[1]
    return visit, tails, positive, visit[9]+paired+tails[4]+positive


def check():
    if not __debug__:
        raise RuntimeError("enable assertions")
    rows = signed_rows()
    jobs = ordered()
    amounts = read(jobs)
    compare(jobs, amounts)
    ledger = [price(row, js, amounts) for row, js in zip(rows, jobs, strict=True)]
    visits_data, tail_data, positive, totals = zip(*ledger, strict=True)
    check_cancellation(jobs, tail_data)
    assert table(visits_data) in (HERE / "HasseEdgeVisitData.lean").read_text()
    tail_table = '[\n' + ',\n'.join('    ' + ', '.join(map(str, tail_data[i:i+4]))
                                      for i in range(0, len(rows), 4)) + ']'
    assert tail_table in (HERE / "HasseEdgeTailData.lean").read_text()
    charges = list(map(sum, zip(*visits_data, strict=True)))
    common = sum(totals)
    print("Signed visits", charges[0], "batches", len(ledger), "positive", sum(positive),
          "nonlinear", common-charges[9], "common inspections", common)
    print("Batch rows SHA-256", sha256("".join(f"{r}\n" for r in ledger).encode()).hexdigest())

    clocks = []
    for n, prices in baselines(charges).items():
        _, _, width, size = dimensions(2, n)
        negatives = charges[2]+(size-20)*charges[3]
        base = fixed(2, n)+(width-320)*negatives+sum(charges[4:n+2])
        assert base == prices["grid"]
        clocks.append(dict(n=n, **{key: str(value+common) for key, value in prices.items()}))
    assert clocks == json.loads((HERE / "clock-predictions.json").read_text())["one_edge"]
    exact = (HERE / "HasseEdgeExact.lean").read_text()
    assert f"edgeRemainder = {common-charges[9]}" in exact and f"edgeTail = {common}" in exact
    for clock in clocks:
        assert f"gridTicks 2 {clock['n']} = {clock['grid']}" in exact
    print("Matched all four grids and eight halt predictions from the signed rows.")


if __name__ == "__main__":
    check()
