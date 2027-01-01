"""How many low bits identify each one-edge prediction?

Use the fixed controller and grid charges, then refine with the visit
table and finally with the tail table. Read the proposed slice counts
to construct residues. This checks the encoding and the interval
argument, without proving the counts or timing a physical controller.
"""
from hashlib import sha256
import json
from math import comb

from check_edge_advance import read_prices
from check_edge_certificates import COUNT, compare, ordered, read
from check_edge_inspections import check as visits
from check_edge_tails import HERE, N, check as tails
from check_edge_thresholds import bracket, grid


def candidates(lo, hi, residue, modulus):
    """First and last possible times in a closed interval, or None."""
    assert 0 < modulus and 0 <= residue < modulus and 0 <= lo <= hi
    first = lo+(residue-lo) % modulus
    last = hi-(hi-residue) % modulus
    return (first, last) if first <= last else None


def window(lo, hi, prediction):
    """Smallest modulus isolating prediction and smallest binary width."""
    assert lo <= prediction <= hi
    distance = max(prediction-lo, hi-prediction)
    bits = distance.bit_length()
    singleton = prediction, prediction
    for d in (distance+1, 1 << bits):
        assert candidates(lo, hi, prediction % d, d) == singleton
    if distance:
        for d in (distance, 1 << (bits-1)):
            assert candidates(lo, hi, prediction % d, d) != singleton
    return distance+1, bits


GRID_BITS = (49, 22, 22, 40)


def grid_decode(residues):
    """Recover the inspections from four residues, before either batch table.

    E counts all negatives on points 1..20. Each following point has
    S negatives. Apart from the sign extensions, every visited word
    contributes between 1 and 321. Reject a non-unique decoding.
    """
    moduli = tuple(1 << b for b in GRID_BITS)
    assert len(residues) == len(moduli)
    assert all(0 <= r < m for r, m in zip(residues, moduli))
    rows, cols, w, g = grid(2, 3)
    # One ordinary visit for a nonempty selection and one for each
    # possible appended row. Count oriented visits, including repeats.
    count = sum(comb(cols, d)*comb(rows, d)*((d > 0)+rows-d)
                for d in range(rows+1))
    assert count == 26025
    width = w-320
    stride = cols+1
    first, last = moduli[0], moduli[3]
    # Endpoint difference = factor*S + 3*stride*E + three short charges.
    factor = 3*stride*(g-20) + 3*(width+3*stride)
    tail = 3*stride*20*count + 3*321*count
    assert tail < factor and (factor*count+tail)//last == 94
    low = (residues[3]-residues[0]) % last
    lifts = []
    for q in range(95):
        delta = low+q*last
        steady, rest = divmod(delta, factor)
        if steady <= count and 3*count <= rest <= tail:
            lifts.append((q, delta, steady))
    assert len(lifts) == 1
    q, delta, steady = lifts[0]
    base = width*(g-20)*steady
    lo, hi = base+g*count, base+width*20*count+321*g*count
    pair = candidates(lo, hi, residues[0], first)
    assert pair and pair[0] == pair[1]
    x = pair[0]
    # Intersect E intervals at every step. Keep all feasible middle
    # candidates until both endpoint values have been enforced.
    lower = max(0, (x-base-321*g*count+width-1)//width)
    upper = min(20*count, (x-lo)//width)
    pending = [([x], lower, upper)]
    for j in (1, 2, 3):
        next_values = []
        for values, lower, upper in pending:
            base = values[-1] + (stride*(g-20+2*j-1)+width)*steady
            m = moduli[j]
            pair = candidates(base+stride*lower+count, base+stride*upper+321*count,
                              residues[j], m)
            if pair is None:
                continue
            for value in range(pair[0], pair[1]+1, m):
                if j == 3 and value != x+delta:
                    continue
                a = max(lower, (value-base-321*count+stride-1)//stride)
                b = min(upper, (value-base-count)//stride)
                if a <= b:
                    next_values.append((values+[value], a, b))
        pending = next_values
    assert len(pending) == 1
    values, lower, upper = pending[0]
    return values, (q, steady), (lower, upper)


def check_grid_decode(residues):
    """Cross-check the inferred grid prices and both complete clocks."""
    values, inferred, interval = grid_decode(residues)
    assert inferred == (28, 7926)
    source = (HERE/"HasseEdgeWindows.lean").read_text()
    predictions = json.loads((HERE/"clock-predictions.json").read_text())["one_edge"]
    prices = read_prices()
    for j, (i, row) in enumerate(zip(values, predictions, strict=True)):
        n = j+3
        fixed, _, fixed_grid, outside = bracket(n, prices)
        total = fixed_grid+i
        assert row["n"] == n and total == int(row["grid"])
        assert fixed+i == int(row["paired"]) == int(row["adaptive"])-11
        assert f"Layout.gridInspections 2 {n} % 2^{GRID_BITS[j]} = {residues[j]}" in source
        assert f"gridTicks 2 {n} = {total}" in source
        assert f"EdgeBudgets {j} (edgeTime {j} {outside} {total} (replayBase {j}))" in source
    print("Recovered four inspection sums", values, "from", sum(GRID_BITS), "bits", residues)
    print("Wrap and steady count", inferred, "joint early interval", interval)
    print("Matched four grids and eight proposed times.")


def check():
    if not __debug__:
        raise RuntimeError("enable assertions")
    prices = read_prices()
    masks, _, negative, steady, *charges, _, affine = map(sum, zip(*visits()))
    assert len(charges) == 4
    pairs, depth, singles, early, prefix, fields = map(sum, zip(*tails()))
    known = affine + pairs*322*N - depth + prefix
    rows = ordered()
    amounts = read(rows)
    assert sum(map(len, rows)) == singles and singles*N-early == 612032081495
    # Fold the encoded slices with their actual multiplicities before
    # comparing to the proposed clock digits. Keep only low bits.
    residues = {}
    for bits in (46, 49, 74):
        mask = (1 << bits)-1
        value = known & mask
        for row in rows:
            for job in row:
                assert len(amounts[job]) == COUNT
                for part in amounts[job]:
                    value = (value+part) & mask
        residues[bits] = value
    predictions = json.loads((HERE/"clock-predictions.json").read_text())["one_edge"]
    records = []
    inspections = []
    for n, row in zip(range(3, 7), predictions, strict=True):
        fixed, cap, _, _ = bracket(n, prices)
        _, _, width, g = grid(2, n)
        # The first twenty points have their own negative count.
        extra = (width-320)*(negative+(g-20)*steady)
        base = fixed+extra+sum(charges[:n-2])
        inspections.append((base-fixed+residues[49]) % (1 << GRID_BITS[n-3]))
        assert row["n"] == n and int(row["adaptive"]) == int(row["paired"])+11
        for name, shift in (("paired", 0), ("adaptive", 11)):
            prediction = int(row[name])
            for bits, lo, hi in ((74, fixed, cap-11), (49, base+N*masks, base+321*N*masks),
                                 (46, base+known, base+known+fields)):
                low = (base+shift+residues[bits]) % (1 << bits)
                assert candidates(lo+shift, hi+shift, low, 1 << bits) == (prediction, prediction)
                minimum, k = window(lo+shift, hi+shift, prediction)
                assert k == bits
                records.append((n, name, k, minimum, low))
        print("Labels", n, "minima", [r[3] for r in records[-3:]],
              "low 46 bits", records[-4][4], records[-1][4])
    print("Matched", len(records), "residues. SHA-256", sha256(repr(records).encode()).hexdigest())
    compare(rows, amounts)
    check_grid_decode(inspections)


if __name__ == "__main__":
    check()
