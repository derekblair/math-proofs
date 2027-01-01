"""How many low bits identify each one-edge prediction?

Use the fixed controller and grid charges, then refine with the visit
table and finally with the tail table. Read the proposed slice counts
to construct residues. This checks the encoding and the interval
argument, without proving the counts or timing a physical controller.
"""
from hashlib import sha256
import json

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
    for n, row in zip(range(3, 7), predictions, strict=True):
        fixed, cap, _, _ = bracket(n, prices)
        _, _, width, g = grid(2, n)
        # The first twenty points have their own negative count.
        extra = (width-320)*(negative+(g-20)*steady)
        base = fixed+extra+sum(charges[:n-2])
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


if __name__ == "__main__":
    check()
