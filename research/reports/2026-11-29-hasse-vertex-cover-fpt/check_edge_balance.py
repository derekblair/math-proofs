"""Count forced ones and zeros without using any of the proposed slices.

For each normalized polynomial, use eight arithmetic progressions.
For a nonzero derivative modulo eight the low bits are constant and
the following 20 bits cycle through every possible word. When the
derivative vanishes modulo eight, only use the six constant bits.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import ctypes as c
from hashlib import sha256
import json
from os.path import commonprefix
from pathlib import Path
import re

from check_edge_advance import read_prices
from check_edge_certificates import ordered
from check_edge_inspections import check as visits
from check_edge_join import source, statement
from check_edge_tails import HERE, N, check as tails, field_width
from check_edge_thresholds import bracket, grid
from check_edge_windows import GRID_BITS, candidates, grid_decode, window
from check_interpolation import at

POWER = 20
REPEATS = 7
LENGTH = REPEATS << POWER


def progression(p, a, power=POWER):
    """Return depth, fixed bits, and variable bits for t = a + 8i."""
    assert power > 0
    value = at(p, a)
    step, rem = divmod(at(p, a+8)-value, 8)
    slope = sum(k*c*a**(k-1) for k, c in enumerate(p) if k)
    assert not rem and step % 8 == slope % 8
    d = (step & -step).bit_length()-1 if step % 8 else 3
    return d, value % (8 << d), power if d < 3 else 0


def tally(d, fixed, variable):
    """Forced ones and zeros per argument, in a whole number of periods."""
    assert variable >= 0 and variable % 2 == 0
    n = fixed.bit_count()
    return n+variable//2, 3+d-n+variable//2


def charges(rows):
    table, histogram = [], Counter()
    for row in rows:
        one = zero = 0
        for p, start, end in row:
            assert end-start+1 >= 8*LENGTH and field_width(at(p, end)) >= 25
            for a in range(start, start+8):
                d, fixed, width = progression(p, a)
                histogram[d] += 1
                low, clear = tally(d, fixed, width)
                one += low
                zero += clear
                # At both ends of the selected prefix, and for each
                # possible block size, check the promised bit change.
                for h in range(POWER):
                    step = 8 << h
                    t = a+8*(LENGTH-2**h-1)
                    x, y = at(p, t), at(p, t+step)
                    assert x % (8 << d) == y % (8 << d) == fixed
                    if width:
                        assert (y-x) % (2*step << d) == step << d
                        assert (at(p, a+step)-at(p, a)) % (2*step << d) == step << d
        table.append((one, zero))
    return table, histogram


def load(path):
    scan = c.CDLL(str(path.resolve())).balance
    array = c.POINTER(c.c_uint32)
    scan.argtypes = [c.c_uint, c.c_uint, array, array, array]
    scan.restype = None
    return scan


def differences(p, a):
    """Seven rows of forward differences, eight lanes per row."""
    assert 1 <= len(p) <= 7
    values = [at(p, a+i) for i in range(56)]
    while values:
        yield from (x % 2**32 for x in values[:8])
        values = [y-x for x, y in zip(values, values[8:])]


def scan_job(scan, p, a, masks, length, blocks):
    assert len(masks) == 8 and all(0 <= m < 2**32 for m in masks)
    assert 1 <= blocks <= 7 and 0 < length <= (2**32-1)//32
    table = (c.c_uint32*56)(*differences(p, a))
    sums = (c.c_uint32*(blocks*8))()
    scan(length, blocks, (c.c_uint32*8)(*masks), table, sums)
    assert list(table) == list(differences(p, a+8*length*blocks))
    return [tuple(sums[i:i+8]) for i in range(0, len(sums), 8)]


def measure(scan, job):
    p, a, b = job
    assert a+8*LENGTH <= b+1
    classes = [progression(p, a+i) for i in range(8)]
    masks = [(8 << (d+width))-1 for d, _, width in classes]
    counts = scan_job(scan, p, a, masks, 1 << POWER, REPEATS)
    expected = tuple(tally(*group)[0] << POWER for group in classes)
    assert counts == [expected]*REPEATS, job
    return counts


def count_rows(path, workers, rows, table):
    """Check every selected field, preserving order and repetitions in the batch totals."""
    assert workers > 0
    scan = load(path)
    weights = Counter(job for row in rows for job in row)
    jobs = sorted(weights)
    digest = sha256()
    totals = {}
    with ThreadPoolExecutor(workers) as pool:
        for i, (job, blocks) in enumerate(zip(jobs, pool.map(lambda j: measure(scan, j), jobs),
                                               strict=True), 1):
            totals[job] = sum(map(sum, blocks))
            digest.update((repr((job, weights[job], blocks))+"\n").encode("ascii"))
            if i % 500 == 0 or i == len(jobs):
                print(i, "of", len(jobs), flush=True)
    for row, (bits, _) in zip(rows, table, strict=True):
        assert sum(totals[job] for job in row) == LENGTH*bits
    print("Native values", len(jobs)*8*LENGTH, "with repetitions", weights.total()*8*LENGTH)
    print("Matched", len(jobs)*8*REPEATS, "lane counts, SHA-256", digest.hexdigest())


def check_table(code, table):
    """Check the complete list and the ordered batch schedule outside comments."""
    data, = re.findall(r"^private def data : List \(ℕ × ℕ\) :=(.*?)^private def sample ", code, re.M | re.S)
    assert len(table) == 256 and "".join(data.split()) == repr(table).replace(" ", "")
    groups = re.findall(r"^private theorem group(\d+) \(i : Fin 16\) : "
                        r"valid \(16\*(\d+)\+i.val\) = true :=", code, re.M)
    assert groups == [(str(i), str(i)) for i in range(16)]
    assert re.findall(r"· exact group(\d+) i$", code, re.M) == list(map(str, range(16)))
    ones, zeros = map(sum, zip(*table, strict=True))
    assert f"= ({ones}, {zeros})" in " ".join(code.split())
    assert f"private def period := {REPEATS} * 2^{POWER}" in code
    return ones, zeros


def check(native=None, workers=1):
    if not __debug__:
        raise RuntimeError("enable assertions")
    rows = ordered()
    table, histogram = charges(rows)
    code = source("Balance")
    assert histogram.total() == 10107*8
    ones, zeros = check_table(code, table)
    print("Depths", sorted(histogram.items()), "units", ones, zeros)
    print("Matched 256 rows, SHA-256", sha256(repr(table).encode()).hexdigest())
    if native is not None:
        count_rows(native, workers, rows, table)
    pairs, depth, jobs, early, prefix, fields = map(sum, zip(*tails()))
    assert jobs*N-early == 612032081495
    low, high = ones*LENGTH, fields-zeros*LENGTH
    statement(code, "count_split", f"totalJobs Job.count = {low} + totalJobs residual")
    statement(code, "count_interval", f"{low} ≤ totalJobs Job.count ∧ totalJobs Job.count ≤ {high}")
    print("Positive interval", low, high)
    _, _, first, steady, *charges_at, _, affine = map(sum, zip(*visits()))
    known = affine + pairs*322*N - depth + prefix
    lo, hi = known+low, known+high
    statement(code, "edge_tail_balanced", f"{lo} ≤ edgeTail ∧ edgeTail ≤ {hi}")
    statement(code, "edge_residues_45", " ∧ ".join(f"EdgeResidues {j} edgePaired{j+3} (2^45)"
                                                   for j in range(4)))
    statement(code, "edge_leading_4", "Leading 1 edgePaired4 14")
    print("Common interval", lo, hi)
    prices = read_prices()
    readings = json.loads((HERE/"clock-predictions.json").read_text())["one_edge"]
    residues = []
    for n, row in zip(range(3, 7), readings, strict=True):
        fixed, _, fixed_grid, _ = bracket(n, prices)
        _, _, width, points = grid(2, n)
        charge = (width-320)*(first+(points-20)*steady) + sum(charges_at[:n-2])
        target = int(row["grid"])-fixed_grid-charge
        assert row["n"] == n and target == 189863551316776
        positive = target-known
        statement(code, "edge_residual_iff",
                  f"Minor.Tails.totalJobs Minor.Tails.Balance.residual = {positive-low} ↔ GridResidues")
        residue = positive % (1 << 45)
        statement(code, "edge_positive_residue",
                  f"Minor.Tails.totalJobs Minor.Tails.Job.count % 2^45 = {residue} ↔ GridResidues")
        assert candidates(low, high, residue, 1 << 45) == (positive, positive)
        assert low <= positive-(1 << 44) < positive+(1 << 44) <= high
        residues.append((charge+target) % (1 << GRID_BITS[n-3]))
        for name, delta in (("paired", 0), ("adaptive", 11)):
            base = fixed+charge+delta
            prediction = int(row[name])
            assert prediction == base+target
            minimum, bits = window(base+lo, base+hi, prediction)
            assert bits == 45
            digits = len(commonprefix([str(base+lo), str(base+hi)]))
            assert digits == (730 if n == 3 else 1030)
            print(n, name, "minimum modulus", minimum, "low bits", prediction % (1 << bits),
                  "leading digits", digits)
    assert grid_decode(residues)[0][0] == 319706316430859650156
    print("Matched all eight 45-bit windows and the four inspection tests.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path, help="library built from check_edge_balance.c")
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    check(args.native, args.workers)
