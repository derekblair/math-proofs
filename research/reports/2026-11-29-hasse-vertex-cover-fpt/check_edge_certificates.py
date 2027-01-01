"""Reproduce or screen the Lean inputs for the positive one-edge sum.

By default check every input and subtotal encoding, test the initializer,
and compare selected slices with independent counts. --full recomputes
each slice before comparing the complete sources. --emit NEW_DIRECTORY
writes the recomputed files there instead. No Lean invocation.
"""
import argparse
from collections import Counter
from multiprocessing import Pool
from pathlib import Path
import re

from check_edge_inspections import BASE, visits
from check_edge_tails import END, collect, decode, field_width, normalized, parallel_count
from check_grid_absolute import positive_sum
from check_interpolation import at

HERE = Path(__file__).resolve().parent
STEP = 231 * 16384
COUNT = 16
EXPECTED = {2: 3246405878620, 3: 7245504249343, 4: 17936313941237,
            5: 7599637734429, 6: 1250727757216}
NAMESPACE = "HasseCounting.Stack.Minor.Tails"


def check_fit(x, job):
    """Check the local certificate premise against the uncancelled code."""
    coeffs, start, end = job
    digits = decode(x)
    assert x > 0 and len(digits) <= 7 and 2 <= start <= end == END
    scale = min([1 << 318, *(c & -c for c in digits if c)])
    assert scale * at(coeffs, BASE) == x
    assert at(coeffs, start) > 0
    assert all(at(coeffs[i:], start) >= 0 for i in range(1, len(coeffs)))
    endpoint = at(coeffs, end)
    assert scale * endpoint < 1 << 222
    assert endpoint < 1 << field_width(endpoint)


def ordered():
    """Mirror batchCodes and cancel, retaining order within each batch."""
    rows = [[] for _ in range(256)]
    for qs, ps, x in visits(BASE):
        extra = ps[-1] is None
        cols = ps[:-1] if extra else ps
        if len(cols) < 2:
            continue
        selected = qs[:-1] if extra else qs
        p = sum(1 << i for i in cols)
        q = sum(1 << i for i in selected)
        rows[p//4].append((p, q, qs[-1] if extra else -1, x))
    result = []
    for row in rows:
        remaining = []
        for _, _, _, x in sorted(row, reverse=True):
            if -x in remaining:
                remaining.remove(-x)
            else:
                remaining.insert(0, x)
        jobs = []
        for x in remaining:
            job = normalized(decode(x))
            check_fit(x, job)
            jobs.append(job)
        result.append(jobs)
    assert Counter(job for row in result for job in row) == collect()
    return result


def bounds(job, i):
    _, lo, hi = job
    left = min(hi+1, lo+STEP*i)
    right = hi+1 if i == COUNT-1 else min(hi+1, left+STEP)
    return left, right


def recompute(job):
    p, _, _ = job
    parts = []
    for i in range(COUNT):
        lo, stop = bounds(job, i)
        parts.append(positive_sum((p, lo, stop-1), gmp=True))
    return job, parts


def geometric(p, t, length, width):
    """Evaluate the signed endpoint recurrence on the scalar differences."""
    a = [at(p, t+i) for i in range(len(p))]
    b = [at(p, t+length+i) for i in range(len(p))]
    endpoints = []
    while a:
        endpoints.append((a[0], b[0]))
        a = [v-u for u, v in zip(a, a[1:])]
        b = [v-u for u, v in zip(b, b[1:])]
    result = 0
    for left, right in reversed(endpoints):
        result, rem = divmod((right << (length*width))-left-(result << width), (1 << width)-1)
        assert rem == 0
    return result


def segment(p, t, width, block, n):
    """Mirror Job.segment using exact signed differences and the five masks."""
    if not n:
        return 0
    values = [geometric(p, t+i*block, block, width) for i in range(len(p))]
    row = []
    while values:
        row.append(values[0])
        values = [v-u for u, v in zip(values, values[1:])]
    total = 0
    for _ in range(n):
        total += parallel_count((width*block+31)//32, row[0])
        row = [u+v for u, v in zip(row, row[1:])] + row[-1:]
    return total


def interval(job, lo, stop, block):
    p, _, hi = job
    width = at(p, hi).bit_length()
    n, r = divmod(stop-lo, block)
    return segment(p, lo, width, r, 1) + segment(p, lo+r, width, block, n)


def encode(parts):
    assert len(parts) == COUNT and all(0 <= x < 1 << 29 for x in parts)
    return sum(x << (29*i) for i, x in enumerate(parts))


def unpack(word):
    parts = [(word >> (29*i)) % (1 << 29) for i in range(COUNT)]
    assert encode(parts) == word
    return parts


def filename(group):
    return f"HasseEdgeProof{group:02}.lean"


def check_block252(job, parts):
    """Bind the reused proof to the same polynomial and all sixteen ordered counts."""
    block = (HERE / "HasseEdgeBlock252.lean").read_text()
    sums = (HERE / "HasseEdgeRange252.lean").read_text()
    coeffs, first, last = job
    polynomial = re.findall(r"^def coefficients : List ℤ :=\s*(\[[^\]]+\])$", block, re.M)
    assert (first, last) == (2, 60555268) and polynomial == [str(list(coeffs))], filename(63)
    words = re.findall(r"private def word252 : ℕ :=\s*0x([0-9a-f]{116})\b", sums)
    assert words == [f"{encode(parts):0116x}"], filename(63)
    entries = [(int(i), int(n)) for i, n in re.findall(r": slice (\d+) = (\d+) :=", block+sums)]
    assert entries == list(enumerate(parts)) and sum(parts) == 6150368727, filename(63)


def read(rows):
    """Associate encoded amounts to jobs, checking all repeated occurrences."""
    amounts = {}
    for g in range(64):
        words = re.findall(r'0x([0-9a-f]{116})⟩', (HERE / filename(g)).read_text())
        jobs = [j for row in rows[4*g:4*g+4] for j in row]
        for job, word in zip(jobs, words, strict=True):
            parts = unpack(int(word, 16))
            if g == 63:
                check_block252(job, parts)
            assert amounts.setdefault(job, parts) == parts
    return amounts


def validate(rows, amounts):
    weights = Counter(j for row in rows for j in row)
    assert amounts.keys() == weights.keys()
    totals = Counter()
    for job, copies in weights.items():
        p, lo, hi = job
        parts = amounts[job]
        encode(parts)
        cursor = lo
        for i, x in enumerate(parts):
            start, cursor_next = bounds(job, i)
            assert cursor == start < cursor_next
            size = cursor_next-start
            assert size <= x <= size * at(p, cursor_next-1).bit_length()
            cursor = cursor_next
        assert cursor == hi+1
        totals[len(p)-1] += sum(parts)*copies
    assert totals == EXPECTED and totals.total() == 37278589560845
    print(f"Matched {len(weights)} distinct and {weights.total()} weighted jobs, "
          f"{weights.total()*COUNT} slice counts. Degree totals {dict(sorted(totals.items()))}")


def samples(amounts):
    """Small direct windows, then full-sized slices with the Lean block length."""
    for job in amounts:
        p, lo, hi = job
        w = at(p, hi).bit_length()
        for t in (lo, hi-16):
            exact = sum(at(p, t+i) << (w*i) for i in range(17))
            assert geometric(p, t, 17, w) == exact
    print("Matched both 17-point endpoint blocks for every distinct job.", flush=True)
    for d in range(2, 7):
        jobs = [j for j in amounts if len(j[0]) == d+1]
        large = max(jobs, key=lambda j: at(j[0], END))
        late = max(jobs, key=lambda j: (j[1], j[0]))
        for job, i in ((large, 0), (large, 7), (late, 15)):
            lo, stop = bounds(job, i)
            assert interval(job, lo, stop, 16384) == amounts[job][i]
        print(f"Matched three full slices at degree {d}.", flush=True)


def combine(names):
    if len(names) == 1:
        return names[0]
    h = len(names)//2
    return f"(Span.join {combine(names[:h])} {combine(names[h:])})"


def group_source(g, rows, amounts):
    """Use the independent degree-six computation for the last nonempty row."""
    out = ["import HasseEdgeCertificates"]
    if g == 63:
        assert len(rows[252]) == 1 and rows[253:] == [[], [], []], filename(g)
        job = rows[252][0]
        check_block252(job, amounts[job])
        out.extend(["import HasseEdgeRange252", "import HasseEdgeValue252", "",
                    "/-! Generated by check_edge_certificates.py. Match the actual singleton",
                    "batch and the packed subtotal. The sixteen block reductions are",
                    "already part of Block252.total. -/"])
    else:
        out.extend(["", "/-! Generated by check_edge_certificates.py. The hexadecimal words",
                    "give sixteen proposed 29-bit counts each, earliest slice first",
                    "in the low bits. Checked.cons requires all sixteen equalities. -/"])
    out.extend([f"namespace {NAMESPACE}", "set_option maxRecDepth 8000",
                "set_option maxHeartbeats 32000000", ""])
    total = 0
    names = []
    for b in range(4*g, 4*g+4):
        certs = []
        subtotal = 0
        for job in rows[b]:
            p, first, _ = job
            parts = amounts[job]
            certs.append(f"    ⟨⟨{list(p)}, {first}⟩,\n      0x{encode(parts):0116x}⟩")
            subtotal += sum(parts)
        total += subtotal
        names.append(f"row{b}")
        if b == 252:
            out.extend(["private def cert252 : Certificate :=", certs[0], ""])
        out.append(f"private theorem row{b} : Span {b} 1 {subtotal} := by")
        if b == 252:
            out.extend([
                "  have inputs : (Residue.singleCodes 252).map job = [cert252.input] := by decide +kernel",
                f"  have amount : cert252.total = {subtotal} := by decide +kernel",
                "  -- Match the index range and summands separately. Reducing the",
                "  -- closed count itself would open a sum on 60,555,267 inputs.",
                "  have size : cert252.input.size = Block252.cut 16 := by decide",
                "  have bits : cert252.input.bits = Block252.bits := by",
                "    funext i",
                "    unfold Job.bits Block252.bits cert252 Block252.coefficients",
                "    rfl",
                "  have finish (b : ℕ) (j : Job) (p : ℕ)",
                "      (jobs : (Residue.singleCodes b).map job = [j])",
                "      (size : j.size = Block252.cut 16) (bits : j.bits = Block252.bits)",
                "      (amount : p = 6150368727) : Span b 1 p := by",
                "    have count : j.count = p := by",
                "      rewrite [Job.count, size, bits]",
                "      exact (Block252.sum_eq 16).symm.trans (Block252.total.trans amount.symm)",
                "    have prices := congrArg (fun js : List Job => (js.map Job.count).sum) jobs",
                "    simp only [List.map_map, Function.comp_def, List.map_cons, List.map_nil,",
                "      List.sum_cons, List.sum_nil, Nat.add_zero] at prices",
                "    rewrite [Span, Finset.sum_range_one, Nat.add_zero]",
                "    exact prices.trans count",
                "  rewrite [← amount]",
                "  exact finish 252 cert252.input cert252.total inputs size bits amount"])
        elif certs:
            out.extend(["  refine certify [", ",\n".join(certs) + "]",
                        "    (by decide) (by decide +kernel) (by decide +kernel) ?_",
                        "  repeat' first | apply Checked.cons | exact Checked.nil",
                        "  all_goals", "    intro i", "    fin_cases i <;> decide +kernel"])
        else:
            out.append("  exact certify [] (by decide) (by decide +kernel) (by decide) Checked.nil")
        out.append("")
    out.extend([f"theorem span{g:02} : Span {4*g} 4 {total} := by",
                f"  have h := {combine(names)}", "  exact h", "", f"end {NAMESPACE}", ""])
    return "\n".join(out)


def total_source():
    out = [f"import {filename(g)[:-5]}" for g in range(64)]
    out.extend(["", "/-! Join the 256 ordered batches. The amount in the conclusion",
                "is checked against their sum by definitional equality. -/",
                f"namespace {NAMESPACE}", "set_option maxHeartbeats 2000000", "",
                "theorem positive_bits : totalJobs Job.count = 37278589560845 := by"])
    for k in range(8):
        names = [f"span{i:02}" for i in range(8*k, 8*k+8)]
        out.append(f"  have h{k} := {combine(names)}")
    out.extend([f"  have allRows := {combine([f'h{k}' for k in range(8)])}",
                "  exact Span.complete allRows", "", f"end {NAMESPACE}", ""])
    return "\n".join(out)


def sources(rows, amounts):
    for g in range(64):
        yield filename(g), group_source(g, rows, amounts)
    yield "HasseEdgePositiveTotal.lean", total_source()


def pilot(rows):
    """The last group has one degree-six polynomial and three empty batches."""
    (job,) = rows[252]
    assert not any(rows[253:])
    _, parts = recompute(job)
    assert (HERE / filename(63)).read_text() == group_source(63, rows, {job: parts})
    for i in (0, 7, 15):
        lo, stop = bounds(job, i)
        assert interval(job, lo, stop, 16384) == parts[i]
        assert sum(at(job[0], t).bit_count() for t in range(lo, stop)) == parts[i]
    print("Matched group 63 and directly enumerated its slices 0, 7 and 15.")


def compare(rows, amounts, emit=None):
    validate(rows, amounts)
    if emit:
        emit.mkdir()
    for name, source in sources(rows, amounts):
        if emit:
            (emit / name).write_text(source)
        else:
            assert (HERE / name).read_text() == source, name
    print("Emitted 65 Lean sources." if emit else "Matched all 65 Lean sources.", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--full", action="store_true")
    mode.add_argument("--pilot", action="store_true", help="recompute just group 63")
    mode.add_argument("--emit", type=Path, help="recompute all records and write a new directory")
    parser.add_argument("--processes", type=int, default=1)
    args = parser.parse_args()
    if args.processes < 1:
        parser.error("--processes must be positive")
    rows = ordered()
    if args.pilot:
        pilot(rows)
        raise SystemExit(0)
    if args.full or args.emit:
        with Pool(args.processes) as pool:
            amounts = dict(pool.imap_unordered(recompute, collect()))
    else:
        amounts = read(rows)
    compare(rows, amounts, args.emit)
    samples(amounts)
