"""Assemble the ordered words of every residual gap on empty input.

Read the two surveys in lockstep. Keep the left strip, middle tile
cuts and right strip in chronological order. Outside arithmetic use
the periodic pieces of a fresh tape traversal. The --end argument
only selects omissions and does not establish that bit tests ran.
"""
from collections import Counter
from hashlib import sha256
from itertools import chain

from check_affine import W, counts
from check_div_receipts import coordinates
from check_fringe_order import fringes
from check_gap_partition import cuts
from check_gap_runs import frequencies, records
from check_middle_cycles import MARGIN, records as cycles
from check_middle_slices import verify_parts
from check_order_words import samples
from check_outside_order import outside_order
from check_paired_index import paired_index
from check_scan_interiors import arithmetic
from check_tile_slices import crop, encode, runs
from check_word_runs import Runs, literal


def periodic(pieces):
    hist, summary = Counter(), Runs()
    for z, w, n in pieces:
        hist[z] += n
        if w:
            hist[w] += n
        summary += literal([z, w] if w else [z]).repeat(n)
    return hist, summary, " ".join(f"P{z},{w},{n}" for z, w, n in pieces)


def column(start, c, pos, cycle, stats):
    key, lo, hi, bands = cycle
    n = c.w-2*MARGIN
    assert key == start and lo == start+MARGIN*c.stride and hi == lo+n*c.stride
    left, right = fringes(c, MARGIN)
    stats["families"] += left.families+right.families
    stats["single rows"] += left.singles+right.singles
    stats["strip positions"] += left.runs.steps+right.runs.steps
    used = []
    for kind, a, b in sorted(cuts(start, c, pos), key=lambda r: r[1]):
        if kind == "padding":
            i, offset = divmod(a-start, c.stride)
            scan, col = divmod(offset-1, c.w+1)
            (z, size), = arithmetic(c, i, scan, col, col+b-a)
            assert size == b-a and i in (0, c.w-2, c.w-1)
            yield a, b, kind, periodic([(z, 0, size)])
            continue
        x, y = max(a, lo), min(b, hi)
        parts = crop([(n, bands)], x-lo, y-lo)
        verify_parts(c, x-start, y-start, parts)
        hist, summary = counts(parts), runs(parts)
        body = "T"+encode(parts).replace(" ", " T")
        if a < x:
            assert kind == "between" and x-a == left.runs.steps
            used.append('left')
            hist.update(left.hist)
            summary = left.runs+summary
            body = "M"+left.encode()+" "+body
        if b > y:
            assert kind == "between" and b-y == right.runs.steps
            used.append('right')
            hist.update(right.hist)
            summary += right.runs
            body += " M"+right.encode()
        yield a, b, kind, (hist, summary, body)
    assert used == ['left', 'right']


def ordered(full, stats):
    """Yield all original intervals once, in absolute clock order."""
    trace = paired_index(full)
    passes = list(trace.column_passes())
    tables = zip(records(full), frequencies(full), strict=True)
    outside = []
    i = 0
    for (a, b, _), (p, q, _) in tables:
        assert (a, b) == (p, q)
        while i < len(passes) and a >= passes[i][0]+passes[i][1].steps:
            i += 1
        if i == len(passes) or b <= passes[i][0]:
            outside.append((a, b))
    other = iter(outside_order(full, outside))
    current = next(other, None)
    pos = W*W//3+W//5
    for k, ((start, c), cycle) in enumerate(zip(passes, cycles(full), strict=True)):
        while current and current[1] <= start:
            a, b, pieces = current
            yield a, b, "outside", periodic(pieces)
            current = next(other, None)
        section = ("sample" if k < 49 else "final") if c.div else "product"
        for a, b, kind, receipt in column(start, c, pos, cycle, stats):
            yield a, b, section+"-"+kind, receipt
        pos += (4 if c.div else 2)*W*W
    if current:
        for a, b, pieces in chain([current], other):
            yield a, b, "outside", periodic(pieces)


def survey(full, end, stream=None):
    if not __debug__:
        raise RuntimeError("enable assertions")
    assert 0 <= end <= 49
    omit = {coordinates(k)[1:3] for k in range(end)}
    trace = paired_index(full)
    hashes = sha256()
    stats, gaps, steps, changes = Counter(), Counter(), Counter(), Counter()
    prefix = []
    for receipt, row, freq in zip(ordered(full, stats), records(full), frequencies(full), strict=True):
        a, b, kind, (hist, summary, body) = receipt
        assert row == (a, b, summary) and freq == (a, b, tuple(sorted(hist.items())))
        assert summary.steps == hist.total() == b-a
        if (a, b) in omit:
            assert kind == "sample-interior" and summary == Runs(b-a, 1, 793, 793)
            omit.remove((a, b))
            continue
        stats["lookups"] += samples(body, a, b, trace.word)
        gaps[kind] += 1
        steps[kind] += b-a
        changes[kind] += summary.count
        line = f"{a} {b} {kind} {body}\n".encode("ascii")
        hashes.update(line)
        if stream is not None:
            stream.write(line)
        if len(prefix) < 6836-end:
            prefix.append(sha256(line).digest())
    assert not omit and gaps.total() == (73035 if full else 6836)-end
    print("Terms", 49 if full else 2, "excluded probes", end, "gaps", gaps.total(),
          "positions", steps.total(), "runs", changes.total(), flush=True)
    for kind in sorted(gaps):
        print(kind, gaps[kind], steps[kind], changes[kind])
    print("Fragments", sorted(stats.items()))
    print("Gap order SHA-256", hashes.hexdigest(), flush=True)
    return prefix


if __name__ == "__main__":
    from argparse import ArgumentParser
    from pathlib import Path
    parser = ArgumentParser()
    parser.add_argument("--end", type=int, default=0)
    parser.add_argument("--save", type=Path, help="new file for the first-halt receipt stream")
    args = parser.parse_args()
    short = survey(False, args.end)
    if args.save:
        with args.save.open("xb") as file:
            long = survey(True, args.end, file)
    else:
        long = survey(True, args.end)
    assert short == long
