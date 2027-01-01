"""Compare all 21 pre-bit-test gaps in each sample division.

Every leading row represents one divided by one with a zero dividend
prefix. The final row has a different dispatch and comparison verdict.
The saved stream contains the full order, including the clipped rows.
"""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import islice

from check_affine import W, counts
from check_div_receipts import coordinates
from check_gap_frequencies import records as frequencies
from check_gap_partition import cuts
from check_gap_runs import records as changes
from check_paired_index import paired_index
from check_tile_slices import crop, encode, runs
from check_unit_packets import verify


@lru_cache(maxsize=2)
def records(full):
    if not __debug__:
        raise RuntimeError("enable assertions")
    tables = iter(zip(frequencies(full), changes(full), strict=True))
    current = next(tables)
    output = []
    for k, (start, c) in enumerate(islice(paired_index(full).column_passes(), 49)):
        _, first, _, entry, *_ = coordinates(k)
        assert start == entry and c.w == W
        items = verify(c)
        gaps = sorted(cuts(start, c, first-1), key=lambda r: r[1])
        assert len(gaps) == 21
        while current[0][1] <= start:
            current = next(tables)
        for kind, a, b in gaps:
            (x, y, bins), (p, q, summary) = current
            assert (x, y) == (p, q) == (a, b)
            parts = crop(items, a-start, b-start)
            assert counts(parts) == dict(bins) and runs(parts) == summary
            assert all(d == 0 for _, bs in parts for _, _, d in bs)
            if kind == "between":
                assert summary.count > 13 and any(n > 1 for n, _ in parts)
            else:
                assert parts == ((1, ((793, b-a, 0),)),)
            output.append((k, kind, a, b, parts))
            current = next(tables)
        assert current[0][0] >= start+c.steps
    assert len(output) == 49*21
    return tuple(output)


def predictions(full):
    for halt in ([False, True] if full else [False]):
        for k, _, a, b, parts in records(halt):
            yield f"PairedUnitSlice {49 if halt else 2} {k} {a} {b} {encode(parts)}."


def packet_samples(full):
    """Five lookups and an endpoint miss in every non-first-probe gap."""
    from check_order_words import read

    for halt in ([False, True] if full else [False]):
        trace = paired_index(halt)
        removed = {coordinates(k)[1:3] for k in range(49)}
        for _, _, a, b, parts in records(halt):
            if (a, b) in removed:
                removed.remove((a, b))
                continue
            n = b-a
            offsets = [0, n//3, n//2, 2*n//3, n-1, n]
            body = "T"+encode(parts).replace(" ", " T")
            words = read(body, n, offsets)
            assert words == [trace.word(a+j) for j in offsets[:-1]]+[None]
            values = ",".join(map(str, words[:-1]))
            yield f"PairedGapSample {49 if halt else 2} {a} {b} {values}."
        assert not removed


def report(full, end):
    assert 0 <= end <= 49
    removed = {coordinates(k)[1:3] for k in range(end)}
    gaps, steps, changes_seen = Counter(), Counter(), Counter()
    tiles = bands = repeated = 0
    for k, kind, a, b, parts in records(full):
        if (a, b) in removed:
            assert k < end and kind == "interior"
            removed.remove((a, b))
            continue
        gaps[kind] += 1
        steps[kind] += b-a
        changes_seen[kind] += runs(parts).count
        tiles += len(parts)
        bands += sum(len(bs) for _, bs in parts)
        repeated += sum(n for n, _ in parts if n > 1)
    assert not removed
    print("Terms", 49 if full else 2, "excluded probes", end, "slices", gaps.total(),
          "positions", steps.total(), "runs", changes_seen.total(),
          "tiles", tiles, "stored bands", bands, "rows in repeated tiles", repeated)
    for kind in sorted(gaps):
        print(kind, gaps[kind], steps[kind], changes_seen[kind])
    digest = sha256()
    for line in predictions(full):
        digest.update((line+"\n").encode())
    print("PairedUnitSlice SHA-256", digest.hexdigest(), flush=True)


if __name__ == "__main__":
    from argparse import ArgumentParser
    parser = ArgumentParser()
    parser.add_argument("--end", type=int, default=0)
    args = parser.parse_args()
    for full in (False, True):
        report(full, args.end)
    assert records(False) == records(True)
