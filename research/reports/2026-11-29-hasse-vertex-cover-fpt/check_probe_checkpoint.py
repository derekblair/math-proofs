"""Recover a published restart without copying old native logs.

Start with check_gap_order.py --end 49 --save. The historical probes
are assumptions identified by the published digests. Rebuild the
original interval unions at both stops, with optional fresh slices.
This checks the observations' accounting, not their execution.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path

from check_div_gaps import later
from check_div_receipts import uncovered, validate
from check_final_order import check as final_order
from check_final_probes import probe
from check_probe_replay import bracketed, rebuild, retained
from check_probe_resume import BASES, LATER, address, batch, check_destination, price
from check_sample_order import check as sample_order


def without_final(rows, selected):
    """Only the four full-trace final interiors can be removed here."""
    pending = set(selected)
    for a, b, tag, line, runs in rows:
        if (a, b) in pending:
            assert tag == "final-interior"
            pending.remove((a, b))
        else:
            yield a, b, tag, line, runs
    assert not pending


def compare_stop(limit, windows, rows, expected, targets):
    gaps = list(uncovered(limit, windows))
    assert len(gaps) == len(rows)
    assert gaps == [(a, b) for a, b, *_ in rows]
    assert limit-sum(b-a for a, b in gaps) == expected
    assert bracketed(limit, windows, targets)
    digest = sha256()
    for _, _, _, line, _ in rows:
        digest.update(line)
    return digest.hexdigest()


def recover(path, first, end, lines, save=None, *, save_base=None, streaming=False):
    if not __debug__:
        raise RuntimeError("enable assertions")
    assert first in BASES and first <= end <= len(LATER)
    # Only overlap reconstruction with a FIFO producer. Reject bad saved
    # logs before the expensive traversal in every ordinary restart.
    prepared = rebuild(path) if streaming else None
    records = list(lines)
    if first == end:
        assert not records
    else:
        batch(records, end, first=first)
    prior, rows = prepared if streaming else rebuild(path)
    initial = [address(p)[:2] for p in range(0, 196, 4)]
    targets = [address(p)[:2] for p in LATER]
    final = {(r.left, r.right) for r in map(probe, range(4))}
    assert len(final) == 4 and min(final)[0] >= prior[0][0]

    def final_rows(table):
        return (line.decode("ascii") for _, _, tag, line, _ in table if tag.startswith("final-"))

    final_order(final_rows(rows))
    base = list(without_final(retained(rows, targets[:first]), final))
    final_order(final_rows(base), final)
    kept = list(retained(base, targets[first:end]))
    samples = sample_order((line.decode("ascii") for _, _, _, line, _ in kept), set(targets[:end]))
    assert samples[0] == 980-end
    delta = price(end)-price(first)
    for full, ((limit, old, _), (n, count, digest)) in enumerate(zip(prior, BASES[first], strict=True)):
        windows = [*old, *initial, *targets[:first]]
        if full:
            windows.extend(final)
            assert n == len(base)
        assert compare_stop(limit, windows, base[:n], count, targets[first:]) == digest
        print("Checkpoint", first, "terms", 49 if full else 2, "gaps", n, "SHA-256", digest, flush=True)
        if first == end:
            continue
        plan = list(later(full))[first:end]
        assert [(a, b) for _, a, b, *_ in plan] == targets[first:end]
        spans, _ = validate(plan, records, 56)
        assert len(spans) == 56*(end-first) and sum(b-a for a, b in spans) == delta
        windows.extend(spans)
        remaining = kept[:n-(end-first)]
        result = compare_stop(limit, windows, remaining, count+delta, targets[end:])
        check_destination(end, full, len(remaining), count+delta, result)
        interiors = [runs for _, _, tag, _, runs in remaining if tag.endswith("-interior")]
        print("Distinct", count+delta, "gaps", len(remaining), "interiors", len(interiors),
              "interior runs", sum(interiors), "SHA-256", result, flush=True)
    if save_base:
        with save_base.open("xb") as output:
            output.writelines(line for _, _, _, line, _ in base)
    if save:
        with save.open("xb") as output:
            output.writelines(line for _, _, _, line, _ in kept)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("stream", type=Path, help="ordered complement after the 49 first probes")
    parser.add_argument("--first", type=int, required=True, choices=sorted(BASES))
    parser.add_argument("--end", type=int, required=True, help="equal to --first for recovery alone")
    parser.add_argument("--logs", type=Path, nargs="+", default=[])
    parser.add_argument("--save", type=Path)
    parser.add_argument("--save-base", type=Path, help="also save the reconstructed starting checkpoint")
    args = parser.parse_args()
    recover(args.stream, args.first, args.end,
            (line for path in args.logs for line in path.read_text().splitlines()), args.save,
            save_base=args.save_base, streaming=any(path.is_fifo() for path in args.logs))
