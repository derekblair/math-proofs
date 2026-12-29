"""Reconcile the later bit tests with both stops and the saved gap order.

Start from check_gap_order.py --end 49 --save. Rebuild the two original
tables from the serialized pieces, inserting the first probes back at
their original clocks. Check every ordered scan against the six-tape
replay. Only the separately validated native logs remove intervals.
"""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from pathlib import Path

from check_div_receipts import intervals, paired_index, short_gaps, uncovered
from check_order_tables import check_run_ends, decode, interior
from check_probe_slices import address, receipts
from check_sample_order import check
from check_scan_interiors import records


# Published predictions in VERIFY-187.md, in short then combined order.
TABLES = (
    ("99eb241103be4796aede9123e2dc616dc82fc6922d720bf53f6d4ef63e8c0656",
     "645a975ce0a2a06a9f0b5c5ce723f7d21cda2d4dea3d3cdf9452bf26f294340f"),
    ("9ea4d282bb3a74fc112d04040a01c35dd42ae8d1b31d7cf0e3558f19b627f2a8",
     "22190e54bfb631bcb6e0af317a47cf4e58105bbbdc367662c659d9cd36b43c0b"))
ORDER = ("61ad2e3a4b41b482bcedadbb6d71120fe7b90de0126baeb62ee2e3928fa72d48",
         "793aabd417fb90a51c68b45e77a989511126c48c1581e5616e8e3815a4d7bba1")


def prior(full):
    """Before either batch, rebuild the individual union from its constituents."""
    limit = paired_index(full).steps
    old = [(0, 10774942793723948), *intervals(full),
           *((i, i+len(words)) for i, words in short_gaps(full))]
    gaps = list(uncovered(limit, old))
    assert len(gaps) == (73035 if full else 6836)
    assert limit-sum(b-a for a, b in gaps) == (10774942933272340 if full else 10774942801809565)
    return limit, old, gaps


def bracketed(limit, windows, targets):
    """Check whole gaps directly, without computing the complementary list.

    The furthest end of a positive window starting before b must equal
    a (zero if none). This excludes any interior hit and accounts for
    a-1. If b is below the limit, a positive window must start at b.
    """
    if not __debug__:
        raise RuntimeError("enable assertions")
    positive = []
    for x, y in windows:
        assert 0 <= x <= y <= limit
        if x < y:
            positive.append((x, y))
    positive.sort()
    starts = {x for x, _ in positive}
    previous, furthest, j = -1, 0, 0
    for a, b in targets:
        if not previous < a < b <= limit:
            return False
        while j < len(positive) and positive[j][0] < b:
            furthest = max(furthest, positive[j][1])
            j += 1
        if furthest != a or (b != limit and b not in starts):
            return False
        previous = b
    return True


def recover(lines, gaps, scans, short):
    """Align every row with its maximal interval, with no blind zip truncation."""
    first = {address(4*k)[:2] for k in range(49)}
    assert len(first) == 49
    raw = iter(lines)
    stream = sha256()
    freq, runs = sha256(), sha256()
    common = []
    rows = []
    found = 0
    for j, (a, b) in enumerate(gaps):
        insert = (a, b) in first
        if insert:
            first.remove((a, b))
            body = f"T1:793*{b-a}/0"
            tag = "sample-interior"
        else:
            line = next(raw)
            stream.update(line)
            x, y, tag, body = line.decode("ascii").split(" ", 3)
            assert (int(x), int(y)) == (a, b)

        hist, r = decode(body)
        assert r.steps == b-a
        if not insert:
            rows.append((a, b, tag, line, r.count))
        if tag.endswith("-interior"):
            left, right, expected = scans[found]
            assert (left, right, expected) == (a, b, interior(body))
            assert r.count == len(expected)
            check_run_ends(body, b-a, expected)
            assert tag == ("sample-" if found < 196 else
                           "product-" if found < 10094 else "final-")+"interior"
            found += 1
        if j+1 == short:
            assert not first and found == 600 and stream.hexdigest() == ORDER[0]
        bins = ",".join(f"{z}*{n}" for z, n in sorted(hist.items()))
        f = f"{a} {b} {bins}.\n"
        g = f"{a} {b} {r.count} {r.first} {r.last}.\n"
        if j < short:
            freq.update(("PairedFrequency 2 "+f).encode())
            runs.update(("PairedGapRuns 2 "+g).encode())
            common.append((f, g))
            if j+1 == short:
                assert (freq.hexdigest(), runs.hexdigest()) == TABLES[0]
                for x, y in common:
                    freq.update(("PairedFrequency 49 "+x).encode())
                    runs.update(("PairedGapRuns 49 "+y).encode())
        else:
            freq.update(("PairedFrequency 49 "+f).encode())
            runs.update(("PairedGapRuns 49 "+g).encode())
    assert next(raw, None) is None and not first and found == len(scans)
    assert stream.hexdigest() == ORDER[1]
    assert (freq.hexdigest(), runs.hexdigest()) == TABLES[1]
    return rows


def rebuild(path):
    if not __debug__:
        raise RuntimeError("enable assertions")
    prior_sets = [prior(full) for full in (False, True)]
    short, long = [item[2] for item in prior_sets]
    assert short == long[:len(short)]
    scans = records(True)
    assert records(False) == scans[:600]
    with path.open("rb") as source:
        rows = recover(source, long, scans, len(short))
    assert len(rows) == 72986
    print("Recovered both tables and matched", len(scans), "interiors,",
          sum(len(r) for _, _, r in scans), "ordered runs", flush=True)
    return prior_sets, rows


def retained(rows, remove):
    pending = set(remove)
    for a, b, tag, line, count in rows:
        if (a, b) in pending:
            assert tag == "sample-interior" and count == 1
            assert interior(line.decode("ascii").split(" ", 3)[3]) == ((793, b-a),)
            pending.remove((a, b))
        else:
            yield a, b, tag, line, count
    assert not pending


def audit(data, old_lines, new_lines, end, save=None, *, final_lines=(), final_end=0):
    from check_final_receipts import reconcile

    if not __debug__:
        raise RuntimeError("enable assertions")
    prior_sets, rows = data
    later_ids = [p for p in range(196) if p % 4]
    remove = {address(p)[:2] for p in later_ids[:end]}
    assert len(remove) == end
    kept = list(retained(rows, remove))
    final_spans, final_remove = [], set()
    if final_end or final_lines:
        kept, final_spans, final_remove, counts = reconcile(
            paired_index(True), kept, final_lines, final_end)
        assert all(a >= prior_sets[0][0] for a, _ in final_spans)
        print("Final probes", final_end, "page, vector, bit pairs and scalar steps", counts,
              "added", sum(b-a for a, b in final_spans))
    for full, (limit, old, gaps) in enumerate(prior_sets):
        first, later, lanes = receipts(full, old_lines, new_lines, end)
        # All 147 later jobs are whole gaps after the first probes.
        # Recheck just the unused suffix against the actual new slices.
        submitted = [*old, *first]
        targets = [address(p)[:2] for p in later_ids]
        assert bracketed(limit, submitted, targets)
        before = list(uncovered(limit, submitted))
        extra = later + (final_spans if full else [])
        selected = remove | (final_remove if full else set())
        issued = [*submitted, *extra]
        assert bracketed(limit, issued, targets[end:])
        assert not bracketed(limit, issued, targets[end-1:end])
        after = list(uncovered(limit, issued))
        assert before == [(a, b) for a, b, *_ in rows[:len(gaps)-49]]
        assert len(after)+len(selected) == len(before) and selected.issubset(before)
        assert after == [pair for pair in before if pair not in selected]
        subset = kept[:len(after)]
        assert after == [(a, b) for a, b, *_ in subset]
        missing = sum(b-a for a, b in after)
        added = sum(b-a for a, b in extra)
        assert added == sum(b-a for a, b in selected) == sum(b-a for a, b in before)-missing
        assert sum(b-a for a, b in first) == 19978521577157154
        digest, groups, lengths = sha256(), Counter(), Counter()
        for a, b, tag, line, n in subset:
            digest.update(line)
            groups[tag] += 1
            lengths[min(n, 3)] += 1
        print("Terms", 49 if full else 2, "native slices", len(first), "+", len(later),
              "new page, vector, bit pairs", lanes)
        print("Added", added, "distinct", limit-missing, "missing", missing,
              "gaps", len(after), "first", after[0], "shortest", min(b-a for a, b in after))
        print("Groups", sorted(groups.items()), "runs", sum(r[-1] for r in subset),
              "run classes", sorted(lengths.items()))
        print("Interior runs", sum(n for _, _, t, _, n in subset if t.endswith("-interior")),
              "SHA-256", digest.hexdigest(), flush=True)
    assert len(kept) == 72986-end-final_end
    samples = check((line.decode("ascii") for _, _, _, line, _ in kept), remove)
    print("Matched sample gaps, positions", samples,
          "sample interior positions left", sum(b-a for a, b, t, *_ in kept if t == "sample-interior"))
    if save is not None:
        with save.open("xb") as output:
            output.writelines(r[3] for r in kept)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("stream", type=Path)
    parser.add_argument("--first-logs", type=Path, nargs="+", required=True)
    parser.add_argument("--later-logs", type=Path, nargs="+", required=True)
    parser.add_argument("--end", type=int, required=True)
    parser.add_argument("--save", type=Path)
    parser.add_argument("--final-logs", type=Path, nargs="+", default=[])
    parser.add_argument("--final-end", type=int, default=0)
    args = parser.parse_args()
    if bool(args.final_logs) != bool(args.final_end):
        parser.error("supply --final-logs and --final-end together")

    def read(paths):
        return [line for f in paths for line in f.read_text().splitlines()]

    audit(rebuild(args.stream), read(args.first_logs), read(args.later_logs), args.end, args.save,
          final_lines=read(args.final_logs), final_end=args.final_end)
