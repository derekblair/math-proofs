"""Audit split division probes against the last indexed pass and ordered gaps."""
from check_div_gaps import record
from check_final_order import check as check_order
from check_final_probes import ENTRY, FINAL, PARTS, probe, requests, suffix
from check_order_tables import interior
from check_scan_interiors import append


def validate(lines, end):
    """Check every native slice with the closed-form tape lengths.

    Include the scalar tail only after a separate literal replay. Retain the
    words in order, including the join inside the first run on rewinds.
    """
    if not __debug__:
        raise RuntimeError("enable assertions")
    assert 0 <= end <= 4
    lines = iter(lines)
    spans, removed = [], {}
    pages = vectors = bits = issued = 0
    for k in range(end):
        r = probe(k)
        src = 3 if r.scan % 2 else 1
        for j, (key, data, want) in zip(range(PARTS), requests(r), strict=True):
            a, b = r.cut(j), r.cut(j+1)
            assert b > a and (a == r.left if j == 0 else a == spans[-1][1])
            assert key == (r.p, j, a, b)
            assert tuple(map(int, data.split())) == (
                b-a, r.scan, src, src+1, 4-src, 5-src, 793, *r.shape(a), -1, -1)
            assert want == (b-a, r.scan, 793, *r.shape(b))
            assert next(lines, None) == record(key, want), (r.p, j)
            spans.append((a, b))
            n, rem = divmod(b-a, 8192)
            v, t = divmod(rem, 256)
            pages += n
            vectors += v
            bits += t
        assert spans[-1][1] == r.split
        words = suffix(r)
        assert next(lines, None) == " ".join(map(str, ("Suffix", r.p, r.split, r.right, *words)))
        runs = [(793, r.split-r.left)]
        if words:
            spans.append((r.split, r.right))
            issued += len(words)
            for z in words:
                append(runs, z, 1)
        assert spans[-1][1] == r.right
        removed[r.left, r.right] = tuple(runs)
    assert next(lines, None) is None and len(removed) == end
    total = sum(b-a for a, b in spans)
    assert total == sum(b-a for a, b in removed) == pages*8192+vectors*256+bits+issued
    return spans, removed, (pages, vectors, bits, issued)


def reconcile(trace, rows, lines, end):
    """The short stop has no final division. Check only the full trace here."""
    assert list(trace.column_passes())[-1] == (ENTRY, FINAL)
    spans, removed, counts = validate(lines, end)
    def final_rows(items):
        return (line.decode("ascii") for _, _, tag, line, _ in items if tag.startswith("final-"))

    count, stats = check_order(final_rows(rows))
    pending = dict(removed)
    kept = []
    for row in rows:
        a, b, tag, line, run_count = row
        if (a, b) in pending:
            runs = pending.pop((a, b))
            assert tag == "final-interior" and run_count == len(runs)
            assert interior(line.decode("ascii").split(" ", 3)[3]) == runs
        else:
            kept.append(row)
    assert not pending
    left, remaining = check_order(final_rows(kept), set(removed))
    assert left+end == count
    assert remaining["positions"] + sum(b-a for a, b in spans) == stats["positions"]
    print("Final division", count, "gaps checked", sorted(stats.items()),
          "remaining", left, sorted(remaining.items()))
    return kept, spans, set(removed), counts
