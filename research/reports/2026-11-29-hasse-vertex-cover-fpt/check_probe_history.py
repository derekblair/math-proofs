"""Check a published probe-only restart backwards, optionally using saved logs.

Reconstruct the return fields by integer arithmetic. Test the digests in
VERIFY-187.md before using them in a grouped caller run. Put the retired
interior records back in reverse order, checking both stops of every
published restart. With --combined, bind each receipt since restart 66
to its probe, then check the unions with the zero words and completed
point move. Restart 78 has separate stops before and after the first
point copy. All later combined receipts include that copy. Separate
product receipts include the named multiplication probes. After
restart 81 both product scans are part of every combined stop.
With --initial or --native, check the supplied bytes against the
digest-matched predictions and use those returns in the grouped run.
With --final-logs, check all three final division logs and their
scalar suffixes against both the tape replay and the indexed words.
For a combined restart, --point, --copy and --product accept the
caller's saved logs for the corresponding operations. Each supplied
operation must cover exactly the scans published by that checkpoint.
This accounts for historical observations only. It neither
issues native work nor writes replacement logs.
"""
from argparse import ArgumentParser
from bisect import bisect_left
from hashlib import sha256
from pathlib import Path
import re

import check_product_probe as product
from check_div_gaps import record
from check_final_order import ENTRY, FINAL, clipped
from check_final_probes import PARTS, probe
from check_final_receipts import validate as validate_final
from check_live_dispatch import native_rows, replay
from check_paired_index import paired_index
from check_point_copy import completed_copy, receipts as copy_receipts
from check_probe_lean import predictions, sample_clocks
from check_probe_replay import ORDER
from check_probe_resume import BASES, LATER, price
from check_probe_slices import address, cuts
from check_zero_union import (LEFT, RIGHT, W, completed_move, point_receipts,
                              reconcile, recover)

VERIFY = Path(__file__).resolve().parents[3] / "VERIFY-187.md"
FIRST_COMBINED = 66
COPY_RESTART = 78
PRODUCT_RESTART = 81


def published(text=None):
    if text is None:
        text = VERIFY.read_text()
    return set(re.findall(r"`([0-9a-f]{64})`", text))


def stop_rows(kind, stops):
    for label, (count, gaps, digest) in zip(("two terms", "first halt"), stops, strict=True):
        yield f"| {kind}, {label}, {count:,} positions, {gaps:,} gaps | `{digest}` |"


def receipt_tables(text, end):
    """Require a unique section and the named records at both stops."""
    assert FIRST_COMBINED <= end <= len(LATER)
    sections = re.split(r"(?m)^#{1,3} ", text)
    native, combined = {}, {}
    for n in range(FIRST_COMBINED, end+1):
        p = LATER[n-1]
        heading = (f"Reproducing restart {n}" if n == FIRST_COMBINED
                   else f"Probe {p} and restart {n}")
        matches = [i for i, section in enumerate(sections) if section.startswith(heading+"\n")]
        assert len(matches) == 1, heading
        i = matches[0]
        rows = [row for row in sections[i].splitlines()
                if row.startswith(("| Native probe ", "| Probe-only,", "| Combined,", "| With copy,",
                                   "| With product,"))]
        if n == FIRST_COMBINED:
            # The final native record of the 23-probe batch is in the preceding table.
            assert i > 0 and sections[i-1].startswith("Probes ")
            rows[:0] = [row for row in sections[i-1].splitlines()
                        if row.startswith(f"| Native probe {p} |")]
        assert len(rows) == 5, heading
        native[p] = rows[0]
        stops = ((count, gaps, digest) for gaps, count, digest in BASES[n])
        assert rows[1:3] == list(stop_rows("Probe-only", stops)), heading
        label = ("With product" if n > PRODUCT_RESTART else
                 "With copy" if n > COPY_RESTART else "Combined")
        assert all(row.startswith(f"| {label},") for row in rows[3:]), heading
        combined[n] = rows[3:]
    return native, combined


def copy_table(text, rows):
    """Bind the fork, the two restores and both post-copy records to their section."""
    section, = (s for s in re.split(r"(?m)^#{1,3} ", text) if s.startswith("First point copy\n"))
    table = [s for s in section.splitlines() if s.startswith(("| Native ", "| Complete copy ", "| With copy,"))]
    cut = next(i+1 for i, row in enumerate(rows) if int(row.split()[3]) == 5)
    assert copy_receipts(rows[:cut], W)[0] == W+1
    assert copy_receipts(rows, W)[0] == 3*(W+1)
    assert len(table) == 5
    for name, part, line in zip(("Native fork", "Native restores", "Complete copy"),
                                (rows[:cut], rows[cut:], rows), table[:3], strict=True):
        assert line == f"| {name} | `{sha256(b''.join(part)).hexdigest()}` |"
    return table[3:]


def product_tables(text, end):
    """Bind product observations to the division restart used for each union."""
    sections = re.split(r"(?m)^#{1,3} ", text)
    tables = {}
    for p, (n, digest) in product.PUBLISHED.items():
        if n > end:
            continue
        heading = f"Product probe {p} at restart {n}\n"
        matches = [section for section in sections if section.startswith(heading)]
        assert len(matches) == 1 and n not in tables, heading
        rows = [row for row in matches[0].splitlines()
                if row.startswith(("| Native product ", "| With product,"))]
        assert len(rows) == 3 and rows[0] == f"| Native product probe {p} | `{digest}` |", heading
        tables[n] = rows[1:]
    return tables


def sample_groups(end):
    """The first probes used sample numbers. Jobs 0 to 2 shared a log."""
    yield list(range(0, 196, 4))
    yield LATER[:3]
    for p in LATER[3:end]:
        yield [p]


def samples(end, hashes, native=None):
    replies = {}
    for group in sample_groups(end):
        digest = sha256()
        for p in group:
            first = p % 4 == 0
            count = 32 if first else 56
            a, b, _, _, phase = address(p)
            points = iter(cuts(p, count))
            left, _ = next(points)
            assert left == a
            rows = []
            for j, (right, fields) in enumerate(points):
                key = p//4 if first else p, j, left, right
                result = right-left, phase, 793, *fields
                digest.update((record(key, result)+"\n").encode("ascii"))
                rows.append((left, right, phase, fields))
                left = right
            assert left == b and len(rows) == count and p not in replies
            replies[p] = rows
        assert digest.hexdigest() in hashes, group
        if native and len(group) == 1 and p in native:
            assert native[p] == f"| Native probe {p} | `{digest.hexdigest()}` |", p
    assert len(replies) == 49+end
    return replies


def logged_samples(replies, paths, *, initial=False):
    """Require complete probes and the last requested return, allowing archival gaps."""
    raw = bytearray()
    for path in paths:
        part = path.read_bytes()
        assert part.endswith(b"\n"), path
        raw.extend(part)
    logged = native_rows(raw.decode("ascii").splitlines(), initial=initial)
    if initial:
        assert list(logged) == list(range(0, 196, 4))
    else:
        assert next(reversed(logged)) == max(p for p in replies if p % 4)
    expected = bytearray()
    for p in logged:
        assert p in replies, p
        for j, (a, b, phase, fields) in enumerate(replies[p]):
            key = p//4 if initial else p, j, a, b
            expected.extend((record(key, (b-a, phase, 793, *fields))+"\n").encode("ascii"))
    assert raw == expected, "saved sample bytes differ from published predictions"
    return logged


def final_interiors(hashes):
    """Recover rewind words from factorial digits, including each short suffix."""
    for group in ((0, 1), (2,), (3,)):
        digest = sha256()
        for k in group:
            r = probe(k)
            for j in range(PARTS):
                a, b = r.cut(j), r.cut(j+1)
                result = b-a, r.scan, 793, *r.shape(b)
                digest.update((record((r.p, j, a, b), result)+"\n").encode("ascii"))
            a, b = r.left, r.right
            runs = list(clipped((a-ENTRY) % FINAL.stride, b-a))
            assert sum(n for _, n in runs) == b-a
            assert runs[0][0] == 793 and runs[0][1] >= r.split-a
            tail = [793]*(runs[0][1]-(r.split-a))
            tail.extend(z for z, n in runs[1:] for _ in range(n))
            assert len(tail) == b-r.split
            suffix = " ".join(map(str, ("Suffix", r.p, r.split, b, *tail)))
            digest.update((suffix+"\n").encode("ascii"))
            yield a, b, runs
        assert digest.hexdigest() in hashes, group


def logged_final(paths, hashes, predicted):
    """Recheck the four final interiors in the original two, one, one grouping."""
    lines = []
    for path, size in zip(paths, (2, 1, 1), strict=True):
        data = path.read_bytes()
        rows = data.decode("ascii").splitlines()
        assert len(rows) == size*(PARTS+1) and data == ("\n".join(rows)+"\n").encode("ascii")
        assert sha256(data).hexdigest() in hashes, path
        lines.extend(rows)
    _, removed, counts = validate_final(lines, 4)
    final = [(a, b, list(runs)) for (a, b), runs in removed.items()]
    assert final == predicted, "final division logs differ from indexed words"
    return final, counts[-1]


def bounds(row):
    a, b, _ = row.split(b" ", 2)
    return int(a), int(b)


def restore(rows, a, b, kind, runs):
    """A restored gap has an observed neighbor on either side."""
    assert a < b and sum(n for _, n in runs) == b-a
    i = bisect_left(rows, (a, b), key=bounds)
    assert 0 < i < len(rows) and bounds(rows[i-1])[1] < a and b < bounds(rows[i])[0]
    body = ",".join(f"{word}*{n}/0" for word, n in runs)
    rows.insert(i, f"{a} {b} {kind}-interior T1:{body}\n".encode("ascii"))


def compare(rows, limits, expected):
    """Check both prefix lengths, observed counts and byte digests."""
    assert len(rows) == expected[1][0]
    digest = sha256()
    last, missing, i = -1, 0, 0
    for limit, (n, count, target) in zip(limits, expected, strict=True):
        while i < n:
            a, b = bounds(rows[i])
            assert last < a < b <= limit
            missing += b-a
            digest.update(rows[i])
            last = b
            i += 1
        assert i == n and limit-missing == count and digest.hexdigest() == target
        assert i == len(rows) or limit <= bounds(rows[i])[0]


def compare_combined(rows, n, point, expected, *, copy=0, products=()):
    traces = [paired_index(full) for full in (False, True)]
    _, _, stops = reconcile(rows, BASES[n], LEFT, RIGHT, traces, point, copy, products)
    label = "With product" if products else "With copy" if copy else "Combined"
    assert expected == list(stop_rows(label, stops)), n


def reverse(rows, limits, end, replies, final, *, tables=None, point=0, post_copy=None,
            post_product=None):
    for n in range(end, 0, -1):
        if n in BASES:
            compare(rows, limits, BASES[n])
        if tables and n in tables:
            # Products were published separately at 79 and 81. Starting
            # at 82 the division table itself includes both of them.
            compare_combined(rows, n, point, tables[n],
                             copy=3*(W+1) if n > COPY_RESTART else 0,
                             products=product.PROBES if n > PRODUCT_RESTART else ())
        if n == COPY_RESTART and post_copy is not None:
            compare_combined(rows, n, point, post_copy, copy=3*(W+1))
        if post_product and n in post_product:
            compare_combined(rows, n, point, post_product[n], copy=3*(W+1),
                             products=tuple(product.completed(n)))
        cuts = replies[LATER[n-1]]
        a, b = cuts[0][0], cuts[-1][1]
        assert b-a == price(n)-price(n-1)
        restore(rows, a, b, "sample", [(793, b-a)])
    for a, b, runs in final:
        assert a >= limits[0]
        restore(rows, a, b, "final", runs)
    compare(rows, limits, ((6787, 30753464378966719, ORDER[0]),
                            (72986, 30753464510429494, ORDER[1])))


def point_logs(end, *, point=None, copy=None, products=None):
    """Use supplied returns only after comparing them with the published bytes."""
    def compare_log(path, expected):
        if path is None:
            return expected
        rows = path.read_bytes().splitlines(keepends=True)
        assert expected and rows == expected, path
        return rows

    move_rows = compare_log(point, completed_move())
    copy_rows = compare_log(copy, completed_copy() if end >= COPY_RESTART else None)
    scans = product.completed(end)
    if products is not None:
        logged = product.receipts(products)
        assert logged == scans, "product probes differ from the selected checkpoint"
        scans = logged
    return move_rows, copy_rows, scans


def check(path, end, *, combined=False, initial=None, later=None, point_log=None,
          copy_log=None, product_logs=None, final_logs=None):
    if not __debug__:
        raise RuntimeError("enable assertions")
    assert end in BASES
    text = VERIFY.read_text()
    native, tables = receipt_tables(text, end) if combined else ({}, {})
    hashes = published(text)
    replies = samples(end, hashes, native)
    final = list(final_interiors(hashes))
    print("Digest-matched predictions for", sum(map(len, replies.values())), "sample slices and",
          len(final)*PARTS, "final slices.", flush=True)
    if final_logs is not None:
        final, issued = logged_final(final_logs, hashes, final)
        print("Matched", len(final)*PARTS, "saved final returns and", issued, "suffix words", flush=True)
    if initial or later:
        logged = logged_samples(replies, initial, initial=True) if initial else {}
        if later:
            logged.update(logged_samples(replies, later))
        missing = sorted(replies.keys() - logged.keys())
        print("Using", sum(map(len, logged.values())), "logged sample returns and",
              sum(len(replies[p]) for p in missing), "reconstructed returns for probes", *missing,
              flush=True)
        replies.update(logged)
    supplied = any(x is not None for x in (point_log, copy_log, product_logs))
    if supplied and not combined:
        raise ValueError("point, copy and product logs require --combined")
    move, copy, products = None, None, {}
    point = 0
    if combined:
        move, copy, products = point_logs(end, point=point_log, copy=copy_log, products=product_logs)
        if supplied:
            print("Matched saved rows for move, copy and product:",
                  len(move) if point_log else 0, len(copy) if copy_log else 0,
                  sum(map(len, products.values())) if product_logs else 0, flush=True)
        point, _ = point_receipts(move, W)
    post_copy = copy_table(text, copy) if copy else None
    post_product = product_tables(text, end) if combined else {}
    if combined:
        # Recheck the historical zero words and show the current combined stop.
        recover(path, end, point, 3*(W+1) if copy else 0, tuple(products))
    machine = replay(replies, point=move, copy=copy,
                     product=product.Product(products) if products else None)
    assert machine.records == list(predictions())
    assert [f"Sample {i} "+' '.join(map(str, row)) for i, row in enumerate(machine.calls)] == list(sample_clocks())
    digest = sha256(("\n".join(machine.records)+"\n").encode("ascii")).hexdigest()
    assert digest in hashes
    limits = [paired_index(full).steps for full in (False, True)]
    assert limits[1] == machine.clock()
    print("Grouped first halt", limits[1], "return stream SHA-256", digest, flush=True)
    rows = path.read_bytes().splitlines(keepends=True)
    reverse(rows, limits, end, replies, final, tables=tables, point=point,
            post_copy=post_copy, post_product=post_product)
    if products:
        print("Matched", len(products), "product receipts and", 2*len(post_product),
              "product stops at restarts", *post_product)
    if post_copy:
        print("Matched both post-copy stops at restart", COPY_RESTART)
    if combined:
        print("Matched", len(native), "named native receipts and", 2*len(tables),
              "combined stops from restart", FIRST_COMBINED, "through", end)
    print("Checked", sum(k <= end for k in BASES), "published restarts and both original orders.",
          "No additional physical observations.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stream", type=Path)
    parser.add_argument("--checkpoint", type=int, choices=sorted(BASES), required=True)
    parser.add_argument("--combined", action="store_true",
                        help="also check zero words, move, copy and published product probes")
    parser.add_argument("--initial", type=Path, nargs="+", help="logs for all 49 initial probes")
    parser.add_argument("--native", type=Path, nargs="+",
                        help="ordered later logs including the last probe of this checkpoint")
    parser.add_argument("--final-logs", type=Path, nargs=3, metavar=("FIRST_TWO", "THIRD", "FOURTH"),
                        help="three native final division logs in their published grouping")
    parser.add_argument("--point", type=Path, help="complete first move log")
    parser.add_argument("--copy", type=Path, help="complete first copy log")
    parser.add_argument("--product", type=Path, nargs="+", help="all product logs at this restart")
    args = parser.parse_args()
    if args.combined and args.checkpoint < FIRST_COMBINED:
        parser.error("--combined requires a checkpoint of at least 66")
    if (args.point or args.copy or args.product) and not args.combined:
        parser.error("point, copy and product logs require --combined")
    check(args.stream, args.checkpoint, combined=args.combined, initial=args.initial, later=args.native,
          point_log=args.point, copy_log=args.copy, product_logs=args.product, final_logs=args.final_logs)
