"""Check a published probe-only restart backwards, without any native logs.

Reconstruct the return fields by integer arithmetic. Test the digests in
VERIFY-187.md before using them in a grouped caller run. Put the retired
interior records back in reverse order, checking both stops of every
published restart. This accounts for historical observations only. It
neither issues native work nor writes replacement logs.
"""
from argparse import ArgumentParser
from bisect import bisect_left
from hashlib import sha256
from pathlib import Path
import re

from check_div_gaps import record
from check_final_order import ENTRY, FINAL, clipped
from check_final_probes import PARTS, probe
from check_live_dispatch import replay
from check_paired_index import paired_index
from check_probe_lean import predictions, sample_clocks
from check_probe_replay import ORDER
from check_probe_resume import BASES, LATER, price
from check_probe_slices import address, cuts


def published():
    text = (Path(__file__).resolve().parents[3] / "VERIFY-187.md").read_text()
    return set(re.findall(r"`([0-9a-f]{64})`", text))


def sample_groups(end):
    """The first probes used sample numbers. Jobs 0 to 2 shared a log."""
    yield list(range(0, 196, 4))
    yield LATER[:3]
    for p in LATER[3:end]:
        yield [p]


def samples(end, hashes):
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
    assert len(replies) == 49+end
    return replies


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


def reverse(rows, limits, end, replies, final):
    for n in range(end, 0, -1):
        if n in BASES:
            compare(rows, limits, BASES[n])
        cuts = replies[LATER[n-1]]
        a, b = cuts[0][0], cuts[-1][1]
        assert b-a == price(n)-price(n-1)
        restore(rows, a, b, "sample", [(793, b-a)])
    for a, b, runs in final:
        assert a >= limits[0]
        restore(rows, a, b, "final", runs)
    compare(rows, limits, ((6787, 30753464378966719, ORDER[0]),
                            (72986, 30753464510429494, ORDER[1])))


def check(path, end):
    if not __debug__:
        raise RuntimeError("enable assertions")
    assert end in BASES
    hashes = published()
    replies = samples(end, hashes)
    final = list(final_interiors(hashes))
    print("Digest-matched predictions for", sum(map(len, replies.values())), "sample slices and",
          len(final)*PARTS, "final slices.", flush=True)
    machine = replay(replies)
    assert machine.records == list(predictions())
    assert [f"Sample {i} "+' '.join(map(str, row)) for i, row in enumerate(machine.calls)] == list(sample_clocks())
    digest = sha256(("\n".join(machine.records)+"\n").encode("ascii")).hexdigest()
    assert digest in hashes
    limits = [paired_index(full).steps for full in (False, True)]
    assert limits[1] == machine.clock()
    print("Grouped first halt", limits[1], "return stream SHA-256", digest, flush=True)
    rows = path.read_bytes().splitlines(keepends=True)
    reverse(rows, limits, end, replies, final)
    print("Checked", sum(k <= end for k in BASES), "published restarts and both original orders.",
          "No additional physical observations.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("stream", type=Path)
    parser.add_argument("--checkpoint", type=int, choices=sorted(BASES), required=True)
    args = parser.parse_args()
    check(args.stream, args.checkpoint)
