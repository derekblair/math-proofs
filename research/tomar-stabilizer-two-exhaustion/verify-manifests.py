#!/usr/bin/env python3
import collections
import hashlib
import json
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("keep assertions enabled")
manifest, receipt_dir = map(Path, sys.argv[1:3])
lines = manifest.read_bytes().splitlines(keepends=True)
out = [json.loads(x) for x in lines]
master = [json.loads(x) for x in Path("S2-MASTER.log").read_bytes().splitlines()]
assert len(out) == 62643 == len({x["id"] for x in out})
assert [x["rank"] for x in out] == [x["i"] for x in out] == list(range(62643))
assert collections.Counter(tuple(x["packet"]) for x in out) == {
    tuple(x["packet"]): x["n"] for x in master
}
assert len(master) == 2847 and sum(x["literal"] for x in master) == 493448
assert all(x["automorphism"] == 2 for x in master)
for s in Path("RANGES.txt").read_text().splitlines():
    a, b = map(int, s.split())
    receipt = json.loads((receipt_dir / f"s2-{a}-{b}.done.json").read_bytes())
    assert (a, b) == (receipt["key"]["lo"], receipt["key"]["hi"])
    assert hashlib.sha256(b"".join(lines[a:b])).hexdigest() == receipt["manifestSHA256"]
print(json.dumps(dict(masterRecords=len(master),charts=len(out),allRangeManifestDigests=True)))
