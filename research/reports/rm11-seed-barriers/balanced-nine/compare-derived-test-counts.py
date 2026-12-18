"""Compare independently derived candidate quotas with terminal invocations."""
import json
from pathlib import Path
import re
import sys

manifest = Path(sys.argv[1])
root = Path(sys.argv[2]) if len(sys.argv) == 3 else Path(".")
seen = set()
rows = calls = 0
for line in manifest.read_text().splitlines():
    p, row_label, r, test_label, t, quota_label, *counts = line.split()
    assert (row_label, test_label, quota_label) == ("rows", "tests", "quota")
    key = Path(p).parents[1].name
    match = re.fullmatch(r"(\d+)-(10|11|12)-(\d+)-(\d+)-m31-right-three-planes", key)
    assert match and key not in seen, line
    chart, k, residue, count = map(int, match.groups())
    assert 0 <= residue < count and count & (count - 1) == 0
    assert len(counts) == 13 - k and sum(map(int, counts)) == int(t)
    terminal = (root / "k10-12" / "results" / (key + ".log")).read_text().splitlines()[-1]
    recorded = re.fullmatch(r"terminal 12 0 rows (\d+) tests (\d+) live (\d+)", terminal)
    assert recorded and recorded.groups()[:2] == (r, t), (line, terminal)
    seen.add(key)
    rows += int(r)
    calls += int(t)
assert seen
print(json.dumps({"residues": len(seen), "rows": rows, "derived_calls": calls}))
