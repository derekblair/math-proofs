#!/usr/bin/env python3
import json
import sys
from collections import Counter
want = (
    {
        "r14-x-q-out": 3775657, "r14-x-q-in": 1631905, "r14-x-chain": 3775657,
        "r13-inner-in": 1591781, "r13-outer-in": 1378277, "r13-outer-out": 3328473,
        "r13-b2+": 3328473, "r13-b2-": 1378277,
    },
    {
        "q-three-single": 3775657, "q-b2-leaf": 3775657, "q-b3-star": 3775657,
        "q-b3-path": 3328473, "r-two-single": 3775657, "r-b2+": 3775657, "r-b2-": 1631905,
    },
)
def load(p):
    *raw, summary = [json.loads(line) for line in open(p)]
    rows = {a["index"]:a for a in raw}
    assert len(raw) == len(rows) == summary["rows"] == 661
    return rows, summary
prev, sp = load(sys.argv[1])
uncovered = 50711819
for p, expected in zip(sys.argv[2:], want, strict=True):
    cur, sc = load(p)
    assert prev.keys() == cur.keys()
    assert {k:v for k,v in sp.items() if k != "gainHeads"} == {k:v for k,v in sc.items() if k != "gainHeads"}
    assert all(sc["gainHeads"][k] == v for k,v in sp["gainHeads"].items())
    assert {k:v for k,v in sc["gainHeads"].items() if k not in sp["gainHeads"]} == expected
    changes = Counter()
    for i, a in prev.items():
        b = cur[i]
        if a == b:
            continue
        assert {k:v for k,v in a.items() if k not in ("head2","fork2")} == {k:v for k,v in b.items() if k not in ("head2","fork2")}
        assert a["head2"] is None and a["fork2"] == 0
        assert b["shape"] == "16" and b["head2"] in expected and b["fork2"] >= 0
        assert b["weight"] >= b["fork2"] and b["case"] == -1
        changes[b["head2"]] += b["fork2"]
    assert changes == expected
    gain = sum(changes.values())
    uncovered -= gain
    print(json.dumps({"gains": changes, "gain": gain, "residual": uncovered}, sort_keys=True))
    prev, sp = cur, sc
assert uncovered == 6684656
