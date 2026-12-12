#!/usr/bin/env python3
import hashlib, json, sys
from pathlib import Path
if not __debug__:
    raise RuntimeError("keep assertions enabled")
root, mf, intervals = map(Path, sys.argv[1:])
lines=mf.read_bytes().splitlines(keepends=True)
rows=[json.loads(s) for s in lines]
AB=[tuple(map(int,l.split())) for l in intervals.read_text().splitlines()]
lo=AB[0][0]; hi=AB[-1][1]
assert len(rows)==hi-lo==len({r['id'] for r in rows})
assert [r['i'] for r in rows]==[r['rank'] for r in rows]==list(range(lo,hi))
for a,b in AB:
    d=json.loads((root/f"s1-{a}-{b}.done.json").read_bytes())
    assert [a,b]==[d["key"]["lo"],d["key"]["hi"]]
    assert d["manifestSHA256"]==hashlib.sha256(b"".join(lines[a-lo:b-lo])).hexdigest()
print(json.dumps(dict(lo=lo,hi=hi,charts=len(rows),completeManifestSHA=hashlib.sha256(mf.read_bytes()).hexdigest(),
                      allRangeDigestsAgree=True),sort_keys=True))
