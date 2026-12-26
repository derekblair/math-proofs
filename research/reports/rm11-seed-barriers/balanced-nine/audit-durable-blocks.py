"""Independently verify a sealed checkpoint and its exact block concatenation."""
import hashlib
from pathlib import Path
import re
import sys
d=Path(sys.argv[1])
s=d/"sealed"
for line in (s/"hashes").read_text().splitlines():
    h,n=line.split()
    assert hashlib.file_digest(open(s/n,"rb"),"sha256").hexdigest()==h,n
blocks=sorted(s.glob("block-*"))
whole=hashlib.sha256()
rows=tests=live=0
for block in blocks:
    got=0
    with block.open("rb") as f:
        for line in f:
            assert line.startswith(b"pin ") and line.endswith(b"\n")
            whole.update(line)
            got+=1
    output=(d/(block.name+".log")).read_text().splitlines()
    r,t,l=map(int,re.fullmatch(r"terminal 12 0 rows (\d+) tests (\d+) live (\d+)",output[-1]).groups())
    assert r==got and t>=l==len(output)-1 and all(line.startswith("mean 12 ") for line in output[:-1])
    rows+=r
    tests+=t
    live+=l
assert whole.hexdigest()==hashlib.file_digest(open(s/"pins","rb"),"sha256").hexdigest()
assert rows==int((s/"orbit").read_text().strip().split()[-1])
print(f"terminal {len(blocks)} blocks; rows {rows} tests {tests} live {live}")
