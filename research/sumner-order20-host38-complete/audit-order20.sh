#!/bin/sh
set -eu
base=$(CDPATH='' cd -- "${1:?required baseline source directory}" && pwd)
cd "$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"
sha256sum -c FILES.sha256 >/dev/null
(cd "$base" && sh replay.sh)
python3 census20.py | diff - full20-source/CENSUS20.log
python3 check-receipt20.py | diff - receipts/INDEPENDENT-AGGREGATES.log
python3 verify-high-multicore20.py receipts/TERMINAL-SHAPES.tsv receipts/OPEN38-L9-17.ndjson receipts/MULTICORE.log | diff - receipts/INDEPENDENT.log
python3 - <<'PY'
from collections import Counter
from pathlib import Path
import json
rows=[list(map(int,line.split())) for line in Path('full20-source/CENSUS20.log').read_text().splitlines()[:-1]]
assert [r[0] for r in rows]==list(range(2,20))
B=[r for r in rows if r[0]<=8 or r[0]>=18]; C=[r for r in rows if 9<=r[0]<=17]
assert all(a+f==2*q for _,u,a,f,q in rows)
assert tuple(sum(r[j] for r in rows) for j in range(1,5))==(823065,139354922608,216598,69677569603)
assert sum(r[4] for r in B)==31743290716 and sum(r[4] for r in C)==37934278887
term=list(map(json.loads,Path('receipts/OPEN38-L9-17.ndjson').read_text().splitlines()))
assert Counter(r['leaf'] for r in term)=={9:227,10:50,11:37,12:42,13:1}
n=37
def a(i,j): return 1<=(j-i)%n<=18
assert all(not a(i,i) and sum(a(i,j) for j in range(n))==18 for i in range(n))
assert all(a(i,j)!=a(j,i) for i in range(n) for j in range(i))
print('ORDER20 AUDIT: 69,677,569,603 reversal classes; 357 literal terminals closed; 38 sharp')
PY
