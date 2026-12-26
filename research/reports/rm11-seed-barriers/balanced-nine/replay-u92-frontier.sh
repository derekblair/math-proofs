#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
cd "$dir"
python3 "$src/u92-coordinate-control.py"
for unit in projection-signed projection-lazy projection-hist projection-endpoints q19-equal-weights q19-late q20-double-pairs;do
  g++ -O3 -std=c++20 "$src/u92-$unit.cpp" -o "$unit"
done
./projection-hist >u92-projection-hist.log
python3 "$src/u92-projection-profiles.py" >profile.log
./projection-endpoints | tee endpoint.log
grep -Fxq 'w=21 cost=0 shapes=192 layouts=192 unsigned=0 opposite-masks=0' endpoint.log
./q20-double-pairs
./q19-equal-weights
./q19-late 42
python3 -u - "$src" <<'PY'
import subprocess,sys
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
src=Path(sys.argv[1])
omit={19:{4,42},20:{2,6},21:set(range(12))-{4}}
def read(out,case):
    p,k=out.strip().splitlines()
    x=p.split();t=k.split()
    assert x[0]=='phase-test' and x[2:]==['shared-parity','0','full','0'],out
    assert case==tuple(map(int,[t[1],*t[3:7],*t[8:12]])),out
    assert int(t[t.index('topology')+1])>0,out
def key(line):
    t=line.split()
    return tuple(map(int,[t[1],*t[3:7],*t[8:12]]))
record={}
for f in sorted(src.glob('u92-recorded-q*.log')):
    rows=f.read_text().splitlines()
    assert len(rows)%2==0
    for p,k in zip(rows[::2],rows[1::2]):
        c=key(k);assert c not in record
        read(p+'\n'+k,c)
        record[c]=True
def run(c):
    solver='./projection-lazy' if c[0]==19 else './projection-signed'
    r=subprocess.check_output([solver,*map(str,c)],text=True)
    read(r,c)
    return r
with ThreadPoolExecutor(max_workers=4) as p:
    n=0
    for q,expected in [(6,1),(7,1),(8,1),(9,1),(10,9),(11,58),(12,88),(13,140),(19,51),(20,8),(21,12)]:
        cases=[tuple(map(int,x.split())) for x in Path(f'q{q}-u92-explore.txt').read_text().splitlines()]
        assert len(cases)==expected and len(set(cases))==expected
        selected=[c for i,c in enumerate(cases) if i not in omit.get(q,set())]
        assert all(c in record for c in selected)
        for s in p.map(run,selected):
            print(s,end='')
            n+=1
        print(f'q={q} COMPLETE: {len(selected)} generic profiles, others handled separately')
assert n==355
print('COMPLETE: all recorded endpoints and q=6 to 13')
PY
