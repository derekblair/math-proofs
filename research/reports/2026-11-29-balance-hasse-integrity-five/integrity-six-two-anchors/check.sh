#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cp ./*.py ./*.cpp "$out"
cd "$out"
python3 local-types.py
python3 robust-graph.py
g++ -std=c++17 -O3 fibre-majority.cpp -o fibre
./fibre 0
./fibre 1
python3 gap-audit.py
g++ -std=c++17 -O3 verygood-full.cpp -o classify
g++ -std=c++17 -O3 ordered-exact.cpp -o ordered
g++ -std=c++17 -O3 anti-stream-resume.cpp -o incomparable
./classify 1 20000000 > ordered-shape.out
cat ordered-shape.out
grep -q 'calls 18680284 capped 0 max n 34 depth 9 low 1848391 vg 14838390 chain 0 residual 1993503' ordered-shape.out
./ordered 1993503 1 > ordered.out
tail -1 ordered.out
grep -q 'checked 1993503 miss 0' ordered.out
./incomparable 68000000 0 > anti0.out
./incomparable 118000000 68000000 > anti1.out
./incomparable 120000000 118000000 > anti2.out
for f in anti?.out; do tail -1 "$f"; done
python3 - <<'PY'
from pathlib import Path
def parse(p):
    t=Path(p).read_text().splitlines()[-1].split()
    return {a:int(b) for a,b in zip(t[::2],t[1::2])}
r=[parse(f'anti{i}.out') for i in range(3)]
assert [(x['start'],x['nodes']) for x in r]==[(0,68000000),(68000000,118000000),(118000000,118941800)]
tot={k:sum(x[k] for x in r) for k in ('<=14','vg','anchor','wrong','pair','miss')}
assert tot=={'<=14':5194803,'vg':89454587,'anchor':11442829,'wrong':1224886,'pair':11624695,'miss':0}
assert sum(tot.values())==118941800
print('Incomparable total',tot)
PY
