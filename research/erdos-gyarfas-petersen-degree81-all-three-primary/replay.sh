#!/usr/bin/env bash
# A cold replay regenerates both gauge and symmetry data; no stored matrix is trusted.
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
"${CXX:-c++}" -std=c++17 -O3 check.cc -o "$tmp/check"
for i in 1 11 12; do
  python3 make_input.py "$i" > "$tmp/$i.in"
done
python3 orbit_count.py > "$tmp/orbits"
for i in 1 11 12; do
  ("$tmp/check" < "$tmp/$i.in" > "$tmp/$i.out") &
  pid[$i]=$!
done
for i in 1 11 12; do
  wait "${pid[$i]}"
done
python3 - "$tmp" <<'PY'
from pathlib import Path
import re
import sys
p=Path(sys.argv[1])
orbit={int(i):int(n) for i,k,n in
       (row.split() for row in (p/'orbits').read_text().splitlines())}
assert set(orbit)=={1,11,12}
expected={i:tuple(vals) for i,*vals in (map(int,row.split()) for row in Path('EXPECTED.txt').read_text().splitlines())}
for i,n in orbit.items():
    out=(p/f'{i}.out').read_text().splitlines()
    assert len(out)==1,out[:20]
    m=re.fullmatch(r'range 1 43046721 reps (\d+) scale4 (\d+) scale8 (\d+) holdouts 0 digest (\d+)',out[0])
    assert m and int(m[1])==n and int(m[2])+int(m[3])==n,(i,out[0])
    assert tuple(map(int,m.groups()))==expected[i],(i,out[0])
    print(i,out[0])
PY
