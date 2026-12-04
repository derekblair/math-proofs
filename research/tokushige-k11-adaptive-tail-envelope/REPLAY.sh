#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256 >&2
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
for t in adaptive adaptive-literal; do
 g++ -O3 -std=c++17 "$t.cpp" -o "$w/$t"
 "$w/$t" | diff -u EXACT.log -
done
python3 - <<'PY'
from pathlib import Path
A=[tuple(map(int,l.split())) for l in Path('EXACT.log').read_text().splitlines()]
assert len(A)==19 and [x[0] for x in A]==list(range(4,23))
m=1728*5184**2;b=sum(x[3] for x in A)
assert (m,b,m-b)==(46438023168,42457339314,3980683854)
PY
