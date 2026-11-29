#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
src=$(cd -- "${1:?usage: replay_bridge.sh generated-cubic-catalogue-directory}" && pwd)
(cd "$here"; sha256sum -c SHA256SUMS)
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
cd "$t"
for f in bridge_max bridge_each diamond_seed; do
 "${CXX:-c++}" -O3 -std=c++20 "$here/$f.cpp" -o "$f"
done
python3 "$here/bridge_input.py" "$src"
for n in 18 20; do
 ./bridge_max 1000000 <"bridged$n.g6" >"maxbridge$n.labels"
 PYTHONPATH="$here" python3 - "$src" "$n" >"bridge-each$n.in" <<'PY'
import sys
n = int(sys.argv.pop())
from census import edges, sides
for line in open(f'maxbridge{n}.labels'):
    g, *labels = line.split()
    f = list(map(int,labels))
    m = 3*n//2
    for u,v,_ in sorted(sides(*edges(g))):
        if abs(f[u]-f[v]) != m:
            print(g,u,v)
PY
 ./bridge_each 1000000 <"bridge-each$n.in" >"bridge-each$n.labels"
done
./diamond_seed 10000000 <"$src/remaining20.g6" >diamond-hard20.labels
python3 "$here/verify_structure.py" "$src" >replay.log
cmp replay.log "$here/verification.log"
cat replay.log
