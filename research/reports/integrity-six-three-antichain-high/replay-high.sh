#!/usr/bin/env bash
# Full exact replay. The largest streams take substantial CPU time.
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
low="$here/../integrity-six-three-antichain-low"
out="${1:-$(mktemp -d)}"
mkdir -p "$out"
out="$(cd "$out" && pwd)"
cp "$low"/*.py "$low"/*.cpp "$low"/*.inc "$low"/inputs.sha256 "$low"/replay.sh "$out/"
cp "$here"/*.cpp "$out/"
cd "$out"
bash replay.sh  # generates and verifies exact inputs, then rechecks 15–20
for src in signature-jump signature-envelope-high floor; do
  "${CXX:-g++}" -O3 -std=c++17 "$src.cpp" -o "$src"
done
./signature-jump 109000000 33 0 21 0 0 558 >raw.log 2>raw.progress
grep -Eq '^prefix 109000000 .* cross 0 path 1 34 49 174 300 382 510$' raw.progress
./signature-envelope-high 2100000000 30 0 21 0 1 25 >env-1to25.log 2>env-1to25.progress
grep -Eq '^calls 1807262059 capped 0 .* wide 0 .* cross probes 0$' env-1to25.log
./floor 1200000000 30 0 21 0 25 34 >floor-25to34.log 2>floor-25to34.progress
grep -Eq '^calls 392428363 capped 0 .* wide 0 .* cross probes 0$' floor-25to34.log
./floor 1200000000 30 0 21 0 34 50 >floor-34to50.log 2>floor-34to50.progress
grep -Eq '^calls 420714890 capped 0 .* wide 0 .* cross probes 0$' floor-34to50.log
./floor 1200000000 30 0 21 0 50 558 >floor-50to558.log 2>floor-50to558.progress
grep -Eq '^calls 593233707 capped 0 .* wide 0 .* cross probes 0$' floor-50to558.log
printf 'Verified replay output: %s\n' "$out"
