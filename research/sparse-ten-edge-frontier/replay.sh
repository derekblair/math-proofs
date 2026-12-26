#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
sha256sum -c SOURCE.sha256
cmp P11-INV.log ../sparse-p11-k5-same-input-isolation/INV.log
c++ -O3 -std=c++17 -Wall -Wextra -Werror ten-labeled-census.cpp -o "$d/census"
"$d/census" > "$d/labeled"
diff -u TEN-LABELED-CENSUS.log "$d/labeled"
python3 quotient-census.py > "$d/inventory"
diff -u TEN-ALL-SIX.log "$d/inventory"
python3 root-controls.py > "$d/root"
diff -u ROOT-REPLAY.log "$d/root"
node mask-control.js > "$d/mask"
grep '^{' mask-REPLAY.log | diff -u - "$d/mask"
echo TEN-EDGE-FRONTIER-EXACT-REPLAY-PASS
