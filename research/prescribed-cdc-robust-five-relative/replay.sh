#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
base=../prescribed-cdc-robust-five
w=$(mktemp -d); trap 'rm -rf "$w"' EXIT
"${CXX:-c++}" -O3 -std=c++20 "$base/fast.cpp" -o "$w/fast"
"$w/fast" 10000 "$w/states.txt" 2>&1 | diff -u "$base/FAST.log" -
(cd "$w"; sha256sum -c "$OLDPWD/$base/STATES.sha256")
"${CXX:-c++}" -O3 -std=c++20 relative.cpp -o "$w/relative"
"$w/relative" "$w/states.txt" "$w/relative-ghosts.txt" 2>&1 | diff -u RELATIVE.log -
diff -u RELATIVE-GHOSTS.txt "$w/relative-ghosts.txt"
python3 relative_orbit.py | diff -u ORBIT.log -
python3 relative_orbit.py RELATIVE-GHOSTS.txt | diff -u RELATIVE-AUDIT.log -
python3 demand_gadgets.py | diff -u DEMAND-GADGETS.log -
export LEAN_PATH="$w:${LEAN_PATH:-}"
for f in CutSemantics FluxSemantics Tripod ClosureBridge; do
  (cd "$base"; "${LEAN:-lean}" -o "$w/$f.olean" "$f.lean" >/dev/null)
done
{ "${LEAN:-lean}" RelativeBridge.lean; "${LEAN:-lean}" RelativeRows.lean; } | diff -u LEAN.log -
