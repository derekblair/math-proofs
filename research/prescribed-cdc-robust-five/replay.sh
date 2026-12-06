#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
"${CXX:-c++}" -O3 -std=c++20 fast.cpp -o "$w/fast"
"${CXX:-c++}" -O3 -std=c++20 paircheck.cpp -o "$w/paircheck"
"${CXX:-c++}" -O3 -std=c++20 literal_check.cpp -o "$w/literal"
"$w/fast" 10000 "$w/states.txt" 2>&1 | diff -u FAST.log -
tail -1 "$w/states.txt" | diff -u STATE-TOTAL.log -
(cd "$w"; sha256sum -c "$OLDPWD/STATES.sha256")
"$w/paircheck" "$w/states.txt" "$w/ghosts.txt" 2>&1 | diff -u PAIRCHECK.log -
diff -u GHOSTS.txt "$w/ghosts.txt"
"$w/literal" | diff -u LITERAL.log -
python3 audit.py "$w/states.txt" | diff -u AUDIT.log -
"${CXX:-c++}" -O3 -std=c++20 opcheck.cpp -o "$w/opcheck"
"$w/opcheck" 2>&1 | diff -u OPCHECK.log -
if [[ "${CHECK_ALTERNATE:-0}" == 1 ]]; then
  "${CXX:-c++}" -O3 -std=c++20 altcheck.cpp -o "$w/alt"
  "$w/alt" "$w/states.txt" 2>&1 | diff -u ALTCHECK.log -
fi
export LEAN_PATH="$w:${LEAN_PATH:-}"
{
  "${LEAN:-lean}" -o "$w/CutSemantics.olean" CutSemantics.lean
  "${LEAN:-lean}" -o "$w/FluxSemantics.olean" FluxSemantics.lean
  "${LEAN:-lean}" -o "$w/Tripod.olean" Tripod.lean
  for f in ClosureBridge.lean CutFrontier.lean GhostSizes.lean; do "${LEAN:-lean}" "$f"; done
} | diff -u LEAN.log -
