#!/usr/bin/env bash
set -euo pipefail
[[ $# == 2 || $# == 3 ]]
FIVE=$(realpath "$1"); FOUR=$(realpath "$2")
CACHE=
[[ $# != 3 ]] || CACHE=$(realpath "$3")
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
printf '%s  %s\n' 93e551b9961dec013617871ebb7d98cdf132e1a773df4ac742385e02d48635f3 "$FIVE" | sha256sum -c -
printf '%s  %s\n' 92d930731032481c203d5cfbc219245c15c658c5aa51ca550fbf0dfb8f203ac7 "$FOUR" | sha256sum -c -
D=$(mktemp -d)
trap 'rm -rf "$D"' EXIT
CXX=${CXX:-g++}
for x in GC-exact GC-audit GC-thin-restore-index GC-thin-refine GC-rich-refine EDGE-RICH-BACK-MARK EDGE-MONO-RICH-BACK; do
 "$CXX" -O3 -std=c++20 "$x.cpp" -o "$D/$x"
done
if [[ -n "$CACHE" ]]; then
 ln -s "$CACHE/profiles.txt" "$D/profiles.txt"
 ln -s "$CACHE/caps.txt" "$D/caps.txt"
else
 "$CXX" -O3 -std=c++20 lower.cpp -o "$D/lower"
 "$D/lower" "$FIVE" "$D/profiles.txt" "$D/caps.txt"
fi
python3 EDGE-SMALL-DATA.py "$FOUR" >"$D/small.txt"
recipe=$PWD
(cd "$D"; sha256sum -c "$recipe/INPUT.sha256")
"$D/GC-exact" "$D/small.txt" "$D/profiles.txt" "$D/caps.txt" 1 1 0  "$D/targets-lower.txt" "$D/thin-lower-ghosts-lower.txt" 2>"$D/diagnostic.log" | diff -u LOWER.log -
"$D/GC-thin-restore-index" "$FIVE" "$D/thin-lower-ghosts-lower.txt" "$D/thin-allowed-index.txt" | diff -u THIN-LOWER.log -
"$D/GC-thin-refine" "$D/small.txt" "$FIVE" "$D/thin-allowed-index.txt" "$D/thin-unresolved.txt" | diff -u THIN-REFINE.log -
test ! -s "$D/thin-unresolved.txt"
"$D/GC-audit" "$D/small.txt" >"$D/AUDIT.txt"
python3 literal.py "$D/small.txt" "$D/AUDIT.txt" | diff -u AUDIT.log -
"$D/EDGE-RICH-BACK-MARK" "$FIVE" "$D/targets-lower.txt" "$D/rich-coarse-ghosts.txt" "$D/rich-live-masks.txt" 2>"$D/RICH-MARK.log"
grep -E '^(cut-capped|start|reverse color|literal births|backtrace|DONE)' "$D/RICH-MARK.log" | diff -u RICH-MARK.log -
"$D/GC-rich-refine" "$D/small.txt" "$D/rich-live-masks.txt" "$D/rich-exact-targets.txt" | diff -u RICH-REFINE.log -
"$D/EDGE-MONO-RICH-BACK" "$FIVE" "$D/rich-exact-targets.txt" "$D/rich-exact-ghosts.txt" 2>"$D/RICH-EXACT.log"
grep -E '^(cut-capped|start|reverse color|literal births|DONE)' "$D/RICH-EXACT.log" | diff -u RICH-EXACT.log -
test ! -s "$D/rich-exact-ghosts.txt"
(cd "$D"; sha256sum -c "$recipe/DATA.sha256")
"${LEAN:-lean}" Geometries.lean | diff -u GEOMETRIES.log -
"${LEAN:-lean}" ReverseCut.lean | diff -u ReverseLean.log -
echo 'C/G COMPLETE, twelve geometries and all literal and inherited cases'
