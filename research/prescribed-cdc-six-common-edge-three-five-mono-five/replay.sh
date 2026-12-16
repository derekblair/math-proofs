#!/usr/bin/env bash
set -euo pipefail
[[ $# == 2 ]]
FIVE=$(realpath "$1"); FOUR=$(realpath "$2")
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
printf '%s  %s\n' 93e551b9961dec013617871ebb7d98cdf132e1a773df4ac742385e02d48635f3 "$FIVE" | sha256sum -c -
printf '%s  %s\n' 92d930731032481c203d5cfbc219245c15c658c5aa51ca550fbf0dfb8f203ac7 "$FOUR" | sha256sum -c -
D=$(mktemp -d)
trap 'rm -rf "$D"' EXIT
CXX=${CXX:-g++}
for x in EG-same-thin EG-same-thin-refine EG-same-rich EG-diff-thin-front EG-diff-thin-screen EG-diff-thin-refine EG-literal EG-diff-rich EG-diff-rich-refine EG-rich-back-bitmap-mark EG-raw-cap-equivariance EDGE-MONO-RICH-BACK lower; do
 "$CXX" -O3 -std=c++20 "$x.cpp" -o "$D/$x"
done
python3 EDGE-SMALL-DATA.py "$FOUR" >"$D/small.txt"
"$D/lower" "$FIVE" "$D/lower-five.txt" "$D/lower-five-caps.txt"
"$D/EG-same-thin" "$D/small.txt" "$D/lower-five.txt" "$D/lower-five-caps.txt" "$D/same-thin-ghosts.txt" | diff -u SAME-THIN.log -
"$D/EG-same-thin-refine" "$D/small.txt" "$D/lower-five.txt" "$D/same-thin-ghosts.txt" "$FIVE" "$D/same-exact-thin-ghosts.txt" | diff -u SAME-REFINE.log -
test ! -s "$D/same-exact-thin-ghosts.txt"
"$D/EG-same-rich" "$D/small.txt" "$FIVE" "$D/same-rich-targets.txt" | diff -u SAME-RICH.log -
"$D/EDGE-MONO-RICH-BACK" "$FIVE" "$D/same-rich-targets.txt" "$D/same-rich-ghosts.txt" 2>"$D/SAME-RICH-BACK.log"
diff -u SAME-RICH-BACK.log "$D/SAME-RICH-BACK.log"
test ! -s "$D/same-rich-ghosts.txt"
"$D/EG-diff-thin-front" "$D/small.txt" "$D/lower-five.txt" "$D/lower-five-caps.txt" "$D/diff-thin-front.txt" | diff -u DIFF-THIN-FRONT.log -
"$D/EG-diff-thin-screen" "$D/diff-thin-front.txt" "$FIVE" "$D/diff-thin-coarse.txt" "$D/lower-five.txt" | diff -u DIFF-THIN-SCREEN.log -
"$D/EG-diff-thin-refine" "$D/small.txt" "$D/lower-five.txt" "$D/diff-thin-coarse.txt" "$FIVE" "$D/diff-thin-exact-ghosts.txt" | diff -u DIFF-THIN-REFINE.log -
test ! -s "$D/diff-thin-exact-ghosts.txt"
"$D/EG-literal" "$D/small.txt" "$FIVE" >"$D/AUDIT.txt"
python3 literal.py "$D/small.txt" "$D/AUDIT.txt" | diff -u AUDIT.log -
"$D/EG-raw-cap-equivariance" "$FIVE" | diff -u RAW-EQUIVARIANCE.log -
"$D/EG-diff-rich" "$D/small.txt" "$FIVE" "$D/diff-rich-coarse.txt" "$D/diff-rich-provenance.txt" | diff -u DIFF-RICH.log -
"$D/EG-rich-back-bitmap-mark" "$FIVE" "$D/diff-rich-coarse.txt" "$D/diff-rich-coarse-ghosts.txt" "$D/diff-rich-live.txt" 2>"$D/DIFF-BACK-BITMAP-MARK.log"
grep -E '^(cut-capped|start |reverse color|literal births|live ancestor|literal terminal|DONE)' "$D/DIFF-BACK-BITMAP-MARK.log" | diff -u DIFF-BACK-BITMAP-MARK.log -
"$D/EG-diff-rich-refine" "$D/small.txt" "$D/diff-rich-live.txt" "$D/diff-rich-provenance.txt" "$D/diff-rich-refined.txt" /dev/null | diff -u DIFF-RICH-REFINED.log -
"$D/EG-rich-back-bitmap-mark" "$FIVE" "$D/diff-rich-refined.txt" "$D/diff-rich-refined-ghosts.txt" "$D/diff-rich-refined-live.txt" 2>"$D/DIFF-BACK-REFINED.log"
grep -E '^(cut-capped|start |reverse color|literal births|live ancestor|literal terminal|DONE)' "$D/DIFF-BACK-REFINED.log" | diff -u DIFF-BACK-REFINED.log -
test ! -s "$D/diff-rich-refined-ghosts.txt" && test ! -s "$D/diff-rich-refined-live.txt"
recipe=$PWD
(cd "$D";sha256sum -c "$recipe/DATA.sha256")
"${LEAN:-lean}" Geometries.lean | diff -u GEOMETRIES.log -
"${LEAN:-lean}" Dominance.lean | diff -u DOMINANCE.log -
echo 'E/G COMPLETE, all three support shapes, literal and arbitrary-depth inherited cases'
