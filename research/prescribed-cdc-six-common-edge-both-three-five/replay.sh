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
for x in GG-thin-front GG-thin-screen GG-thin-refine GG-rich GG-literal EG-rich-back-bitmap-mark EG-raw-cap-equivariance lower; do
 "$CXX" -O3 -std=c++20 "$x.cpp" -o "$D/$x"
done
python3 EDGE-SMALL-DATA.py "$FOUR" >"$D/small.txt"
"$D/lower" "$FIVE" "$D/lower-five.txt" "$D/lower-five-caps.txt"
"$D/GG-thin-front" "$D/small.txt" "$D/lower-five.txt" "$D/lower-five-caps.txt" "$D/thin-front.txt" | diff -u THIN-FRONT.log -
"$D/GG-thin-screen" "$D/thin-front.txt" "$FIVE" "$D/thin-coarse.txt" "$D/lower-five.txt" | diff -u THIN-SCREEN.log -
"$D/GG-thin-refine" "$D/small.txt" "$D/lower-five.txt" "$D/thin-coarse.txt" "$FIVE" "$D/thin-ghosts.txt" | diff -u THIN-REFINE.log -
test ! -s "$D/thin-ghosts.txt"
"$D/GG-literal" "$D/small.txt" "$FIVE" >"$D/AUDIT.txt" 2>"$D/SPARSE-EXACT.log"
diff -u SPARSE-EXACT.log "$D/SPARSE-EXACT.log"
python3 literal.py "$D/small.txt" "$D/AUDIT.txt" | diff -u AUDIT.log -
"$D/EG-raw-cap-equivariance" "$FIVE" | diff -u RAW-EQUIVARIANCE.log -
"$D/GG-rich" "$D/small.txt" "$FIVE" "$D/rich-coarse.txt" /dev/null | diff -u RICH-FRONT.log -
"$D/EG-rich-back-bitmap-mark" "$FIVE" "$D/rich-coarse.txt" "$D/rich-coarse-ghosts.txt" "$D/rich-live.txt" 2>"$D/back-coarse.log"
grep -E '^(cut-capped|start |reverse color|literal births|live ancestor|literal terminal|DONE)' "$D/back-coarse.log" | diff -u RICH-COARSE-BACK.log -
test ! -s "$D/rich-coarse-ghosts.txt" && test ! -s "$D/rich-live.txt"
recipe=$PWD
(cd "$D";sha256sum -c "$recipe/DATA.sha256")
"${LEAN:-lean}" Geometries.lean | diff -u GEOMETRIES.log -
"${LEAN:-lean}" Dominance.lean | diff -u DOMINANCE.log -
echo 'G/G COMPLETE, all ten support shapes'
