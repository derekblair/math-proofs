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
for x in EH-thin-front EG-diff-thin-screen EH-thin-refine EH-rich EH-rich-refine EH-literal EG-rich-back-bitmap-mark EG-raw-cap-equivariance lower; do
 "$CXX" -O3 -std=c++20 "$x.cpp" -o "$D/$x"
done
python3 EDGE-SMALL-DATA.py "$FOUR" >"$D/small.txt"
"$D/lower" "$FIVE" "$D/lower-five.txt" "$D/lower-five-caps.txt"
"$D/EH-thin-front" "$D/small.txt" "$D/lower-five.txt" "$D/lower-five-caps.txt" "$D/thin-front.txt" | diff -u THIN-FRONT.log -
"$D/EG-diff-thin-screen" "$D/thin-front.txt" "$FIVE" "$D/thin-coarse.txt" "$D/lower-five.txt" | diff -u THIN-SCREEN.log -
"$D/EH-thin-refine" "$D/small.txt" "$D/lower-five.txt" "$D/thin-coarse.txt" "$FIVE" "$D/thin-ghosts.txt" | diff -u THIN-REFINE.log -
test ! -s "$D/thin-ghosts.txt"
"$D/EH-literal" "$D/small.txt" "$FIVE" >"$D/AUDIT.txt"
python3 literal.py "$D/small.txt" "$D/AUDIT.txt" | diff -u AUDIT.log -
"$D/EG-raw-cap-equivariance" "$FIVE" | diff -u RAW-EQUIVARIANCE.log -
mkfifo "$D/provenance"
gzip -1n <"$D/provenance" >"$D/provenance.gz" & zip=$!
"$D/EH-rich" "$D/small.txt" "$FIVE" "$D/rich-coarse.txt" "$D/provenance" | diff -u RICH-FRONT.log -
wait "$zip"
summary() { grep -E '^(cut-capped|start |reverse color|literal births|live ancestor|literal terminal|DONE)' "$1"; }
"$D/EG-rich-back-bitmap-mark" "$FIVE" "$D/rich-coarse.txt" "$D/rich-coarse-ghosts.txt" "$D/rich-live.txt" 2>"$D/back-coarse.log"
summary "$D/back-coarse.log" | diff -u RICH-COARSE-BACK.log -
gzip -dc "$D/provenance.gz" | "$D/EH-rich-refine" "$D/small.txt" "$D/rich-live.txt" /dev/stdin "$D/rich-exact.txt" /dev/null | diff -u RICH-REFINE.log -
"$D/EG-rich-back-bitmap-mark" "$FIVE" "$D/rich-exact.txt" "$D/rich-exact-ghosts.txt" "$D/rich-exact-live.txt" 2>"$D/back-refined.log"
summary "$D/back-refined.log" | diff -u RICH-EXACT-BACK.log -
test ! -s "$D/rich-exact-ghosts.txt" && test ! -s "$D/rich-exact-live.txt"
recipe=$PWD
(cd "$D";sha256sum -c "$recipe/DATA.sha256")
"${LEAN:-lean}" Geometries.lean | diff -u GEOMETRIES.log -
"${LEAN:-lean}" Dominance.lean | diff -u DOMINANCE.log -
echo 'E/H COMPLETE, all three support shapes'
