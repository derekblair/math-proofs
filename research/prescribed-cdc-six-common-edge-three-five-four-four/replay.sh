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
for x in GD-front GD-thin HA-equivariance GD-thin-refine-lazy GD-audit GD-rich-refine-fast paired EDGE-RICH-BACK-MARK EDGE-MONO-RICH-BACK; do
 "$CXX" -O3 -std=c++20 "$x.cpp" -o "$D/$x"
done
python3 EDGE-SMALL-DATA.py "$FOUR" >"$D/small.txt"
recipe=$PWD
"$D/HA-equivariance" /dev/null "$FIVE" /dev/null | diff -u EQUIVARIANCE.log -
"$D/paired" 4 | grep "^all exact" | diff -u TABLE-EXACT.log -
 "$D/GD-front" "$D/small.txt" /dev/stdout "$D/rich-front.txt" 2>"$D/FRONT.log" |
 gzip -1n >"$D/thin-front.gz"
diff -u FRONT.log "$D/FRONT.log"
gzip -dc "$D/thin-front.gz" | sha256sum -c THIN-FRONT.sha256
gzip -dc "$D/thin-front.gz" | "$D/GD-thin" /dev/stdin "$FIVE" "$D/thin-coarse-candidates.txt" | diff -u THIN-COARSE.log -
"$D/GD-thin-refine-lazy" "$D/small.txt" "$D/thin-coarse-candidates.txt" "$D/thin-unresolved.txt" 2>"$D/THIN-REFINE.err" | diff -u THIN-REFINE.log -
grep "actual opposing endpoints built once" "$D/THIN-REFINE.err" | diff -u THIN-SHARED.log -
grep "direct paired-cap controls against complete inverse" "$D/THIN-REFINE.err" | diff -u THIN-LAZY.log -
test ! -s "$D/thin-unresolved.txt"
"$D/GD-audit" "$D/small.txt" >"$D/AUDIT.txt"
python3 literal.py "$D/small.txt" "$D/AUDIT.txt" | diff -u AUDIT.log -
"$D/EDGE-RICH-BACK-MARK" "$FIVE" "$D/rich-front.txt" "$D/rich-coarse-ghosts.txt" "$D/rich-live-masks.txt" 2>"$D/RICH-MARK.log"
grep -E '^(cut-capped|start|reverse color|literal births|backtrace|DONE)' "$D/RICH-MARK.log" | diff -u RICH-MARK.log -
"$D/GD-rich-refine-fast" "$D/small.txt" "$D/rich-live-masks.txt" "$D/rich-exact-targets.txt" | diff -u RICH-REFINE.log -
"$D/EDGE-MONO-RICH-BACK" "$FIVE" "$D/rich-exact-targets.txt" "$D/rich-exact-ghosts.txt" 2>"$D/RICH-EXACT.log"
grep -E '^(cut-capped|start|reverse color|literal births|DONE)' "$D/RICH-EXACT.log" | diff -u RICH-EXACT.log -
test ! -s "$D/rich-exact-ghosts.txt"
(cd "$D"; sha256sum -c "$recipe/DATA.sha256")
"${LEAN:-lean}" Geometries.lean | diff -u GEOMETRIES.log -
"${LEAN:-lean}" ReverseCut.lean | diff -u ReverseLean.log -
"${LEAN:-lean}" PairedCaps.lean | diff -u PairedCaps.log -
echo 'G/D COMPLETE, eight geometries and all literal and inherited cases'
