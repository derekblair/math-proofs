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
for x in GB-exact GB-audit GB-thin-restore EDGE-MONO-RICH-BACK; do "$CXX" -O3 -std=c++20 "$x.cpp" -o "$D/$x"; done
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
"$D/GB-exact" "$D/small.txt" "$D/profiles.txt" "$D/caps.txt" 0 1 0 "$D/targets.txt" "$D/thin-lower-ghosts.txt" 2>"$D/diagnostic.log" |
 diff -u EXACT.log -
"$D/GB-thin-restore" "$FIVE" "$D/thin-lower-ghosts.txt" "$D/thin-exact-ghosts.txt" |
 diff -u THIN-RESTORE.log -
test ! -s "$D/thin-exact-ghosts.txt"
"$D/GB-audit" "$D/small.txt" >"$D/AUDIT.txt"
python3 literal.py "$D/small.txt" "$D/AUDIT.txt" | diff -u AUDIT.log -
(cd "$D"; sha256sum -c "$recipe/DATA.sha256")
"$D/EDGE-MONO-RICH-BACK" "$FIVE" "$D/targets.txt" "$D/rich-ghosts.txt" 2>"$D/RICH.log"
grep -E '^(cut-capped|start|reverse color|literal births|DONE)' "$D/RICH.log" | diff -u RICH.log -
test ! -s "$D/rich-ghosts.txt"
"${LEAN:-lean}" Geometries.lean | diff -u GEOMETRIES.log -
"${LEAN:-lean}" ReverseCut.lean | diff -u ReverseLean.log -
echo 'B/G COMPLETE, three geometries and all literal and inherited cases'
