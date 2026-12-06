#!/usr/bin/env bash
set -euo pipefail
[[ $# == 1 || $# == 2 ]]
input=$(realpath "$1")
cache=
[[ $# != 2 ]] || cache=$(realpath "$2")
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
python3 aggregate.py
printf '%s  %s\n' 93e551b9961dec013617871ebb7d98cdf132e1a773df4ac742385e02d48635f3 "$input" | sha256sum -c -
D=$(mktemp -d)
trap 'rm -rf "$D"' EXIT
for x in domain anchors inverse inventory; do "${CXX:-g++}" -O3 -std=c++20 "$x.cpp" -o "$D/$x"; done
if [[ -n "$cache" ]]; then
 for x in residual.txt profiles.txt owners.txt; do ln -s "$cache/$x" "$D/$x"; done
else
 for x in coverage owners; do "${CXX:-g++}" -O3 -std=c++20 "$x.cpp" -o "$D/$x"; done
 "$D/coverage" "$input" >"$D/residual.txt"
 "$D/owners" "$input" "$D/residual.txt" "$D/profiles.txt" "$D/owners.txt"
fi
recipe=$PWD
(cd "$D"; sha256sum -c "$recipe/INPUT.sha256")
"$D/inventory" "$D/profiles.txt" "$D/owners.txt" >"$D/ids.log"
diff -u IDS.txt "$D/ids.log"
cut -d" " -f2- BANDS.txt | tr " " "\n" | sort -n >"$D/bands-ids.log"
diff -u IDS.txt "$D/bands-ids.log"
if [[ -n "$cache" && -f "$cache/rows.txt" ]]; then
 printf '%s  %s\n' 7d324d62c180479e5d19a176734022b48565c25f1cc881076faf4f3c530fbd1c "$cache/rows.txt" | sha256sum -c -
 python3 row_control.py "$D/profiles.txt" "$cache/rows.txt" >"$D/row_control.log"
 diff -u ROWS.txt "$D/row_control.log"
fi
while read -r batch ids; do
 args=()
 for i in $ids; do
  "$D/domain" "$D/profiles.txt" "$D/owners.txt" "$i" "$D/domain$i.txt"
  "$D/anchors" "$D/profiles.txt" "$D/domain$i.txt" "$D/anchor$i.bin" | tee "$D/stage$i.log"
  grep -Fx -f "$recipe/SHARD$i.txt" "$D/stage$i.log"
  args+=("$D/domain$i.txt" "$D/anchor$i.bin")
 done
 (cd "$D"; sha256sum -c "$recipe/FROZEN$batch.sha256")
 "$D/inverse" "$D/profiles.txt" "${args[@]}" | tee "$D/result$batch.log"
 diff -u "RESULT$batch.txt" "$D/result$batch.log"
 rm -f -- "${args[@]}"
done < BANDS.txt
for x in DenseInverse AnchoredQuotient InverseSixteenControl OppositeArmPair TauClosure; do "${LEAN:-lean}" "$x.lean"; done
