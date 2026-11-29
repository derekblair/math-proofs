#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 audit_shards.py | diff -u AUDIT-SHARDS.log -
here=$(pwd)
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
CXX=${CXX:-g++}
if (( $# == 1 )); then
  cp -- "$1" "$T/profiles.txt"
elif (( $# == 0 )); then
  base="$(realpath ../prescribed-cdc-robust-five)"
  term="$(realpath ../prescribed-cdc-robust-five-terminal-lean)"
  "$CXX" -std=c++20 -O3 "$base/fast.cpp" -o "$T/fast"
  "$T/fast" 10000 "$T/thin.txt" 2>&1 | diff -u "$base/FAST.log" -
  "$CXX" -std=c++20 -O3 "$term/export.cpp" -o "$T/export"
  "$T/export" "$T/thin.txt" "$T/profiles.txt" 2>&1 | diff -u "$term/EXPORT.log" -
else
  echo 'Expected zero arguments or exact profile catalogue' >&2
  exit 2
fi
(cd "$T"; sha256sum -c "$here/DATA.sha256")
for src in THIN-FORWARD THIN-FASTER THIN-FAST; do
  "$CXX" -std=c++20 -O3 "$src.cpp" -o "$T/$src"
  "$T/$src" "$T/profiles.txt" /dev/null order | sha256sum | awk '{print $1}' > "$T/$src.order"
done
diff -u "$T/THIN-FORWARD.order" "$T/THIN-FASTER.order"
diff -u "$T/THIN-FORWARD.order" "$T/THIN-FAST.order"
diff -u ORDER.sha256 "$T/THIN-FORWARD.order"
"$T/THIN-FASTER" "$T/profiles.txt" /dev/null test 2>&1 | diff -u THIN-FASTER-CTRL.log -
case "${MODE:-full}" in
  full)
    "$T/THIN-FORWARD" "$T/profiles.txt" "$T/prefix.ghosts" 15500 2>&1 | tee "$T/prefix.log"
    "$T/THIN-FASTER" "$T/profiles.txt" "$T/middle.ghosts" 15500 50000 2>&1 | tee "$T/middle.log"
    "$T/THIN-FAST" "$T/profiles.txt" "$T/tail.ghosts" 50000 53654 2>&1 | tee "$T/tail.log"
    grep -q '^DONE raw 634758048 .* hit 0$' "$T/prefix.log"
    grep -q '^DONE raw 6222531970 .* hit 0$' "$T/middle.log"
    grep -q '^DONE raw 1054817249 .* hit 0$' "$T/tail.log"
    for shard in prefix middle tail; do test ! -s "$T/$shard.ghosts"; done
    ;;
  checks) ;;
  *) echo "MODE must be full or checks" >&2; exit 2 ;;
esac
"$CXX" -std=c++20 -O3 THIN-CUT-GATE.cpp -o "$T/scalar"
"$T/scalar" "$T/profiles.txt" /dev/null scalar-control 2>&1 | diff -u THIN-CUT-GATE-CTRL.log -
for x in CenterMatch SupportedNonstem SingletonCutFlux HellySupportCounts; do "${LEAN:-lean}" "$x.lean"; done
echo "COMPLETE mode=${MODE:-full}"
