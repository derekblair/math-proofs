#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lo=${1:?lower rank}
hi=${2:?upper rank}
case "$lo-$hi" in 1048576-1081344|1081344-1114112|1114112-1146880|1146880-1179648) ;; *) exit 2;; esac
sha256sum -c RELEASE.sha256 >/dev/null
node master.js > MASTER.log
printf '%s  %s\n' 346d583326f04a29eaaf7c4c50aa10cd19689e25180dc1abe149819af230677f MASTER.log | sha256sum -c -
dir="blocks/$lo-$hi"
t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT
export t
workers="${TOMAR_WORKERS:-2}"
[[ "$workers" = 1 || "$workers" = 2 ]]
xargs -n 2 -P "$workers" bash -c 'node worker.js "$0" "$1" "$t" >/dev/null' < "$dir/RANGES-$lo-$hi.txt"
TOMAR_FAST_GRIDS=1 node manifest.js --range "$lo" "$hi" > "$t/FULL.manifest"
python3 verify.py "$t" "$t/FULL.manifest" "$dir/RANGES-$lo-$hi.txt" | cmp "$dir/VERIFY.log" -
python3 combine-receipts.py "$t" "$lo" "$hi" | cmp "$dir/RESULTS-NEXT.log" -
