#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
node master.js > MASTER.log
printf '%s  %s\n' 346d583326f04a29eaaf7c4c50aa10cd19689e25180dc1abe149819af230677f MASTER.log | sha256sum -c -
t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT
export t
workers="${TOMAR_WORKERS:-2}"
[[ "$workers" = 1 || "$workers" = 2 ]]
xargs -n 2 -P "$workers" bash -c 'node worker.js "$0" "$1" "$t" >/dev/null' < RANGES-65536-131072.txt
TOMAR_FAST_GRIDS=1 node manifest.js --range 65536 131072 > "$t/FULL.manifest"
python3 verify.py "$t" "$t/FULL.manifest" RANGES-65536-131072.txt | cmp VERIFY.log -
python3 combine-receipts.py "$t" 65536 131072 | cmp RESULTS-NEXT.log -
