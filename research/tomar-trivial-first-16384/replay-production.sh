#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
node master.js > MASTER.log
printf '%s  %s\n' 346d583326f04a29eaaf7c4c50aa10cd19689e25180dc1abe149819af230677f MASTER.log | sha256sum -c -
new="$(mktemp -d)"
trap 'rm -rf "$new"' EXIT
export new
workers="${TOMAR_WORKERS:-3}"
[[ "$workers" =~ ^[1-4]$ ]]
xargs -n 2 -P "$workers" bash -c 'node worker.js "$0" "$1" "$new" >/dev/null' < RANGES-0-16384.txt
python3 combine-receipts.py "$new" 0 16384 | cmp PRODUCTION-0-16384.log -
if [[ "${TOMAR_F3_CROSSCHECK:-0}" == 1 ]]; then
 export f3="$(mktemp -d)"
 trap 'rm -rf "$new" "$f3"' EXIT
 xargs -n 2 -P "$workers" bash -c './cold-f3.sh "$0" "$1" "$new" "$f3" >/dev/null' < RANGES-0-16384.txt
 python3 join-f3.py "$new" "$f3" RANGES-0-16384.txt
fi
