#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
workers="${TOMAR_WORKERS:-2}"
[[ "$workers" =~ ^[1-4]$ ]]
d="$(mktemp -d)"
trap 'rm -rf "$d"' EXIT
node upstream-inventory.js > "$d/INVENTORY.log"
grep '^{"packet"' "$d/INVENTORY.log" | grep '"automorphism":4' | cmp S4-MASTER.log -
node manifest-s4.js 0 12435 > "$d/FULL.manifest"
(cd "$d"; sha256sum -c "$OLDPWD/FULL-MANIFEST-SHA256")
export d
xargs -n 2 -P "$workers" bash -c 'node worker.js "$0" "$1" "$d" > /dev/null' < RANGES.txt
python3 verify-manifests.py "$d/FULL.manifest" "$d" | cmp VERIFY-MANIFESTS.log -
python3 combine-receipts.py "$d" 0 12435 | cmp RESULTS.log -
