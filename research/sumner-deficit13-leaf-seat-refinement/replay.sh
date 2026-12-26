#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 profile-count.py > "$tmp/PROFILE-COLD.log"
python3 profile_all.py > "$tmp/ALL-LEAVES-COLD.log"
python3 partition-control.py > "$tmp/PARTITION-COLD.log"
for f in PROFILE-COLD.log ALL-LEAVES-COLD.log PARTITION-COLD.log; do
  cmp "$f" "$tmp/$f"
  cat "$f"
done
