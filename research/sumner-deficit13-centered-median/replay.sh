#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
node sumner-deficit13-centered-median-count.js >"$tmp/count.json"
node sumner-deficit13-centered-median-partitions.js >"$tmp/partitions.log"
cmp COUNT-COLD.json "$tmp/count.json"
cmp PARTITIONS-COLD.log "$tmp/partitions.log"
cat "$tmp/count.json" "$tmp/partitions.log"
