#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c MANIFEST.sha256
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
g++ -std=c++20 -O3 cap.cpp -o "$t/cap"
"$t/cap" "$t/cap11.ndjson" 11 > "$t/CAP11.log"
cmp "$t/CAP11.log" CAP11.log
cmp "$t/cap11.ndjson" cap11.ndjson
node adaptive11.js "$t/cap11.ndjson" 6 > "$t/adaptive11.json"
cmp "$t/adaptive11.json" adaptive11.json
