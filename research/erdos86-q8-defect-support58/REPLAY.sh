#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -std=c++20 -O3 star-table.cpp -o "$tmp/primary"
g++ -std=c++20 -O3 star-independent.cpp -o "$tmp/independent"
"$tmp/primary" | diff -u STAR-PRIMARY.log -
"$tmp/independent" | diff -u STAR-INDEPENDENT.log -
diff -u <(awk '{for(i=1;i<=NF;i++)print $i}' STAR-PRIMARY.log) <(awk '{print $2}' STAR-INDEPENDENT.log)
node control.js | diff -u REPLAY.log -
echo "Two directional enumerators and exact component replay agree"
