#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"${LEAN:-lean}" Canonical.lean
"${CXX:-c++}" -O2 -std=c++20 dp.cpp -o "$tmp/dp"
python3 partitions.py --rows > "$tmp/part"
"$tmp/dp" --rows > "$tmp/dpo"
diff -u "$tmp/part" "$tmp/dpo"
tail -9 "$tmp/part" | diff -u CENSUS.log -
test "$(wc -l < "$tmp/part")" -eq 30820
