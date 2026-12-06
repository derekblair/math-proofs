#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
base=../prescribed-cdc-robust-five
w=$(mktemp -d); trap 'rm -rf "$w"' EXIT
"${CXX:-c++}" -O3 -std=c++20 "$base/fast.cpp" -o "$w/fast"
"$w/fast" 10000 "$w/states.txt" 2>&1 | diff -u "$base/FAST.log" -
(cd "$w"; sha256sum -c "$OLDPWD/$base/STATES.sha256")
"${CXX:-c++}" -O3 -std=c++20 relative_alt.cpp -o "$w/alternate"
"$w/alternate" "$w/states.txt" "$w/rows" 2>&1 | diff -u ALT-RELATIVE.log -
diff -u ALT-RELATIVE-GHOSTS.txt "$w/rows"
python3 audit_alternate.py
