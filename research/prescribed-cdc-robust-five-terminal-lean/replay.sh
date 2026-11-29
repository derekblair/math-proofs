#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
base=../prescribed-cdc-robust-five
w=$(mktemp -d); trap 'rm -rf "$w"' EXIT
cp -- *.lean *.sh PROFILES.sha256 "$w/"
"${CXX:-c++}" -O3 -std=c++20 "$base/fast.cpp" -o "$w/fast"
"$w/fast" 10000 "$w/states.txt" 2>&1 | diff -u "$base/FAST.log" -
(cd "$w"; sha256sum -c "$OLDPWD/$base/STATES.sha256")
"${CXX:-c++}" -O3 -std=c++20 export.cpp -o "$w/export"
"$w/export" "$w/states.txt" "$w/profiles.txt" 2>&1 | diff -u EXPORT.log -
(cd "$w"; sha256sum -c PROFILES.sha256; sh replay-native.sh)
if [[ "${CHECK_CLI:-0}" == 1 ]]; then
  (cd "$w"; sh replay-trie.sh profiles.txt 0 120)
fi
