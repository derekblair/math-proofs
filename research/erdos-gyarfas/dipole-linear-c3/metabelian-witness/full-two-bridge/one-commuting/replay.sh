#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cxx=${CXX:-c++}
"$cxx" -O3 -std=c++17 -Wall -Wextra switch.cpp -o "$tmp/switch"
"$cxx" -O3 -std=c++17 -Wall -Wextra verify.cpp -o "$tmp/verify"
"$tmp/switch" 1360 "$tmp/mark.txt"
(cd "$tmp"; sha256sum -c "$OLDPWD/mark.sha256")
"$tmp/verify" 1360 < "$tmp/mark.txt"
