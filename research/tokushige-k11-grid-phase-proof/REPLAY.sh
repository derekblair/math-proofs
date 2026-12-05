#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256 >&2
base="$PWD"
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
for n in transport literal; do g++ -O3 -std=c++17 "$base/$n.cpp" -o "$w/$n"; done
python3 prefix.py | diff -u PREFIX.log -
"$w/transport" | diff -u EXACT.log -
"$w/literal" | diff -u EXACT.log -
python3 audit.py "$base/../tokushige-k11-nine-label-frontier/REMAINING.tsv" | diff -u SCOPE.log -
