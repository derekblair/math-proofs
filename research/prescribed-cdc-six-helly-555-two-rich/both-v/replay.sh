#!/usr/bin/env bash
set -euo pipefail
if (( $# != 2 )); then exit 2; fi
profiles=$(realpath "$1")
four=$(realpath "$2")
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
python3 small3.py "$four" >"$T/small"
diff -u SMALL3.txt "$T/small"
"${CXX:-g++}" -O3 -std=c++20 VV555.cpp -o "$T/vv"
"$T/vv" "$profiles" "$T/small" "$T/ghosts" 2>&1 | diff -u VV555.log -
test ! -s "$T/ghosts"
{ "${LEAN:-lean}" VVTemplate.lean; "${LEAN:-lean}" Skeleton.lean; } | diff -u NOH-LEAN.log -
