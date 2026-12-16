#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
profiles="$(realpath "${1:?exact ordinary profile input required}")"
small4="$(realpath "${2:?exact four-mark input required}")"
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
CXX=${CXX:-g++}
for s in bothv355 INDEX355_V; do
  "$CXX" -O3 -std=c++20 "$s.cpp" -o "$T/$s"
done
python3 small3.py "$small4" --exact >"$T/small"
diff -u SMALL-EXACT.txt "$T/small"
"$T/bothv355" "$profiles" "$T/small" "$T/vv-ghosts" >"$T/vv" 2>&1
diff -u VV.log "$T/vv"
test ! -s "$T/vv-ghosts"
"$T/INDEX355_V" "$profiles" "$T/small" >"$T/index" 2>&1
awk '/^DONE/{print $3,$5,$12,$15,$17}' INDEX-FULL.log >"$T/want"
awk '/^DONE/{print $3,$5,$12,$15,$17}' "$T/index" >"$T/got"
diff -u "$T/want" "$T/got"
grep -q '^DONE .* possible 0$' "$T/index"
{ "${LEAN:-lean}" VVTemplate.lean; "${LEAN:-lean}" Skeleton.lean; } | diff -u NOH-LEAN.log -
