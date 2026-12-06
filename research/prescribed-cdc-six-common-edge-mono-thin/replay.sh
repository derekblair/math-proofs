#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
here=$(pwd)
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
CXX=${CXX:-g++}
if (( $# == 1 )); then
  cp -- "$1" "$T/profiles.txt"
elif (( $# == 0 )); then
  base="$(realpath ../prescribed-cdc-robust-five)"
  term="$(realpath ../prescribed-cdc-robust-five-terminal-lean)"
  "$CXX" -std=c++20 -O3 "$base/fast.cpp" -o "$T/fast"
  "$T/fast" 10000 "$T/thin.txt" 2>&1 | diff -u "$base/FAST.log" -
  "$CXX" -std=c++20 -O3 "$term/export.cpp" -o "$T/export"
  "$T/export" "$T/thin.txt" "$T/profiles.txt" 2>&1 | diff -u "$term/EXPORT.log" -
else
  echo 'Expected zero arguments or exact five-mark profile catalogue' >&2
  exit 2
fi
(cd "$T"; sha256sum -c "$here/DATA.sha256")
"$CXX" -std=c++20 -O3 EDGE-MONO-CERT.cpp -o "$T/cert"
"$T/cert" "$T/profiles.txt" "$T/records" 2>&1 | diff -u EDGE-MONO-CERT.log -
diff -u EDGE-MONO-CERT.txt "$T/records"
python3 EDGE_MONO_CONTROL.py "$T/profiles.txt" | diff -u EDGE-MONO-CONTROL.log -
PYTHONDONTWRITEBYTECODE=1 python3 EDGE-MONO-AUDIT.py "$T/records" | diff -u EDGE-MONO-AUDIT.log -
"${LEAN:-lean}" EdgeMono.lean | diff -u EDGE-MONO-LEAN.log -
echo COMPLETE
