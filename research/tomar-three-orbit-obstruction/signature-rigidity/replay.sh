#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
export PYTHONDONTWRITEBYTECODE=1
python3 patterns.py | diff -u PATTERNS.log -
python3 search.py | diff -u FIXED-PAIRS.log -
python3 native.py | diff -u NATIVE.log -
python3 factored_single.py | diff -u FACTORED.log -
if [[ "${CHECK_LEAN:-0}" = 1 ]]; then lean SignatureGeometry.lean | diff -u GEO.log -; fi
if [[ "${CHECK_SCOUT:-0}" = 1 ]]; then
  scratch="$(mktemp -d)"
  trap 'rm -rf "$scratch"' EXIT
  check_scout() {
    local budget="$1" output
    shift
    output="$("$scratch/scan" "$scratch/scout.dat" "$@")"
    printf '%s\n' "$output"
    if grep -qx "isolated" <<< "$output"; then return 1; fi
    grep -Eq "^tested distinct [1-9][0-9]* effort ${budget} exact cover nodes [0-9]+$" <<< "$output"
  }
  g++ -O3 -std=c++20 scan.cpp -o "$scratch/scan"
  python3 prep_scan.py THREE-WITNESS.json > "$scratch/scout.dat"
  check_scout 200000 1665 200000
  python3 prep_scan.py PAIR-CONNECTED.json > "$scratch/scout.dat"
  check_scout 200000 723 200000
  python3 prep_scan.py ag3.json > "$scratch/scout.dat"
  check_scout 50000 165 50000 skip-native
fi
echo 'Tomar exact signature/re-resolution replay passed'
