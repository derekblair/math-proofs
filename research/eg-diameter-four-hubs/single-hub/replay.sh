#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
L=${LEAN:-lean}
M=${MATHLIB_DIR:-}
if [[ -n "${LEAN:-}" ]]; then "$L" Deficit.lean; fi
if [[ -n "${LEAN:-}" && -n "$M" && -d "$M/.lake/build/lib/lean" ]]; then
  export LEAN_PATH=".:$M/.lake/build/lib/lean:$(find "$M/.lake/packages" -type d -path '*/.lake/build/lib/lean' | paste -sd:)"
  "$L" RimSaturation.lean
fi
B=$(mktemp -d); trap 'rm -rf "$B"' EXIT
for f in 41 42 44 odd; do "${CXX:-g++}" -O3 -std=c++17 "$f.cpp" -o "$B/$f"; done
for f in 41 42 44; do "$B/$f" > "$B/$f.log"; done
for f in 41 43; do "$B/odd" "$f" > "$B/$f-odd.log"; done

expected="$PWD/EXPECTED-SHA256"
(cd "$B" && sha256sum -c "$expected")
