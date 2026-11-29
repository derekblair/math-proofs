#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
L=${LEAN:-lean}
if [[ -n "${LEAN:-}" ]]; then "$L" Deficit.lean; fi
B=$(mktemp -d); trap 'rm -rf "$B"' EXIT
for n in 42 44;do
 for k in t0 not0;do
  s="n$n-$k"
  "${CXX:-g++}" -std=c++17 -O3 "$s.cpp" -o "$B/$s"
  "$B/$s" > "$B/N$n-${k^^}.log"
 done
done

expected="$PWD/EXPECTED-SHA256"
(cd "$B" && sha256sum -c "$expected")
