#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
BUILDDIR="$(mktemp -d)"
trap 'rm -rf "$BUILDDIR"' EXIT
for n in rank vector_space_audit; do
  "${CXX:-g++}" -std=c++20 -O3 "$n.cpp" -o "$BUILDDIR/$n"
  "$BUILDDIR/$n" 180000000 > "$BUILDDIR/$n.out" 2> "$BUILDDIR/$n.log"
  grep '^FINISHED N/O 200 958 operations 4003385$' "$BUILDDIR/$n.log"
  test "$n" != rank && EXPECTED=99523118 || EXPECTED=99523988
  grep -x "VERIFIED initial rank-three failure excludes two dirty labels: $EXPECTED" "$BUILDDIR/$n.out"
done
PYTHONDONTWRITEBYTECODE=1 python3 exact_small.py
PYTHONDONTWRITEBYTECODE=1 python3 fixture.py
"${LE:-lean}" Fixture.lean
