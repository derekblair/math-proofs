#!/usr/bin/env bash
set -euo pipefail
SRC=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
M=$(CDPATH= cd -- "${1:?provide a prepared Mathlib v4.27.0 checkout}" && pwd)
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
cp "$SRC"/atlas/*.lean "$SRC"/{Classification,CoordinateBridge,ImageRestriction,AtlasAddEquiv}.lean "$T"
cd "$M"
export LEAN_PATH="$T${LEAN_PATH:+:$LEAN_PATH}"
export BUILD_ROOT="$T"
lake env bash -euc '
  lean --version
  for s in Data Orbits Coverage Linear ActionLaws Model Classification CoordinateBridge ImageRestriction AtlasAddEquiv; do
    printf "CHECK %s\n" "$s"
    lean -j1 --root="$BUILD_ROOT" -o "$BUILD_ROOT/$s.olean" "$BUILD_ROOT/$s.lean"
  done
'
echo PASS
