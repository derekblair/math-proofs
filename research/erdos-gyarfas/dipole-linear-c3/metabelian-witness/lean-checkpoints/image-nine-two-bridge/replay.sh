#!/usr/bin/env bash
set -euo pipefail
SRC=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
(cd "$SRC"; sha256sum -c --quiet SHA256SUMS)
M=$(CDPATH= cd -- "${1:?provide a prepared pinned Mathlib checkout}" && pwd)
T=${BUILD_DIR:-$(mktemp -d)}
mkdir -p "$T"
T=$(CDPATH= cd -- "$T" && pwd)
P="$SRC/../image-nine-actual"
BUILD_DIR="$T" bash "$P/replay.sh" "$M"
mkdir -p "$T/two-bridge"
cp "$SRC"/older/*.lean "$SRC"/*.lean "$P/AtlasImageNineUnequal.lean" "$T/two-bridge/"
export LEAN_PATH="$T/two-bridge:$T:$T/arith:$T/arith/obj:$T/typed${LEAN_PATH:+:$LEAN_PATH}"
export BUILD_ROOT="$T/two-bridge"
cd "$M"
lake env bash -euc '
  cd "$BUILD_ROOT"
  for m in ReachableSquare PointwiseAffine SlitGeometry FullSlits AtlasImageNineUnequal     TwoCommuting SlitCycleConversion FullOddImageNine; do
    lean -j1 -s 32768 -o "$m.olean" "$m.lean"
  done
'
