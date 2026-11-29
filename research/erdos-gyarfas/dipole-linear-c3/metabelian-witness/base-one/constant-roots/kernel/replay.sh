#!/usr/bin/env bash
set -euo pipefail
SRC=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
(cd "$SRC"; sha256sum -c --quiet SHA256SUMS)
M=$(CDPATH= cd -- "${1:?provide the built pinned Mathlib checkout}" && pwd)
L=$(CDPATH= cd -- "$SRC/../../../lean-checkpoints" && pwd)
T=${BUILD_DIR:-$(mktemp -d)}
mkdir -p "$T/original"
T=$(CDPATH= cd -- "$T" && pwd)
R="$SRC/../base-one-three-roots.py"
cp "$L"/{ReachableSquare,PointwiseAffine,BaseOneDerivedAction,BaseOneResidue,BaseOneCoefficient,BaseOneUniversalTapes}.lean "$T/"
cp "$SRC"/{BaseOneCatalogueChecker,BaseOneCatalogueStandard}.lean "$T/"
for p in deck:Deck tables:Tables routes:Routes terminal:Final; do
  python3 -I -B "$SRC/base-one-three-roots-standard-gen.py" "$R" "${p%:*}" > "$T/original/BaseOneKernel${p#*:}.lean"
done
(cd "$T/original"; sha256sum -c --quiet "$SRC/EXPECTED-GENERATED-SHA256SUMS")
mods="BaseOneKernelTableChunk0 BaseOneKernelTableChunk1 BaseOneKernelTableChunk2 BaseOneKernelTableChunk3 BaseOneKernelTableChunk4 BaseOneKernelTables BaseOneKernelRouteHeads BaseOneKernelRouteChunk0 BaseOneKernelRouteChunk1 BaseOneKernelRouteChunk2 BaseOneKernelRouteChunk3 BaseOneKernelRouteChunk4 BaseOneKernelRoutes"
for m in $mods; do
  python3 -I -B "$SRC/base-one-three-roots-standard-split.py" "$T/original/BaseOneKernelTables.lean" "$T/original/BaseOneKernelRoutes.lean" "$m" > "$T/$m.lean"
done
cp "$T/original/"{BaseOneKernelFinal,BaseOneKernelDeck}.lean "$T/"
(cd "$T"; sha256sum -c --quiet "$SRC/EXPECTED-SPLIT-SHA256SUMS")
export LEAN_PATH="$T${LEAN_PATH:+:$LEAN_PATH}"
cd "$M"
for m in ReachableSquare PointwiseAffine BaseOneDerivedAction BaseOneResidue BaseOneCoefficient BaseOneUniversalTapes   BaseOneCatalogueChecker BaseOneCatalogueStandard BaseOneKernelDeck $mods BaseOneKernelFinal; do
  lake env lean -j1 -s 32768 --root="$T" -o "$T/$m.olean" "$T/$m.lean"
done
