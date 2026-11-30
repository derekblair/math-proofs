#!/usr/bin/env bash
# Run from a configured Mathlib checkout.
set -euo pipefail
p="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
lake env lean --version
for file in AngularKernel SelfMode ArcMesh GaussianPlateau Cutoffs BinomialTilt OutwardWeight OutwardCells KLAngle CellDomination Envelope BinomialWholeBound LeftEnvelope BinomialOneSided BinomialReflection; do
  lake env lean --root="$p" -o "$build/$file.olean" "$p/$file.lean"
done
