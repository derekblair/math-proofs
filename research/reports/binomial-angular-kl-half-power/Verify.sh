#!/usr/bin/env bash
# Run from a configured Mathlib checkout.
set -euo pipefail
p="$(cd "$(dirname "$0")" && pwd)"
lake env lean --version
for file in AngularKernel SelfMode ArcMesh GaussianPlateau Cutoffs; do
  lake env lean "$p/$file.lean"
done
