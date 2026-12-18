#!/usr/bin/env bash
# Run from a configured Mathlib checkout.
set -euo pipefail
p="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
lake env lean --version
for file in AngularKernel SelfMode ArcMesh GaussianPlateau Cutoffs BinomialTilt OutwardWeight OutwardCells KLAngle CellDomination Envelope BinomialWholeBound LeftEnvelope BinomialOneSided BinomialReflection BernoulliUnimodal ModeEnvelope SharpAngularKernel SharpWholeComparison PoissonAngular PoissonClamp SharpLowerComparison SingleEndpoint ActualSingleEndpoint; do
  lake env lean --root="$p" -o "$build/$file.olean" "$p/$file.lean"
done
ext="$(cd "$p/../binomial-two-sided-extremum" && pwd)"
lake env lean --root="$ext" -o "$build/ExtremumKernel.olean" "$ext/ExtremumKernel.lean"
lake env lean --root="$p" -o "$build/ConditionalSharpCutoff.olean" "$p/ConditionalSharpCutoff.lean"
poi="$(cd "$p/../binomial-poisson-sharp-prefactor" && pwd)"
lake env lean --root="$poi" -o "$build/PoissonCutoffs.olean" "$poi/PoissonCutoffs.lean"
lake env lean --root="$p" -o "$build/ConditionalPoissonCutoff.olean" "$p/ConditionalPoissonCutoff.lean"
