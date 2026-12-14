#!/bin/sh
set -eu
root=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
mathlib=$(CDPATH= cd -- "${1:?provide a prepared Mathlib v4.27.0 checkout}" && pwd)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT HUP INT TERM
for f in MarkedDyadicLaps DyadicPeriods AffineAveraging SchreierFiber AffineTwoGroup AbelianTransitiveAction CenterNormalizer CentralReturn NormalizerPeriod NormalizingSubgroup BaseOneResidue FiberDyadicLaps NormalizerGraphLift MarkedQuotientChart SignedSlitRows TwoShoreAction ActualRightCosetLift ReachableSquare PointwiseAffine BaseOneDerivedAction BaseOneCoefficient NormalTwoDescent TapeOfMarkedCycle TapeBranching SlitRealizedProfile ThetaSubstitution ThetaLift WideAbelianLift BaseOneUniversalTapes; do
  cp "$root/$f.lean" "$build"
done
cd "$mathlib"
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
for f in MarkedDyadicLaps DyadicPeriods AffineAveraging AffineTwoGroup AbelianTransitiveAction CenterNormalizer CentralReturn NormalizerPeriod NormalizingSubgroup FiberDyadicLaps NormalizerGraphLift MarkedQuotientChart TwoShoreAction SchreierFiber ReachableSquare PointwiseAffine BaseOneDerivedAction BaseOneResidue ActualRightCosetLift NormalTwoDescent TapeBranching SignedSlitRows ThetaSubstitution ThetaLift BaseOneCoefficient; do
  lake env lean -j1 --root="$build" -o "$build/$f.olean" "$build/$f.lean"
done
for f in TapeOfMarkedCycle SlitRealizedProfile WideAbelianLift BaseOneUniversalTapes; do
  lake env lean -j1 --root="$build" "$build/$f.lean"
done
