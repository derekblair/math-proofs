#!/usr/bin/env bash
set -euo pipefail
checkout=$1; shift
cd -- "$(dirname -- "$0")"
base=research/reports/binomial-angular-kl-half-power
commit=587d1893678d3fc242d76033901264e5f47bbca5
{
  bash VerifyJointCompact.sh "$checkout" cat
  printf '\n'; cat JointTailGuard.lean
  # ArcMesh is already supplied by VerifyJointCompact.
  for f in AngularKernel SelfMode GaussianPlateau Cutoffs BinomialTilt OutwardWeight OutwardCells KLAngle CellDomination Envelope BinomialWholeBound LeftEnvelope BinomialOneSided BinomialReflection BernoulliUnimodal ModeEnvelope SharpAngularKernel SharpWholeComparison; do
    printf '\n'
    git -C "$checkout" show "$commit:$base/$f.lean" |
      sed -e '/^import /d' -e 's/rw \[integral_const_mul,/rw [MeasureTheory.integral_const_mul,/g'
  done
  printf '\n'
  git -C "$checkout" show "302cf0a550be6cb50094702cbe3c936541517761:$base/PoissonAngular.lean" | sed '/^import /d'
  for f in CenteredSharpLean CenteredPoissonLean LargeTiltLean; do
    printf '\n'; cat "$f.lean"
  done
} | "$@"
