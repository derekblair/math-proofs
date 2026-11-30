#!/usr/bin/env bash
# Usage: VerifyCenteredPoisson.sh PINNED_GIT_CHECKOUT LEAN_COMMAND [LEAN_ARGS...]
set -euo pipefail
checkout=$1
shift
cd -- "$(dirname -- "$0")"
commit=587d1893678d3fc242d76033901264e5f47bbca5
base=research/reports/binomial-angular-kl-half-power
{
  cat AngularQuartic.lean; printf '\n'
  cat AngularFamilyLean.lean; printf '\n'
  cat AngularMeshLean.lean; printf '\n'
  cat CenteredDensityLean.lean; printf '\n'
  cat CenteredCellsLean.lean; printf '\n'
  cat AngularMeshCapLean.lean; printf '\n'
  for f in AngularKernel SelfMode ArcMesh GaussianPlateau Cutoffs BinomialTilt OutwardWeight OutwardCells KLAngle CellDomination Envelope BinomialWholeBound LeftEnvelope BinomialOneSided BinomialReflection BernoulliUnimodal ModeEnvelope SharpAngularKernel SharpWholeComparison; do
    git -C "$checkout" show "$commit:$base/$f.lean" |
      sed -e '/^import /d' -e 's/rw \[integral_const_mul,/rw [MeasureTheory.integral_const_mul,/g'
    # JS join inserts a separator only BETWEEN files.
    if [[ $f != SharpWholeComparison ]]; then printf '\n'; fi
  done
  printf '\n'; cat CenteredSharpLean.lean; printf '\n'
  git -C "$checkout" show "302cf0a550be6cb50094702cbe3c936541517761:$base/PoissonAngular.lean" | sed '/^import /d'
  printf '\nnamespace AgrawalIV1\nopen Real\n'
  sed -n '/^noncomputable def angularKernelIntegral /,/^$/p' AngularTailLean.lean
  printf 'end AgrawalIV1\n'
  cat CenteredPoissonLean.lean
} | "$@"
