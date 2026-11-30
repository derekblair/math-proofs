#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
mode=$1; shift
case "$mode" in
  endpoint)
    checkout=$1; shift
    {
      cat AngularQuartic.lean
      cat AngularSexticLean.lean; printf '\n'
      git -C "$checkout" show '587d1893678d3fc242d76033901264e5f47bbca5:research/reports/binomial-angular-kl-half-power/ArcMesh.lean' | sed '/^import /d'
      printf '\n'; cat JointEndpointLean.lean
      printf '\n'; cat JointEndpointRationalLean.lean
    } | "$@"
    ;;
  kernel)
    {
      bash VerifyAngularTail.sh kernel cat
      printf '\n'; cat AngularFamilyLean.lean
      printf '\n\nopen Real Set MeasureTheory intervalIntegral BigOperators\n\n'
      cat JointTaylorLean.lean
    } | "$@"
    ;;
  *) echo 'usage: VerifyJointLocal.sh {endpoint PINNED_GIT_CHECKOUT|kernel} COMMAND ...' >&2; exit 2 ;;
esac
