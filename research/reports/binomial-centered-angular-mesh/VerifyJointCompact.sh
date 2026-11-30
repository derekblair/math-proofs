#!/usr/bin/env bash
set -euo pipefail
checkout=$1; shift
cd -- "$(dirname -- "$0")"
arc='587d1893678d3fc242d76033901264e5f47bbca5:research/reports/binomial-angular-kl-half-power/ArcMesh.lean'
{
  bash VerifyJointLocal.sh kernel cat; printf '\n'
  # Skip the angular quartic and degree-12 family already present above.
  bash VerifyAngularLocal.sh cat | tail -n +298
  printf '\n'; cat CenteredCellsLean.lean
  printf '\n'; cat AngularMeshCapLean.lean
  printf '\n'; git -C "$checkout" show "$arc" | sed '/^import /d'
  printf '\n'; cat AngularSexticLean.lean
  for f in JointEndpointLean JointEndpointRationalLean; do printf '\n'; cat "$f.lean"; done
  printf '\n'; tail -n +2 JointCoverCore.lean
  for f in JointCoverArithmetic JointRootBounds JointRateGeometry JointMomentCache JointKernelBox JointMeshBox JointEndpointBox JointCoverData JointCoverChecks JointCompactAssembly JointCompactGuard; do
    printf '\n'; cat "$f.lean"
  done
} | "$@"
