#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
files=(JointCoverCore.lean JointCoverArithmetic.lean JointRootBounds.lean JointRateGeometry.lean JointCoverData.lean JointCoverChecks.lean)
{
  for ((i=0;i<${#files[@]};i++)); do
    if ((i>0)); then printf '\n'; fi
    cat "${files[i]}"
  done
} | "$@"
