#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
{
  cat AngularQuartic.lean
  printf '\n'
  cat AngularFamilyLean.lean
  printf '\n'
  cat AngularMeshLean.lean
  printf '\n'
  cat CenteredDensityLean.lean
} | "$@"
