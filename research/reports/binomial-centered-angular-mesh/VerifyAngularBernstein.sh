#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
{
  cat AngularQuartic.lean
  printf '\n'
  cat AngularTaylorLean.lean
  printf '\n'
  cat AngularBernsteinCore.lean
  printf '\n'
  cat AngularBernsteinNumer.lean
  printf '\n'
  cat AngularIntegralLean.lean
} | "$@"
