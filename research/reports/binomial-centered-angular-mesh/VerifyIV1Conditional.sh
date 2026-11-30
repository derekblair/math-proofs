#!/usr/bin/env bash
set -euo pipefail
checkout=$1; shift
cd -- "$(dirname -- "$0")"
tilt_commit=587d1893678d3fc242d76033901264e5f47bbca5
tilt_path=research/reports/binomial-angular-kl-half-power/BinomialTilt.lean
fixture=$(mktemp -d)
trap 'rm -rf -- "$fixture"' EXIT
export BINOMIAL_TILT_SOURCE="$fixture/BinomialTilt.lean"
if [[ -n ${IV1_PINNED_TILT_INPUT:-} ]]; then
  cat "$IV1_PINNED_TILT_INPUT" >"$BINOMIAL_TILT_SOURCE"
else
  git -C "$checkout" show "$tilt_commit:$tilt_path" >"$BINOMIAL_TILT_SOURCE"
fi
test "$(git hash-object "$BINOMIAL_TILT_SOURCE")" = 7dec374bf1934d507c80e2d91b3a34e2259405c0
{
  if [[ -n ${IV1_PINNED_LARGE_INPUT:-} ]]; then
    test "$(sha256sum <"$IV1_PINNED_LARGE_INPUT" | cut -d' ' -f1)" = 9cbe2d30be68ef56143cedf1455c46e2781be41c23d06fd2510f0d9be1d27d2c
    cat "$IV1_PINNED_LARGE_INPUT"
  else
    bash VerifyLargeTilt.sh "$checkout" cat
  fi
  printf '\n\n'
  bash VerifyPoisson5600.sh full cat | python3 -c '
from pathlib import Path
import sys, os
s = sys.stdin.buffer.read()
base = Path(os.environ["BINOMIAL_TILT_SOURCE"]).read_bytes()
assert s.startswith(base)
sys.stdout.buffer.write(s[len(base):].replace(b"bernKL_reflect", b"bernKL_reflect_for_tail"))
'
  printf '\n\n'
  sed '1{/^import Mathlib$/d;}' NormalCurvature.lean
  printf '\n'; cat NormalSummandsLean.lean
  printf '\n'; sed '1{/^import Mathlib$/d;}' NormalMidpoint.lean
  printf '\n'; sed '1{/^import Mathlib$/d;}' NormalUnimodal.lean
  for f in NormalCorrectionsLean NormalOutsideLean NormalBudget NormalAssembleLean; do
    printf '\n'; sed '1{/^import Mathlib$/d;}' "$f.lean"
  done
  printf '\n'; bash VerifySmallConvex.sh cat | sed '1{/^import Mathlib$/d;}'
  printf '\n'; cat SmallBinomialLean.lean
  printf '\n'; cat NormalAndSmallLean.lean
  printf '\n\n'
  cat IV1Assembly.lean
  printf '\n\n'
  cat IV1ConditionalLean.lean
} | "$@"
