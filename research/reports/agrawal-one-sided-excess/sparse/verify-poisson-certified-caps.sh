#!/usr/bin/env bash
set -euo pipefail
[[ $# -ge 1 ]] || { echo 'usage: verify-poisson-certified-caps.sh lean -j1 --stdin' >&2; exit 2; }
p="$(cd -- "$(dirname -- "$0")" && pwd)"
tmp="$(mktemp)"
trap 'rm -f -- "$tmp"' EXIT
{
  bash "$p/verify-poisson-gaussian-tail.sh" cat
  cat "$p/PoissonExcessShape.lean.inc"
  tail -n +2 "$p/PoissonLattice.lean"
  cat "$p/PoissonClippedCore.lean.inc"
  tail -n +2 "$p/PoissonAnalyticScalars.lean"
  cat "$p/PoissonCertifiedCaps.lean.inc"
} >"$tmp"
if command -v sha256sum >/dev/null; then check=$(sha256sum < "$tmp"); else check=$(shasum -a 256 < "$tmp"); fi
[[ ${check%% *} = 4bd07e0c655442addca04387d7c0298dcf0c95d3f2408e32c88110919badd0f2 ]]
"$@" <"$tmp"
