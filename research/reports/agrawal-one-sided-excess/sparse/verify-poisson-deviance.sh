#!/usr/bin/env bash
set -euo pipefail
[[ $# -ge 1 ]] || { echo 'usage: verify-poisson-deviance.sh lean -j1 --stdin' >&2; exit 2; }
p="$(cd -- "$(dirname -- "$0")" && pwd)"
tmp="$(mktemp)"
trap 'rm -f -- "$tmp"' EXIT
{
  bash "$p/verify-poisson-grid.sh" cat
  cat "$p/PoissonDeviance.lean.inc"
} >"$tmp"
if command -v sha256sum >/dev/null; then check=$(sha256sum < "$tmp"); else check=$(shasum -a 256 < "$tmp"); fi
[[ ${check%% *} = 6971662236146f00b9449e2b8a0af474d4fc00affd92d274dd1db6022ba8d92f ]]
"$@" <"$tmp"
