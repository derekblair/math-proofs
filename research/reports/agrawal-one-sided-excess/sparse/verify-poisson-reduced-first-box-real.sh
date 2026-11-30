#!/usr/bin/env bash
set -euo pipefail
[[ $# -ge 1 ]] || { echo 'usage: verify-poisson-reduced-first-box-real.sh lean -j1 --stdin' >&2; exit 2; }
p="$(cd -- "$(dirname -- "$0")" && pwd)"
tmp="$(mktemp)"
trap 'rm -f -- "$tmp"' EXIT
{
  bash "$p/verify-poisson-prepared-cover.sh" cat
  cat "$p/PoissonReducedFirstBoxReal.lean.inc"
} >"$tmp"
if command -v sha256sum >/dev/null; then check=$(sha256sum < "$tmp"); else check=$(shasum -a 256 < "$tmp"); fi
[[ ${check%% *} = 733d2c0d1bb0f7f8ee451ce2aaf5bb7c141b351bf5840e487de1f907098bcdee ]]
"$@" <"$tmp"
