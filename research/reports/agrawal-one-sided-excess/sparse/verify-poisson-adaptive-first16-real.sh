#!/usr/bin/env bash
set -euo pipefail
[[ $# -ge 1 ]] || { echo 'usage: verify-poisson-adaptive-first16-real.sh lean -j1 --stdin' >&2; exit 2; }
p="$(cd -- "$(dirname -- "$0")" && pwd)"
tmp="$(mktemp)"
trap 'rm -f -- "$tmp"' EXIT
{
  bash "$p/verify-poisson-reduced-first-box-real.sh" cat
  cat "$p/AdaptivePartitionAddon.lean.inc"
  printf '\nnamespace AgrawalIV1\n'
  cat "$p/AdaptivePrepared16Addon.lean.inc" "$p/AdaptiveRealBoundsAddon.lean.inc"
} >"$tmp"
if command -v sha256sum >/dev/null; then check=$(sha256sum < "$tmp"); else check=$(shasum -a 256 < "$tmp"); fi
[[ ${check%% *} = 492692d3736da8e97517ca19f8b022f429a2dd65c56b44fab26af2e2f88da819 ]]
"$@" <"$tmp"
