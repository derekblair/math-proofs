#!/usr/bin/env bash
set -euo pipefail
[[ $# -ge 1 ]] || { echo 'usage: verify-poisson-existing-micro.sh lean -j1 --stdin' >&2; exit 2; }
p="$(cd -- "$(dirname -- "$0")" && pwd)"
tmp="$(mktemp)"
trap 'rm -f -- "$tmp"' EXIT
{
  bash "$p/verify-poisson-certified-caps.sh" cat
  cat "$p/PoissonExistingDefinitions.lean.inc" "$p/PoissonExistingBridge.lean.inc"
} >"$tmp"
if command -v sha256sum >/dev/null; then check=$(sha256sum < "$tmp"); else check=$(shasum -a 256 < "$tmp"); fi
[[ ${check%% *} = ed525b8f78acb73f88ee3759a13eb7b0991efe69c730fa905d240188c3cb96c3 ]]
"$@" <"$tmp"
