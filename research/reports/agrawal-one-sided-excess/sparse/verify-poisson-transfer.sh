#!/usr/bin/env bash
set -euo pipefail
[[ $# -ge 1 ]] || { echo 'usage: verify-poisson-transfer.sh lean -j1 --stdin' >&2; exit 2; }
p="$(cd -- "$(dirname -- "$0")" && pwd)"
tmp="$(mktemp)"
trap 'rm -f -- "$tmp"' EXIT
{
  bash "$p/verify-slab.sh" cat
  cat "$p/PoissonTransfer.lean.inc"
} >"$tmp"
if command -v sha256sum >/dev/null; then check=$(sha256sum < "$tmp"); else check=$(shasum -a 256 < "$tmp"); fi
[[ ${check%% *} = f088b52af0b9a45817bace78273757bb7ba03fd23eed104beb409e192a411c68 ]]
"$@" <"$tmp"
