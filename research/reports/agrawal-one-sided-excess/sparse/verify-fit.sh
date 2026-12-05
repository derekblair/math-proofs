#!/usr/bin/env bash
set -euo pipefail
[[ $# -ge 1 ]] || { echo 'usage: verify-fit.sh lean -j1 --stdin' >&2; exit 2; }
p="$(cd -- "$(dirname -- "$0")" && pwd)"
tmp="$(mktemp)"
trap 'rm -f -- "$tmp"' EXIT
{
  bash "$p/../high-variance/verify-128.sh" cat | sed 's/^#print axioms .*//'
  cat "$p/ActualSignedScore.lean.inc"
} >"$tmp"
if command -v sha256sum >/dev/null; then check=$(sha256sum < "$tmp"); else check=$(shasum -a 256 < "$tmp"); fi
[[ ${check%% *} = 79068dc6ca4226936f9fa083dac31f6da6fded7955209ceb3991f2fc61f77868 ]]
"$@" <"$tmp"
