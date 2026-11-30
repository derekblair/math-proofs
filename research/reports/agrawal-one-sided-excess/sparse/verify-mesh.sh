#!/usr/bin/env bash
set -euo pipefail
[[ $# -ge 1 ]] || { echo 'usage: verify-mesh.sh lean -j1 --stdin' >&2; exit 2; }
p="$(cd -- "$(dirname -- "$0")" && pwd)"
tmp="$(mktemp)"
trap 'rm -f -- "$tmp"' EXIT
{
  bash "$p/verify-fit.sh" cat
  cat "$p/SignedMeshLemmas.lean.inc"
} >"$tmp"
if command -v sha256sum >/dev/null; then check=$(sha256sum < "$tmp"); else check=$(shasum -a 256 < "$tmp"); fi
[[ ${check%% *} = 4dacce8ae11937269d9560f1a7585f764a1347b4f1fcc8eb7e2631d7273d56e4 ]]
"$@" <"$tmp"
