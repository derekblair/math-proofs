#!/usr/bin/env bash
set -euo pipefail
[[ $# -ge 1 ]] || { echo 'usage: verify-128.sh lean -j1 --stdin' >&2; exit 2; }
p="$(cd -- "$(dirname -- "$0")" && pwd)"
input="$(mktemp)"
trap 'rm -f -- "$input"' EXIT
cat "$p/support-01.lean.inc" "$p/support-02.lean.inc" "$p/support-03.lean.inc" "$p/support-04.lean.inc" "$p/support-05.lean.inc" "$p/HighVariance128.lean.inc" >"$input"
if command -v sha256sum >/dev/null; then
  check=$(sha256sum < "$input")
else
  check=$(shasum -a 256 < "$input")
fi
[[ ${check%% *} = abd03ce2c43d78e77ac90ab1050bfda5274449f07d740d286aad145e42faf585 ]]
"$@" < "$input"
