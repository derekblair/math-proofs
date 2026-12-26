#!/usr/bin/env bash
set -euo pipefail
[[ $# -ge 1 ]] || { echo 'usage: verify.sh lean -j1 --stdin' >&2; exit 2; }
p="$(cd -- "$(dirname -- "$0")" && pwd)"
input="$(mktemp)"
trap 'rm -f -- "$input"' EXIT
cat "$p/support-01.lean.inc" "$p/support-02.lean.inc" "$p/support-03.lean.inc" "$p/support-04.lean.inc" "$p/support-05.lean.inc" "$p/HighVarianceIV2.lean.inc" >"$input"
if command -v sha256sum >/dev/null; then
  check=$(sha256sum < "$input")
else
  check=$(shasum -a 256 < "$input")
fi
[[ ${check%% *} = 80a03fa130a2094a9cd48978b3971b054182fffdd7602e84542f9568e1fb71be ]]
"$@" < "$input"
