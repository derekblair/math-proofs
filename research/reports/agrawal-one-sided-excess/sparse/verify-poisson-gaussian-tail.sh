#!/usr/bin/env bash
set -euo pipefail
[[ $# -ge 1 ]] || { echo 'usage: verify-poisson-gaussian-tail.sh lean -j1 --stdin' >&2; exit 2; }
p="$(cd -- "$(dirname -- "$0")" && pwd)"
tmp="$(mktemp)"
trap 'rm -f -- "$tmp"' EXIT
cat "$p/PoissonDensity.lean" "$p/PoissonGaussianTail.lean.inc" >"$tmp"
if command -v sha256sum >/dev/null; then check=$(sha256sum < "$tmp"); else check=$(shasum -a 256 < "$tmp"); fi
[[ ${check%% *} = cdf36e42894ecdca2e02c574ea417f485fd2a325c3692e47f71d0ae06907451d ]]
"$@" <"$tmp"
