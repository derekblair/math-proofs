#!/usr/bin/env bash
set -euo pipefail
p="$(cd "$(dirname "$0")" && pwd)"
for name in center-lower poisson-tail-628 local-hessian compact-upper; do
  node "$p/$name.js"
done
lake env lean --version
lake env lean "$p/ExtremumKernel.lean"
