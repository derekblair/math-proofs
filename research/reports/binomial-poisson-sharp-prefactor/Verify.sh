#!/usr/bin/env bash
set -euo pipefail
p="$(cd "$(dirname "$0")" && pwd)"
node "$p/replay.js"
lake env lean --version
for name in AngularRatio PoissonCutoffs; do
  lake env lean "$p/$name.lean"
done
