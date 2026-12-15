#!/usr/bin/env bash
set -euo pipefail
a="$(cd "$(dirname "$0")" && pwd)"
w="$(mktemp -d)"
trap 'rm -rf "$w"' EXIT
cp "$a"/{AllOddFibres,HamiltonFiberListSpec,HamiltonFiberMaskSpec,HamiltonFiberPublishedBridge}.lean "$w"
cd "$w"
export LEAN_PATH="$w${LEAN_PATH:+:$LEAN_PATH}"
lean -o AllOddFibres.olean AllOddFibres.lean
lean -o HamiltonFiberListSpec.olean HamiltonFiberListSpec.lean
lean -o HamiltonFiberMaskSpec.olean HamiltonFiberMaskSpec.lean
lean HamiltonFiberPublishedBridge.lean
