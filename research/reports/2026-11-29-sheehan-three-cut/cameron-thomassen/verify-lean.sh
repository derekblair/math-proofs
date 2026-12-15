#!/usr/bin/env bash
set -euo pipefail
a="$(cd "$(dirname "$0")" && pwd)"
b="$a/../all-odd-fibers"
w="$(mktemp -d)"
trap 'rm -rf "$w"' EXIT
cp "$b"/{AllOddFibres,HamiltonFiberListSpec,HamiltonFiberMaskSpec,HamiltonFiberPublishedBridge}.lean "$w"
cp "$a"/SheehanCameronThomassen{Seeds,Single}.lean "$w"
cd "$w"
export LEAN_PATH="$w${LEAN_PATH:+:$LEAN_PATH}"
for t in AllOddFibres HamiltonFiberListSpec HamiltonFiberMaskSpec HamiltonFiberPublishedBridge SheehanCameronThomassenSeeds; do
  lean -o "$t.olean" "$t.lean"
done
lean SheehanCameronThomassenSingle.lean
