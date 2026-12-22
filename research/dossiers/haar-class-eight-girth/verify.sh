#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
mathlib=$(cd "${1:?usage: verify.sh /path/to/built/mathlib4}" && pwd)
expected=d13f23b723b8a846827a245b89c10fc7d3f11612
[[ $(git -C "$mathlib" rev-parse HEAD) == "$expected" ]]
lean --version | grep -F 'version 4.34.1'
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$(find "$mathlib/.lake" -maxdepth 8 -type d -path '*/.lake/build/lib/lean' | paste -s -d ':' -)"
for mod in HaarClassEightWord HaarClassEightClosure HaarClassEightGraphGeneric HaarClassEight; do
  lean --trust=0 -DwarningAsError=true --root="$root" -o "$out/$mod.olean" "$root/$mod.lean"
done
