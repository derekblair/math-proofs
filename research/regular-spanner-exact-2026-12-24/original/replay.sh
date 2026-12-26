#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0
cd "$(dirname "$0")"
sha256sum -c SOURCE-SHA256SUMS
: "${LEAN:?Path to pinned Lean 4.35.0}"
: "${MATHLIB_LEAN_PATH:?Pinned golden cache library directories}"
: "${LEAN_MEMORY_MB:?Approved machine-specific memory cap in MiB}"
"$LEAN" --version
mkdir -p build
export LEAN_PATH="$PWD/build:$MATHLIB_LEAN_PATH"
while IFS= read -r module; do
  mkdir -p "build/$(dirname "$module")"
  echo "VERIFY $module"
  "$LEAN" --trust=0 -DwarningAsError=true -M "$LEAN_MEMORY_MB" -j1 -R "$PWD/src" -o "build/${module%.lean}.olean" "src/$module"
done < build-order.txt
