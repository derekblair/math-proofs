#!/usr/bin/env bash
set -euo pipefail
d="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
base="$d/../nfa-nested-minimum-exponents"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
lake env lean --version
lake env lean --root="$base" -o "$build/FiniteCountingProducts.olean" "$base/FiniteCountingProducts.lean"
for f in EndpointTier25 EndpointTier25Budget Separator10; do
  lake env lean --root="$d" -o "$build/$f.olean" "$d/$f.lean"
done
