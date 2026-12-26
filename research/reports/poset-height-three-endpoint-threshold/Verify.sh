#!/usr/bin/env bash
# Run from a configured math-proofs checkout with the desired Lean/Mathlib pin.
set -euo pipefail
source_dir="$(cd "$(dirname "$0")" && pwd)"
build_dir="$(mktemp -d)"
trap 'rm -rf "$build_dir"' EXIT
for module in EndpointArithmetic PosetSeparatorSwap IntervalEndpointSeparator IntervalCanonicalThreshold PosetTwinBalance IntervalBalance IntervalCanonicalization; do
  LEAN_PATH="$build_dir${LEAN_PATH:+:$LEAN_PATH}" lake env lean --root="$source_dir" \
    -o "$build_dir/$module.olean" "$source_dir/$module.lean"
done
