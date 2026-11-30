#!/usr/bin/env bash
# Run from a math-proofs checkout with its pinned Lake dependencies built.
set -euo pipefail
p="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
lake env lean --version
for name in FiniteCountingProducts DeterministicCountingGate DisjointCountingBranches SkeletonSupportGate PositiveBlockWords TwoMarkedRuns NfaDilationPowers DilationEventually OrdinaryDilation DilationGlobalBound InflatedAllocations AutomatonExponentStep InfiniteExponentFamily BinaryEightStates BinaryEightBound; do
  lake env lean --root="$p" -o "$build/$name.olean" "$p/$name.lean"
done
