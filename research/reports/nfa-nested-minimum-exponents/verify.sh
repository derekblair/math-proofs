#!/usr/bin/env bash
# Run from a math-proofs checkout with its pinned Lake dependencies built.
set -euo pipefail
p="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
lake env lean --version
lake env lean --root="$p" "$p/TwoMarkedRuns.lean"
lake env lean --root="$p" "$p/NfaDilationPowers.lean"
