#!/bin/bash
# Replay: compile the two modules and print axioms. Needs Lean v4.33.1 and Mathlib at the revision in MATHLIB-REVISION.txt.
# Set MATHLIB_LEAN_PATH to `lake env printenv LEAN_PATH` from a Lake project pinned to that Mathlib revision.
set -euo pipefail
cd "$(dirname "$0")"
: "${MATHLIB_LEAN_PATH:?set MATHLIB_LEAN_PATH (lake env printenv LEAN_PATH in a project pinned to the Mathlib revision)}"
LP="$MATHLIB_LEAN_PATH:$PWD"
for f in GkDisproof GkBridge; do LEAN_PATH="$LP" lean -j1 -M 3000 -s 65536 -o $f.olean $f.lean; done
LEAN_PATH="$LP" lean -j1 -M 3000 axioms_v2.lean | tee axioms_replay.out
diff <(sort axioms_replay.out) <(sort axioms_v2.out) && echo "axioms identical to the recorded run"
