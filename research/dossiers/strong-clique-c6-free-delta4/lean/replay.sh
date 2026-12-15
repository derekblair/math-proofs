#!/bin/bash
# Replay the Lean side: compile the 12 modules in dependency order, re-emit the 35 CNFs from Lean, compare with ../cnf byte for byte.
# Needs Lean v4.33.1 and Mathlib at MATHLIB-REVISION.txt; set MATHLIB_LEAN_PATH to `lake env printenv LEAN_PATH` of a project pinned to it.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"; B="$(mktemp -d)"; trap 'rm -rf "$B"' EXIT
: "${MATHLIB_LEAN_PATH:?set MATHLIB_LEAN_PATH}"
cp "$here"/l149/*.lean "$here"/{HkDisproof,HkBridge,ReductionC6,CasesC6,CNFC6,CutsD4,SoundnessC6}.lean "$B"/
mkdir -p "$B/cnf_lean"
sed "s|let outDir := \"/workspace/research/STRC6/d4/cnf\"|let outDir := \"$B/cnf_lean\"|" "$here/EmitC6.lean" > "$B/VerifyEmit.lean"
grep -q "$B/cnf_lean" "$B/VerifyEmit.lean" || { echo "outDir patch failed"; exit 1; }
LP="$MATHLIB_LEAN_PATH:$B"
LEAN="${LEAN:-$(command -v lean)}"; RUN="${RUN:-}"   # optional RUN: a resource-limiting wrapper prefix
for m in CNF Reduction Reduction6 Lemmas6 Soundness HkDisproof HkBridge ReductionC6 CasesC6 CNFC6 CutsD4 SoundnessC6; do
  $RUN env LEAN_PATH="$LP" "$LEAN" -j1 -M 3000 -s 65536 -R "$B" -o "$B/$m.olean" "$B/$m.lean"
done
$RUN env LEAN_PATH="$LP" "$LEAN" -j1 -M 3000 -s 65536 -R "$B" "$B/VerifyEmit.lean"
diff -rq "$B/cnf_lean" "$here/../cnf" --exclude='*.json' --exclude='*.tsv' && echo "35 Lean-emitted CNFs identical to ../cnf"
cat > "$B/Ax.lean" <<'AX'
import SoundnessC6
#print axioms Erdos149.c6free_strong_clique_bound_deg4_mathlib
#print axioms Erdos149.c6free_strong_clique_deg4_conditional
#print axioms STRC6.conj7_false_mathlib
AX
$RUN env LEAN_PATH="$LP" "$LEAN" -j1 -M 3000 "$B/Ax.lean"
