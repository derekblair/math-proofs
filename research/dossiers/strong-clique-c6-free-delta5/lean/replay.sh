#!/bin/bash
# Replay the Lean side of the Delta <= 5 result: compile the 27 modules in dependency order (sources only, no prebuilt .olean),
# re-emit the 180 leaf CNFs from Lean, check them against ../manifests/lean_cnf_sha256.txt, and print axioms.
# Needs Lean v4.33.1 + Mathlib at MATHLIB-REVISION.txt: set MATHLIB_LEAN_PATH (`lake env printenv LEAN_PATH` of a project pinned to it).
# Optional: LEAN (lean binary), RUN (resource-limiting wrapper prefix), CNF_OUT (keep the emitted CNFs there for scripts/recertify.sh).
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"; B="$(mktemp -d)"; trap 'rm -rf "$B"' EXIT
: "${MATHLIB_LEAN_PATH:?set MATHLIB_LEAN_PATH}"
LEAN="${LEAN:-$(command -v lean)}"; RUN="${RUN:-}"; CNF="${CNF_OUT:-$B/cnf}"; mkdir -p "$CNF"
cp "$here"/base/*.lean "$here"/base/l149/*.lean "$here"/d5_lemmas/*.lean "$here"/d5_batch/*.lean "$B"/
LP="$MATHLIB_LEAN_PATH:$B"
for m in Reduction Reduction6 Lemmas6 CNF Soundness HkDisproof HkBridge ReductionC6 CasesC6 CNFC6 CutsD4 SoundnessC6 \
         BoundsD5 Swap01D5 OPathFreeD5 ProfileSortD5 CNFC6_D5 BridgeD5 CutsD5_r5 CutsD5_r6 CutsD5_r7 CutsD5_r8 CutsD5_r9 CutsD5_r10 \
         LeavesD5 HairyK5 SoundnessC6_D5; do
  $RUN env LEAN_PATH="$LP" "$LEAN" -j1 -M 3000 -s 65536 -R "$B" -o "$B/$m.olean" "$B/$m.lean"
done
$RUN env LEAN_PATH="$LP" D5_EMIT_DIR="$CNF" "$LEAN" -j1 -M 3000 -s 65536 -R "$B" "$B/EmitC6_D5.lean"
(cd "$CNF" && sha256sum -c --quiet "$here/../manifests/lean_cnf_sha256.txt") && echo "180/180 Lean-emitted CNFs match manifests/lean_cnf_sha256.txt"
[ "$(ls "$CNF"/*.cnf | wc -l)" -eq 180 ] || { echo "expected 180 CNFs"; exit 1; }
cat > "$B/Ax.lean" <<'AX'
import SoundnessC6_D5
#print axioms Erdos149.c6free_strong_clique_bound_deg5_mathlib
#print axioms Erdos149.c6free_strong_clique_bound_deg5_conditional
#print axioms Erdos149.hairyK5_sharpness
#print axioms Erdos149.cnfD5List_valid
AX
$RUN env LEAN_PATH="$LP" "$LEAN" -j1 -M 3000 "$B/Ax.lean"
