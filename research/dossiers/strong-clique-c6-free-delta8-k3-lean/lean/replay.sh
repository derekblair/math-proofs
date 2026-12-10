#!/bin/bash
# Replay: compile CCKP43 (PR #188), LD3 (PR #204), LD10 (PR #208) and then the 20 LD8 modules in dependency order; the #print axioms lines emitted
# during compilation are diffed against axioms.out.
# Needs Lean v4.33.1 (lean-toolchain) and Mathlib at the revision in MATHLIB-REVISION.txt.
# Set MATHLIB_LEAN_PATH to `lake env printenv LEAN_PATH` from a Lake project pinned to that Mathlib revision.
# Optional: LEAN=/path/to/lean (default: lean on PATH), OUT=<dir for .olean files>, RUN=<wrapper prefix> (default: none).
set -euo pipefail
cd "$(dirname "$0")"
: "${MATHLIB_LEAN_PATH:?set MATHLIB_LEAN_PATH (lake env printenv LEAN_PATH in a project pinned to the Mathlib revision)}"
LEAN=${LEAN:-lean}; RUN=${RUN:-}; OUT=${OUT:-$(mktemp -d)}; mkdir -p "$OUT/CCKP43" "$OUT/LD3" "$OUT/LD10" "$OUT/LD8"; export LEAN_PATH="$MATHLIB_LEAN_PATH:$OUT"
CCKP_SRC="$(cd ../../strong-clique-cckp-lemma43-lean/lean && pwd)"; LD3_SRC="$(cd ../../strong-clique-c6-free-large-delta-k3-lean/lean && pwd)"; LD10_SRC="$(cd ../../strong-clique-c6-free-delta10-k3-lean/lean && pwd)"
for m in Defs Special PathLemma BipartitePath Claims44_45 Claim46_Main Sanity; do
  $RUN "$LEAN" -j1 -M 3000 -s 65536 -R "$CCKP_SRC" -o "$OUT/CCKP43/$m.olean" "$CCKP_SRC/CCKP43/$m.lean" > "$OUT/CCKP43_$m.out"
done
for m in Defs TutteBergeEasy TutteBerge CommonC6 KST CaseU4 CaseU5_Accounting CaseU5_Algebra Main Sanity; do
  $RUN "$LEAN" -j1 -M 3000 -s 65536 -R "$LD3_SRC" -o "$OUT/LD3/$m.olean" "$LD3_SRC/LD3/$m.lean" > "$OUT/LD3_$m.out"
done
for m in CaseU4_K3 CaseU4_D10 CaseU5_SumBound CaseU5_Algebra_D10 Main Sanity; do
  $RUN "$LEAN" -j1 -M 3000 -s 65536 -R "$LD10_SRC" -o "$OUT/LD10/$m.olean" "$LD10_SRC/LD10/$m.lean" > "$OUT/LD10_$m.out"
done
MODS="CommonP3u P5FreeConn P5Free CaseU_Le2_Tools CaseU_Le2_D8 CaseU5_SumExact CaseU5_N43 CaseU5_N2 CaseU5_D8 ExtR3 FiveVertGe7 CaseU3_Tools CaseU3_D8 CaseU4_Tools_D8 CaseU4_Cases_D8 CaseU4_K2_2K1_D8 CaseU4_Algebra_D8 CaseU4_D8 Main Sanity"
for m in $MODS; do
  $RUN "$LEAN" -j1 -M 3000 -s 65536 -R "$PWD" -o "$OUT/LD8/$m.olean" "$PWD/LD8/$m.lean" | tee "$OUT/LD8_$m.out"
done
for m in $MODS; do cat "$OUT/LD8_$m.out"; done | grep -E 'depends on axioms|does not depend on any axioms' > "$OUT/axioms_replay.out"
diff <(sort "$OUT/axioms_replay.out") <(sort axioms.out) && echo "axioms identical to the recorded run"
