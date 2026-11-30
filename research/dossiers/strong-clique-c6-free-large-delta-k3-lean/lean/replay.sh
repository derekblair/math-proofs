#!/bin/bash
# Replay: compile the 7 CCKP43 modules (from ../../strong-clique-cckp-lemma43-lean/lean, PR #188) and then the 10 LD3 modules in
# dependency order; the #print axioms lines are emitted during compilation and diffed against axioms.out.
# Needs Lean v4.33.1 (lean-toolchain) and Mathlib at the revision in MATHLIB-REVISION.txt.
# Set MATHLIB_LEAN_PATH to `lake env printenv LEAN_PATH` from a Lake project pinned to that Mathlib revision.
# Optional: LEAN=/path/to/lean (default: lean on PATH), OUT=<dir for .olean files>,
#           RUN=<wrapper prefix, e.g. a memory-limiting runner> (default: none).
set -euo pipefail
cd "$(dirname "$0")"
: "${MATHLIB_LEAN_PATH:?set MATHLIB_LEAN_PATH (lake env printenv LEAN_PATH in a project pinned to the Mathlib revision)}"
LEAN=${LEAN:-lean}; RUN=${RUN:-}; OUT=${OUT:-$(mktemp -d)}; mkdir -p "$OUT/CCKP43" "$OUT/LD3"; export LEAN_PATH="$MATHLIB_LEAN_PATH:$OUT"
CCKP_SRC="$(cd ../../strong-clique-cckp-lemma43-lean/lean && pwd)"
for m in Defs Special PathLemma BipartitePath Claims44_45 Claim46_Main Sanity; do
  $RUN "$LEAN" -j1 -M 3000 -s 65536 -R "$CCKP_SRC" -o "$OUT/CCKP43/$m.olean" "$CCKP_SRC/CCKP43/$m.lean" > "$OUT/CCKP43_$m.out"
done
MODS="Defs TutteBergeEasy TutteBerge CommonC6 KST CaseU4 CaseU5_Accounting CaseU5_Algebra Main Sanity"
for m in $MODS; do
  $RUN "$LEAN" -j1 -M 3000 -s 65536 -R "$PWD" -o "$OUT/LD3/$m.olean" "$PWD/LD3/$m.lean" | tee "$OUT/LD3_$m.out"
done
for m in $MODS; do cat "$OUT/LD3_$m.out"; done | grep -E 'depends on axioms|does not depend on any axioms' > "$OUT/axioms_replay.out"
diff <(sort "$OUT/axioms_replay.out") <(sort axioms.out) && echo "axioms identical to the recorded run"
