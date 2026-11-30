#!/bin/bash
# Replay: compile the 7 modules in dependency order (their #print axioms lines are emitted during compilation) and diff against axioms.out.
# Needs Lean v4.33.1 (lean-toolchain) and Mathlib at the revision in MATHLIB-REVISION.txt.
# Set MATHLIB_LEAN_PATH to `lake env printenv LEAN_PATH` from a Lake project pinned to that Mathlib revision.
# Optional: LEAN=/path/to/lean (default: lean on PATH), OUT=<dir for .olean files>. Peak RSS ~2 GB (mostly file-backed .olean maps).
set -euo pipefail
cd "$(dirname "$0")"
: "${MATHLIB_LEAN_PATH:?set MATHLIB_LEAN_PATH (lake env printenv LEAN_PATH in a project pinned to the Mathlib revision)}"
LEAN=${LEAN:-lean}; OUT=${OUT:-$(mktemp -d)}; mkdir -p "$OUT/CCKP43"; LP="$MATHLIB_LEAN_PATH:$OUT"
for m in Defs Special PathLemma BipartitePath Claims44_45 Claim46_Main Sanity; do
  LEAN_PATH="$LP" "$LEAN" -j1 -M 3000 -s 65536 -R "$PWD" -o "$OUT/CCKP43/$m.olean" "CCKP43/$m.lean" | tee "$OUT/$m.out"
done
cat "$OUT"/{Defs,Special,PathLemma,BipartitePath,Claims44_45,Claim46_Main,Sanity}.out | grep -E 'depends on axioms|does not depend on any axioms' > "$OUT/axioms_replay.out"
diff <(sort "$OUT/axioms_replay.out") <(sort axioms.out) && echo "axioms identical to the recorded run"
