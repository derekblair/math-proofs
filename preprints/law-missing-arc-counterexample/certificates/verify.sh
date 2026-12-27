#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN:?absolute path to existing pinned Lean v4.34.1 binary}"
: "${MATHLIB_PACKAGES:?existing pinned mathlib package directory}"
: "${LEAN_MEMORY_MIB:?safely admitted host-specific cap in MiB}"
test "$(git -C "$MATHLIB_PACKAGES/mathlib" rev-parse HEAD)" = d13f23b723b8a846827a245b89c10fc7d3f11612
"$LEAN" --version | grep -F 'version 4.34.1'
export LEAN_PATH="$(printf '%s:' "$MATHLIB_PACKAGES"/*/.lake/build/lib/lean)"
out=$(mktemp -d)
echo "Replay logs: $out"
"$LEAN" -M"$LEAN_MEMORY_MIB" -j1 -T0 -t0 -DwarningAsError=true -o "$out/LawMissingArcCounterexample2.olean" LawMissingArcCounterexample2.lean >"$out/cross.log" 2>&1
python3 - "$out/cross.log" <<'PY'
from pathlib import Path
import re, sys
text = Path(sys.argv[1]).read_text()
assert not re.search(r'\b(sorryAx|native_decide|Lean\.ofReduceBool)\b|error:|warning:',text)
allowed = {"propext", "Classical.choice", "Quot.sound"}
expect = {"source_hypothesis":allowed, "affine_injective_finite":set(), "finite_no_lift":allowed, "no_sum_system_lift":allowed}
got = {}
for line in text.splitlines():
    m = re.fullmatch(r"'LawMissingArc2\.([^']+)' depends on axioms: \[([^\]]*)\]",line)
    if m: got[m.group(1)]={x.strip() for x in m.group(2).split(',') if x.strip()}
    m = re.fullmatch(r"'LawMissingArc2\.([^']+)' does not depend on any axioms",line)
    if m: got[m.group(1)]=set()
assert got == expect,got
print("PASS: four named standard-only or axiom-free audits")
PY
