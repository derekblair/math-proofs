#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN:?Provide path to the pinned Lean 4.34.1 binary}"
: "${MATHLIB_PACKAGES:?Provide path to the pinned Mathlib package directory}"
: "${LEAN_MEMORY_MIB:=32768}"
expected=d13f23b723b8a846827a245b89c10fc7d3f11612
actual=$(git -C "$MATHLIB_PACKAGES/mathlib" rev-parse HEAD)
test "$actual" = "$expected"
"$LEAN" --version | grep -F 'version 4.34.1' | grep -F 5045d0056413266e57c625dcd7c365b10e377c52
export LEAN_PATH="$(printf '%s:' "$MATHLIB_PACKAGES"/*/.lake/build/lib/lean)"
out=$(mktemp -d)
echo "Replay logs: $out"
for f in ParallelDRC3 ChainProjection9 InducedGridFourPaths ParityJoin2 UniformDRC3 DiamondDRC PlanarDRC-FKG; do
    "$LEAN" -t0 -M"$LEAN_MEMORY_MIB" -j1 -T0 -DwarningAsError=true "$f.lean" >"$out/$f.log" 2>&1
    echo "$f PASS"
done
python3 - "$out" <<'PY'
from pathlib import Path
import re, sys
out = Path(sys.argv[1])
allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = {
    "ParallelDRC3":22, "ChainProjection9":27, "InducedGridFourPaths":7,
    "ParityJoin2":10, "UniformDRC3":9, "DiamondDRC":10, "PlanarDRC-FKG":10,
}
for name, count in expected.items():
    n=0
    for line in (out / (name+".log")).read_text().splitlines():
        assert "error:" not in line and "warning:" not in line, (name,line)
        if "depends on axioms:" in line:
            assert set(re.findall(r"[A-Za-z][A-Za-z0-9_.]*", line.split("depends on axioms:")[1])) <= allowed, (name,line)
            n+=1
        elif "does not depend on any axioms" in line:
            n+=1
    assert n==count,(name,n,count)
print("PASS: seven modules; 95 standard-only or axiom-free audits.")
PY
