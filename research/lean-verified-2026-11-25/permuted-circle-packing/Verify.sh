#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
project="$(cd "$src/../../../lean" && pwd)"
# Share the repository pins with the central verifier.
ELAN_TOOLCHAIN="$(cat "$project/lean-toolchain")"
export ELAN_TOOLCHAIN
expected="$(python3 -c 'import json, sys; print(next(p["rev"] for p in json.load(open(sys.argv[1]))["packages"] if p["name"] == "mathlib"))' "$project/lake-manifest.json")"
mathlib="$(cd "${1:?pass the Mathlib checkout pinned by lean/lake-manifest.json}" && pwd)"
result="$(realpath -m "${2:-./verification}")"
mkdir -p "$result"
test "$(git -C "$mathlib" rev-parse HEAD)" = "$expected"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
modules=(Packing Permutation Cardinal OrderBounds Limit Clip Rotation PlaneMeasure PolarMembership FiniteIndices CellSets RotateMeasure CellArrangement Interpretation PolarMeasure RadialMeasure DiskMeasure SectorNumeric CapIntegral LocalArea Density Question55 LiteralPaper)
for m in "${modules[@]}"; do cp "$src/$m.lean" "$build/"; done
(cd "$mathlib" && lean --version > "$result/toolchain.log")
(cd "$mathlib" && LEAN_NUM_THREADS=1 lake build Mathlib.Analysis.SpecialFunctions.PolarCoord Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds Mathlib.Analysis.SpecialFunctions.Integrals.Basic) >"$result/dependencies.log" 2>&1
export LEAN_PATH="$build:$mathlib/.lake/build/lib/lean"
for p in "$mathlib"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$p"; done
for m in "${modules[@]}"; do
  echo "Build $m"
  lean -j1 --root="$build" -o "$build/$m.olean" "$build/$m.lean"
done 2>&1 | tee "$result/build.log"
grep -F 'depends on axioms:' "$result/build.log" > "$result/axioms.log"
awk '
/depends on axioms:/ {
  s=$0
  sub(/^.*depends on axioms: *\[/,"",s)
  sub(/\].*$/,"",s)
  l=split(s,arr,/, */)
  for (i=1;i<=l;i++) if(arr[i]!="propext" && arr[i]!="Classical.choice" && arr[i]!="Quot.sound") { print "Unexpected axiom " arr[i]; bad=1 }
}
END { exit bad }
' "$result/axioms.log"
for m in "${modules[@]}"; do
  leanchecker -v "$m"
  echo "Kernel replay passed: $m"
done 2>&1 | tee "$result/replay.log"
python "$src/test.py" > "$result/independent-arithmetic.log"
