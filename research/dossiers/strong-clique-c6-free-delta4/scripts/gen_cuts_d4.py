#!/usr/bin/env python3
"""Emit STRC6/CutsD4.lean from d4_cuts.json with per-case valid lemmas (stays well below maxRecDepth)."""
import json

with open("/workspace/research/STRC6/d4/d4_cuts.json") as f:
    data = json.load(f)

lines = [
    "/-",
    "  Pruned C6-cut tables for all 34 cases of `Δ = 4, T = 12` (`n ≤ 16`).",
    "  Generated from proof-core pruning (`drat-trim -c`) in `d4/d4_cuts.json`.",
    "-/",
    "",
    "import CNFC6",
    "",
    "namespace Erdos149",
    "",
]

names = []
for entry in data:
    n = entry["n"]
    r0 = entry["r0"]
    cuts = entry["core_cuts"]
    nm = f"cuts_d4_n{n}_r{r0}"
    names.append((n, r0, nm))
    if not cuts:
        lines.append(f"def {nm} : List C6Tuple := []")
    else:
        lines.append(f"def {nm} : List C6Tuple := [")
        for j in range(0, len(cuts), 4):
            chunk = cuts[j:j+4]
            sep = "," if j + 4 < len(cuts) else ""
            s = ", ".join(f"({c[0]}, {c[1]}, {c[2]}, {c[3]}, {c[4]}, {c[5]})" for c in chunk)
            lines.append(f"  {s}{sep}")
        lines.append("]")
    lines.append(f"lemma {nm}_valid : ({nm}.all (validC6Tuple {n})) = true := by decide")
    lines.append("")

lines.append("/-- Pruned C6-cut table: `(n, r0, coreC6Cuts)` for all 34 `(n, r0)` cells of `Δ = 4, T = 12`. -/")
lines.append("def cutsD4List : List (ℕ × ℕ × List C6Tuple) := [")
for idx, (n, r0, nm) in enumerate(names):
    comma = "," if idx + 1 < len(names) else ""
    lines.append(f"  ({n}, {r0}, {nm}){comma}")
lines.extend([
    "]",
    "",
    "theorem cutsD4List_length : cutsD4List.length = 34 := rfl",
    "",
    "theorem cutsD4List_valid :",
    "    cutsD4List.all (fun p => p.2.2.all (validC6Tuple p.1)) = true := by",
    "  unfold cutsD4List",
    "  simp only [List.all_cons, List.all_nil, Bool.and_true,",
])
for idx, (_, _, nm) in enumerate(names):
    sep = "," if idx + 1 < len(names) else "]"
    lines.append(f"    {nm}_valid{sep}")

lines.extend([
    "",
    "/-- Lookup cuts for `(n, r0)` in `cutsD4List`. -/",
    "def cutsForD4 (n r0 : ℕ) : List C6Tuple :=",
    "  match cutsD4List.find? (fun p => p.1 == n && p.2.1 == r0) with",
    "  | some p => p.2.2",
    "  | none => []",
    "",
    "end Erdos149",
    "",
])

with open("/workspace/research/STRC6/CutsD4.lean", "w") as f:
    f.write("\n".join(lines))
print(f"Wrote CutsD4.lean with {len(data)} cases and {sum(len(e['core_cuts']) for e in data)} core cuts.")
