# Verification of PR #175 · Local degree spread

**PASS for the headline descent inequality and its stated consequences.** The proof starts with an arbitrary finite oriented graph and minimality among all counterexamples to the triangle case. It derives the graph counts, the smaller induced counterexample test, the general bound in Theorem 1 and both refinements in Theorem 2.

[Paper](preprints/caccetta-haggkvist-local/paper.pdf) · [TeX](preprints/caccetta-haggkvist-local/paper.tex) · [Lean](lean/MathProofs/CHLocal/Main.lean) · [Proof guide](lean/docs/caccetta-haggkvist-local.md) · [Original statement](research/caccetta-haggkvist-local/README.md)

## What changed

The incoming head was `5255bb9e35fb20a6cd97bd437b1acfc256cb322f`. The first step merged master `324d25f28ac9f7a1459ec0a558a6fd69b65c8106` in `c3bb21a63f448950f6fde6fb14c12e23e00d245d`. The merge preserved both the original dossier and master's Lean and manuscript trees. All 94 entries of the eight dossier checksum lists matched. Dossier programs were treated as data only. The archived files were preserved byte for byte, including three lines with trailing spaces in the incoming dossier.

The original [Local.lean](research/caccetta-haggkvist-local/Local.lean) took the counting identities, bound on the sum of local minima and moment expansions as scalar hypotheses. In particular, `general_budget` alone did not prove the graph theorem. The five modules under [CHLocal](lean/MathProofs/CHLocal/) supply the missing arguments. The repository umbrella imports `MathProofs.CHLocal.Main`.

During verification, master advanced through PRs #171 and #173 to `41d9053bd0b1a5dca540707d52b6e35f491cf440`. Merge `a42aa64b3331f79c24fcd74408e6be6d68030a08` retained the union of the umbrella imports. The five verified sources, dependency manifest, toolchain and TeX source were unchanged. All five source hashes were checked again after the merge.

## Recheck after PR #174

**PASS at merged head `9b6b19013da3d367cbbbd19c46dd7592b2361caa`.** This merge combines PR #175 at `adcef6a8c2f02f511dcfd6954f354efe3d109cfb` with master at `795e6ef3f1c3a2d6c3ae54bd4f6842a7d787f6c1`. The [manuscript list](CONTENTS.md) and [umbrella module](lean/Mathproofs.lean) preserve both parents’ entries in order. Each of `MathProofs.PooledExposure` and `MathProofs.CHLocal.Main` appears once.

On 15 December 2026 from 13:56:01 to 13:56:13 UTC, I rebuilt all five [CHLocal modules](lean/MathProofs/CHLocal/) on nibbles under an exclusive `flock` on `/tmp/math-lean-build.lock`. Every space check showed at least 474 GB free. The build used Lean 4.35.0, an empty output directory and pinned dependencies. All nine dependency revisions matched the manifest. All five compilations passed with warnings treated as errors, and `leanchecker` replayed each module successfully. The source hashes matched before and after the build. The CHLocal tree remains `2fe4ddd64e4ac3fee0843c8e989eda2163ff8c6f`.

The source scan found zero occurrences of `sorry`, `admit`, `native_decide` or custom axiom declarations. All 21 `#print axioms` queries returned exactly `propext`, `Classical.choice` and `Quot.sound`. The transitive audit found **zero nonstandard axioms across 151 declarations** (Graph 62, Triples 14, Count 34, Spread 27, Main 14).

The TeX and four-page A4 PDF match the pre-merge files byte for byte and have the SHA-256 values listed [below](#paper). All four pages rendered correctly. An independent enumeration reproduced the worked example and all five rows of the finite checks. All 94 entries in the eight dossier checksum lists matched.

## Statement comparison

All names below are in `CHLocal.Digraph`. The graph has an asymmetric arc relation. `counterexample_iff` identifies the hypotheses as a nonempty vertex set, no cyclic triangle and $n\le3\delta$. `Smallest` quantifies over all finite oriented counterexamples. It does not assume that the graph is regular, saturated, weighted or connected.

Let $a_v,b_v$ denote outdegree and indegree, $\delta$ the minimum outdegree, $M$ the number of arcs, $P$ the number of three-element sets inducing a single arc, and $m_v$ the least internal outdegree in the outneighborhood of $v$. For $v\to u$, let $c_{vu}$ count common successors and set $R=\sum_{v\to u}(c_{vu}-m_v)$. The inequality proved by `minimum_spread` is

$$
(3\delta-n+1)M+P+2\sum_v(a_v-\delta)b_v+
\sum_v(b_v-\delta)^2+\delta(M-n\delta)\ \le\ 3R.
$$

| Claim | Lean evidence |
| --- | --- |
| Common successors are precisely the induced outdegree. | `induced_degree`, `localMin_attained` |
| The marked-arc count gives unordered single-arc triples with multiplicity one. | `singles_eq_card` gives equality with the cardinality of `singleSets`. |
| Every transitive triple has one source, middle and sink. | `transitive` counts an ordered arc with a common successor. `goodman` proves $3T=\sum_v(a_v+b_v)^2-nM+P$ by summing the three transitive orders. |
| A failure of the spread bound yields a smaller counterexample. | `spread_identity` gives the exact difference $\sum_v a_v(a_v-1-3m_v)$ under triangle freedom alone. `descent_test` returns the induced graph and the strict order comparison. |
| Every term on the left is nonnegative, and the first is positive. | `leading_pos`, `singles_nonneg`, `excess_nonneg`, `variance_nonneg` and `correction_nonneg` |
| An outneighborhood has nonconstant internal outdegree. | `spread_pos`, `nonuniform` and `nonuniform_internal` |
| For constant outdegree $d$, the coefficient of $nd$ is $3d-n+1$, sharpened to $4d-n-3\lfloor(d-1)/3\rfloor$. | `regular_spread` and `regular_floor` retain $P$ and the full indegree variance. |
| If $3\mid d$, some internal degrees differ by at least two. | `regular_gap_two` uses `narrow_spread` and the floor estimate. |

The statements concern a hypothetical minimum-order counterexample. They neither solve the conjecture nor improve the unrestricted threshold. The PR also contains later research on tilted weights, three- and four-vertex separators and one-step capacity. Those separate graph reductions, certificates and relaxations are outside this headline verification. No unrestricted connectivity conclusion follows from this report.

## Independent finite checks

The [new control](preprints/caccetta-haggkvist-local/checks/small_graphs.py) assigns three states to every pair and filters cyclic triples. It counts $P,T$ by inspecting unordered sets, separately from common successors. Equations (2), (3) and (4) held in all 31,113 retained orientations, and the outregular floor estimate held in all 155 outregular cases. The local inequalities also held in all 780 cases with positive minimum outdegree. There were no counterexamples at these orders, so this enumeration cannot validate the minimum-order implication by itself.

| Order | Triangle-free | Outregular | Positive minimum outdegree | Counterexamples |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 1 | 0 | 0 |
| 2 | 3 | 1 | 0 | 0 |
| 3 | 25 | 1 | 0 | 0 |
| 4 | 549 | 7 | 6 | 0 |
| 5 | 30,535 | 145 | 774 | 0 |

The triangle-free and outregular columns match the [archived totals](research/caccetta-haggkvist-local/controls.log). To reproduce this check run `python3 -I -B preprints/caccetta-haggkvist-local/checks/small_graphs.py` from the repository root. No external result enters the Lean proof.

## Original verification on dominic

The checked sources are at `0ff4d342c71f4228ecf023dcab6cc331e32d58b5` with Lean subtree `2fe4ddd64e4ac3fee0843c8e989eda2163ff8c6f`. The toolchain was Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`). All nine dependency revisions matched the repository manifest, including Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

On 15 December 2026, from 12:33:08 to 12:33:32 UTC, I verified the family. I built the five modules in dependency order under the shared dominic build lock, with free-space checks before compilation and a fresh empty output directory. The search path contained the toolchain, the prebuilt pinned dependencies and the fresh outputs. Each compiler invocation passed with `-DwarningAsError=true`. I replayed all five modules with `leanchecker` pinned to CPU 12. SHA-256 checks confirmed all five sources were unchanged afterwards.

The five source files contain zero occurrences of `sorry`, `admit`, `native_decide` or custom axiom declarations. All 21 `#print axioms` queries returned exactly `propext`, `Classical.choice` and `Quot.sound`. A separate `Lean.collectAxioms` pass checked the transitive dependencies of all 151 declarations in the family, including private and generated ones. Its result was `modules=5 declarations=151 nonstandard=0`.

## Reproduction

Use the pinned toolchain and start in `lean/`. Point `DEPS` at a directory with the matching manifest and prebuilt dependency packages. Point `WORK` at a scratch directory and save the Lean audit below as `$WORK/Audit.lean`. The scope is the complete `CHLocal` family, excluding unrelated imports of the repository umbrella.

```bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=core.hooksPath GIT_CONFIG_VALUE_0=/dev/null
# Use the existing shared lock on nibbles. On dominic use /tmp/dominic-lean-build.lock.
exec 9</tmp/math-lean-build.lock
flock -x 9
guard() {
  df -h / "$WORK"
  for vol in / "$WORK"; do
    test "$(df -B1 --output=avail "$vol" | tail -1)" -gt 110000000000
  done
}
guard
lean --version
cmp lake-manifest.json "$DEPS/lake-manifest.json"
packages="$DEPS/.lake/packages"
test "$(git -C "$packages/mathlib" rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
out=$(mktemp -d "$WORK/chlocal.XXXXXXXX")
mkdir -p "$out/MathProofs/CHLocal"
export TMPDIR="$out" LEAN_PATH="$(lean --print-prefix)/lib/lean"
for p in mathlib batteries aesop Qq importGraph LeanSearchClient plausible proofwidgets; do
  LEAN_PATH="$LEAN_PATH:$packages/$p/.lake/build/lib/lean"
done
LEAN_PATH="$LEAN_PATH:$out"
if grep -Enw 'sorry|admit|native_decide|axiom|unsafe|implemented_by|extern' MathProofs/CHLocal/*.lean; then exit 1; fi
sha256sum MathProofs/CHLocal/*.lean > "$out/sources"
for m in Graph Triples Count Spread Main; do
  guard
  f="MathProofs/CHLocal/$m"
  lean -j2 -DwarningAsError=true -R . -o "$out/$f.olean" "$f.lean"
done
guard
lean -j2 -DwarningAsError=true "$WORK/Audit.lean"
for m in Graph Triples Count Spread Main; do
  guard
  LEAN_NUM_THREADS=1 taskset -c 12 leanchecker -v "MathProofs.CHLocal.$m"
done
sha256sum -c "$out/sources"
```

### Statements and transitive axiom audit

```lean
import MathProofs.CHLocal.Main
import Lean.Util.CollectAxioms

open CHLocal.Digraph

#print CHLocal.Digraph
#print TriangleFree
#print Counterexample
#print Smallest
#print common
#print singles
#print SingleTriple
#print localMin
#print spread
#print required
#print slack
#check CHLocal.Digraph.counterexample_iff
#check CHLocal.Digraph.induced_degree
#check CHLocal.Digraph.local_bound
#check CHLocal.Digraph.singles_eq_card
#check CHLocal.Digraph.goodman
#check CHLocal.Digraph.spread_eq
#check CHLocal.Digraph.spread_identity
#check CHLocal.Digraph.descent_test
#check CHLocal.Digraph.minimum_spread
#check CHLocal.Digraph.singles_nonneg
#check CHLocal.Digraph.excess_nonneg
#check CHLocal.Digraph.variance_nonneg
#check CHLocal.Digraph.correction_nonneg
#check CHLocal.Digraph.leading_pos
#check CHLocal.Digraph.spread_pos
#check CHLocal.Digraph.nonuniform
#check CHLocal.Digraph.nonuniform_internal
#check CHLocal.Digraph.regular_spread
#check CHLocal.Digraph.regular_floor
#check CHLocal.Digraph.narrow_spread
#check CHLocal.Digraph.regular_gap_two

#print axioms CHLocal.Digraph.counterexample_iff
#print axioms CHLocal.Digraph.induced_degree
#print axioms CHLocal.Digraph.local_bound
#print axioms CHLocal.Digraph.singles_eq_card
#print axioms CHLocal.Digraph.goodman
#print axioms CHLocal.Digraph.spread_eq
#print axioms CHLocal.Digraph.spread_identity
#print axioms CHLocal.Digraph.descent_test
#print axioms CHLocal.Digraph.minimum_spread
#print axioms CHLocal.Digraph.singles_nonneg
#print axioms CHLocal.Digraph.excess_nonneg
#print axioms CHLocal.Digraph.variance_nonneg
#print axioms CHLocal.Digraph.correction_nonneg
#print axioms CHLocal.Digraph.leading_pos
#print axioms CHLocal.Digraph.spread_pos
#print axioms CHLocal.Digraph.nonuniform
#print axioms CHLocal.Digraph.nonuniform_internal
#print axioms CHLocal.Digraph.regular_spread
#print axioms CHLocal.Digraph.regular_floor
#print axioms CHLocal.Digraph.narrow_spread
#print axioms CHLocal.Digraph.regular_gap_two

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  let mut modules := 0
  let mut bad := 0
  for mod in env.header.moduleNames, md in env.header.moduleData do
    if (`MathProofs.CHLocal).isPrefixOf mod then
      modules := modules + 1
      IO.println s!"{mod} {md.constNames.size}"
      for nm in md.constNames do
        count := count + 1
        let deps ← collectAxioms nm
        for a in deps do
          unless std.contains a do
            bad := bad + 1
            IO.println s!"NONSTANDARD {nm}: {a}"
  IO.println s!"modules={modules} declarations={count} nonstandard={bad}"
  unless modules == 5 && count == 151 && bad == 0 do
    throwError "unexpected audit result"
```

## Paper

Two clean directories received only the same `paper.tex` before running `SOURCE_DATE_EPOCH=1797292800 FORCE_SOURCE_DATE=1 pdftex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex` under the shared lock. The two outputs and the committed PDF are byte-identical. Both logs reported four A4 pages with no missing characters, box warnings or other warnings. I inspected all four rendered pages.

| File | SHA-256 |
| --- | --- |
| [paper.tex](preprints/caccetta-haggkvist-local/paper.tex) | `fabbbe829aa0e09b34f871ed5f11f9b1d13a78477d52362705a90a1e844f69c8` |
| [paper.pdf](preprints/caccetta-haggkvist-local/paper.pdf) | `be08931865c1b1170777c938f4e292aea72451fd5e6218009df19d3851ec8ccc` |
