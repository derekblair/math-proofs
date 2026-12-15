# Verification of PR #169 · Projective cubic maps

**PASS for the nine-unmarked theorem.** Under the hypotheses of the [original claim](research/erdos-gyarfas-projective-nine-unmarked-complete/README.md), the original graph has a simple cycle of length 4, 8 or 16. The proof applies to all finite orders. This verdict covers the headline. It leaves the wider dossier's separate claims and the general Erdős–Gyárfás conjecture outside its scope.

[PR #169](https://github.com/derekblair/math-proofs/pull/169) · [Paper](preprints/projective-nine/paper.pdf) · [TeX](preprints/projective-nine/paper.tex) · [Lean](lean/MathProofs/ProjectiveNine/Main.lean) · [Proof map](lean/docs/projective-nine.md)

## Statement check

I compared the claim and [contraction argument](research/erdos-gyarfas-projective-facial-triangle-probe/PROBE.md) with the actual hypotheses and conclusion of `ProjectiveNine.projective_nine`.

* `G` is a finite Mathlib simple graph, regular of degree three. `Facial G F` supplies the original closed facial walks, each satisfying `IsCycle`. Every edge is on at least two different faces. Pairwise support intersections contain at most two vertices. A polyhedral cellular map gives these properties because its boundaries are simple, every edge has two sides and the faces meet properly.
* The surface input is the usual finite map data and `|V| + |F| = |E| + 1` for the projective plane. Lean derives all local incidence properties and the reduced Euler equation. No orientability, global connectivity or extra connectivity assumption on the quotient is needed. There is no formalization here of continuous embeddings or surface classification.
* `Facial.outside` counts vertices of the original graph lying on no facial walk of length three. The bound is inclusive. Nonfacial triangles cannot help satisfy it. The output is a Mathlib `G.Walk x x` with `IsCycle` and the exact length disjunction.
* The proof constructs the quotient, verifies its adjacency and Euler count, and proves that a simple quotient cycle with `d` vertices and `u` unmarked ones lifts to every length in `[2d − u, 3d − 2u]`. No interval test, contraction lemma, certificate validity, bound on total order or result for smaller unmarked counts is an input.

## Independent checks

I replaced the dossier's split by the number of quotient triangles with a single integer refutation. I used newly written scratch code to find combinations of the incidence inequalities, converted the multipliers to integers and checked the resulting Lean data independently. The search used linear programming for discovery. The proof depends only on the validated integers. Fetched dossier programs were treated as text only. None was executed, compiled or imported.

For the second check I enumerated the sorted triples with repetitions from the 18 face types, both center bits and all eight neighbor colorings. For short faces and their unions I explicitly intersected the integer interval of lengths with `{4,8,16}`. The resulting records agree with the serialized cache, including multiplicities. Of 394 records, 151 are marked and 243 unmarked. Reading the tree and leaf literals back from [Certificates.lean](lean/MathProofs/ProjectiveNine/Certificates.lean), I checked signs, paths and the combined linear form on the constant and every unit column.

| Quantity | Result |
| --- | ---: |
| Forks / leaves | 32 / 33 |
| Maximum number of tests on a path | 13 |
| Nonzero integer multipliers | 1,253 |
| Nonnegative face and vertex coefficients | 13,596 of 13,596 |
| Minimum / maximum constant | 12 / 5,242,860 |

The Lean proof derives each inequality independently from the actual map. `Corner.exact_cache` verifies the enumeration and `Tree.refute` proves coverage and contradiction. In particular, allowing long faces of arbitrary size does not limit the search to small graphs.

I also checked the example in the last section of the paper. Starting with the ten listed triangles, I subdivided each nonempty subset of them, built the dual by joining triangles sharing a side, and checked the face intersections, degree, connectivity, Euler count, rim cycles and number of unmarked vertices. A direct simple-path search closed cycles at the three target lengths, in order. These are labelled choices, with no quotient by isomorphism.

| Unmarked vertices | Choices | First target length |
| --- | ---: | ---: |
| 0 | 1 | 16 |
| 1 | 10 | 16 |
| 2 | 45 | 8 |
| 3 | 120 | 8 |
| 4 | 210 | 8 |
| 5 | 252 | 8 |
| 6 | 210 | 8 |
| 7 | 120 | 8 |
| 8 | 45 | 8 |
| 9 | 10 | 8 |

This exercise gives 1,023 independent examples, including the boundary case. The examples and their census are supplementary to the universal Lean result.

## Provenance

The draft began at `f453b4c16a165b11315dac8cda86b4c8ce25bb0c`. The first pushed revision `13a088493c067c5506e9114d359f24b9ab9a0bc1` incorporated master `17fa64c155a015b3d83be2738fa33bdbc5b71d82`. The branch also incorporated master `da5b02b57332d8bb6ef0ba17f49e68acb5c378a1` in `a0c6ce88e729969aa10adde0d0b028d595688a56`. The original 1,277 research additions are preserved. Hooks were disabled. The initial clean proof build used `52b882903479d195c9e7bfec40c600b794811761`. Subsequent manuscript and receipt updates preserve the scoped Lean sources. After all 28 compiler invocations succeeded, the first audit process was interrupted by SIGTERM. I verified the source digests against the clean build and resumed the audit and replay using its isolated outputs.

The union with master `379cd50b7e949009bb884ae26d104fb4b3dbe52b` in `5079b64f740fde8f567ac3255e5b5eb262d4f3ec` adds the material from #168 and #170. Both parents' imports and contents entries are preserved in order. The post-merge verification uses a new archive and empty build directory. The ProjectiveNine sources and the paper are unchanged.

```bash
src=52b882903479d195c9e7bfec40c600b794811761
git -c core.hooksPath=/dev/null diff --exit-code f453b4c16 HEAD -- research/erdos-gyarfas-projective-nine-unmarked-complete
git -c core.hooksPath=/dev/null diff --exit-code a0c6ce88e 5a7a1ac52 -- research
git -c core.hooksPath=/dev/null diff --exit-code 5079b64f7 HEAD -- research lean/Mathproofs.lean CONTENTS.md
git -c core.hooksPath=/dev/null diff --exit-code "$src" HEAD -- lean/MathProofs/ProjectiveNine{,.lean}
git -c core.hooksPath=/dev/null diff --exit-code 5a7a1ac52 HEAD -- preprints/projective-nine
git -c core.hooksPath=/dev/null diff --exit-code 17fa64c15 HEAD -- lean/lean-toolchain lean/lakefile.lean lean/lake-manifest.json
```

## Clean build

The build used an archive of the checked commit and an empty output directory. The only warm inputs were the installed toolchain and pinned external dependencies. The existing project outputs were absent from `LEAN_PATH`. The shared lock serialized builds, with free space on the root filesystem checked after acquiring it.

```text
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679
plausible dfa4f38190d07c37e315953e08b90fe2d95b3c24
LeanSearchClient d6b4c7be5be75ec4917c873ac50c756dc1436372
importGraph a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93
proofwidgets df72b022e558978a1c50264cfc4d7fec86fa8e04
aesop 4a174c490d8707121c4a9290800489f105d85e07
Qq dce0ad79c486cb1fb504af04f953c3466b0c6db8
batteries 66e469188fe07963e5cf666c7d4433f45b8131c5
Cli c24fe6078c630e89b489bffe59b3e20ac30d12c8
```

Run in Bash from the repository root with `TC` pointing to the pinned toolchain, `PKGS` to the materialized dependencies and `WORK` to a scratch directory on the project volume. The commands below include the machine's disk guard. Across 28 files (3269 lines), the scan found no uses of `sorry`, `admit`, `native_decide` or the other constructs listed below. All 28 compiler invocations exited 0 with warnings treated as errors.

```bash
set -euo pipefail
export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=core.hooksPath GIT_CONFIG_VALUE_0=/dev/null
src=$(git rev-parse HEAD)
export PATH="$TC/bin:$PATH" LEAN_SYSROOT="$TC"
exec 9>/tmp/dominic-lean-build.lock
flock 9
ulimit -s 65536
df -h / .
test "$(df -k / | awk 'NR==2{print $4}')" -ge 104857600
cert=$(mktemp -d "$WORK/fresh.XXXXXX")
mkdir "$cert/src" "$cert/out"
git archive "$src" lean/MathProofs/ProjectiveNine{,.lean} lean/Mathproofs.lean \
  lean/lean-toolchain lean/lake-manifest.json lean/lakefile.lean | tar -xf - -C "$cert/src"
export LEAN_PATH="$cert/out:$TC/lib/lean"
for pkg in mathlib batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible Cli; do
  LEAN_PATH="$LEAN_PATH:$PKGS/$pkg/.lake/build/lib/lean"
done
cd "$cert/src/lean"
lean --version
export PKGS
python3 - <<'PY'
import json,os,subprocess
from pathlib import Path
for p in json.load(open('lake-manifest.json'))['packages']:
    pkg=Path(os.environ['PKGS'])/p['name']
    rev=subprocess.check_output(['git','-C',pkg,'rev-parse','HEAD'],text=True).strip()
    assert rev==p['rev']
    print(p['name'],rev)
PY
scope=(MathProofs/ProjectiveNine.lean MathProofs/ProjectiveNine/*.lean)
if grep -nE 'sorry|admit|native_decide|^axiom|^opaque|implemented_by|@\[extern|^unsafe' "${scope[@]}"; then
  exit 3
else
  test "$?" = 1
fi
cat >"$cert/modules" <<'MODULES'
MathProofs.ProjectiveNine.Palette
MathProofs.ProjectiveNine.Charge
MathProofs.ProjectiveNine.Frame
MathProofs.ProjectiveNine.Routes
MathProofs.ProjectiveNine.Transport
MathProofs.ProjectiveNine.Detour
MathProofs.ProjectiveNine.Polygon
MathProofs.ProjectiveNine.Regions
MathProofs.ProjectiveNine.Counting
MathProofs.ProjectiveNine.Accounts
MathProofs.ProjectiveNine.Pentagons
MathProofs.ProjectiveNine.Patches
MathProofs.ProjectiveNine.Ears
MathProofs.ProjectiveNine.Interval
MathProofs.ProjectiveNine.Pieces
MathProofs.ProjectiveNine.External
MathProofs.ProjectiveNine.Shrink
MathProofs.ProjectiveNine.Valence
MathProofs.ProjectiveNine.Euler
MathProofs.ProjectiveNine.Graph
MathProofs.ProjectiveNine.Facial
MathProofs.ProjectiveNine.Sectors
MathProofs.ProjectiveNine.Incidence
MathProofs.ProjectiveNine.Checker
MathProofs.ProjectiveNine.Cache
MathProofs.ProjectiveNine.Certificates
MathProofs.ProjectiveNine.Main
MathProofs.ProjectiveNine
MODULES
while read -r m; do
  f=${m//.//}
  mkdir -p "$cert/out/$(dirname "$f")"
  df -h / | tail -1
  test "$(df -k / | awk 'NR==2{print $4}')" -ge 104857600
  nice -n 10 lean -s 65536 -j1 -DwarningAsError=true -R . -o "$cert/out/$f.olean" \
    -i "$cert/out/$f.ilean" "$f.lean"
done <"$cert/modules"
cd "$cert"
```

The only local Lean options set in the family govern recursion depth and heartbeat limits. All decision certificates reduce in the kernel.

## Kernel replay and axiom audit

Two type checks instantiate the graph and incidence formulations. The audit prints named dependencies, then runs `Lean.collectAxioms` over every declaration originating in the scoped modules, including private and generated declarations. An empty result or any other axiom would fail the audit.

<details>
<summary>Audit.lean</summary>

```lean
import MathProofs.ProjectiveNine
import Lean

open ProjectiveNine

example {F V : Type} [DecidableEq F] [DecidableEq V] [Fintype F] [Fintype V]
    (G : SimpleGraph V) (M : Frame F V) (h : Projective M)
    (edges : ∀ x y, M.Adj x y ↔ G.Adj x y) (few : M.unmarked.card ≤ 9) :
    ∃ x, ∃ w : G.Walk x x, w.IsCycle ∧ (w.length = 4 ∨ w.length = 8 ∨ w.length = 16) :=
  incidence_cycle G M h edges few

example {F V : Type} [DecidableEq F] [DecidableEq V] [Fintype F] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Facial G F) (cubic : G.IsRegularOfDegree 3)
    (euler : Fintype.card V + Fintype.card F = G.edgeFinset.card + 1)
    (few : C.outside.card ≤ 9) :
    ∃ x, ∃ w : G.Walk x x, w.IsCycle ∧ (w.length = 4 ∨ w.length = 8 ∨ w.length = 16) :=
  projective_nine G C cubic euler few

#print axioms Facial.sectors
#print axioms Facial.edges
#print axioms Facial.projective
#print axioms Facial.marks
#print axioms incidence_cycle
#print axioms projective_nine
#print axioms map_cycle
#print axioms toGraph
#print axioms Obstruction.reduce
#print axioms Obstruction.euler
#print axioms Collapse.interval
#print axioms Frame.cornerCycle
#print axioms Frame.earsCycle
#print axioms Patches.accounts
#print axioms Labelled.ledger
#print axioms Labelled.other
#print axioms Corner.exact_cache
#print axioms Tree.refute
#print axioms impossible

open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let root := `MathProofs.ProjectiveNine
  let mut names : Array String := #[]
  let mut used : Array Name := #[]
  let mut unexpected := 0
  for (n, _) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx]!
    unless root.isPrefixOf mod do continue
    names := names.push n.toString
    for ax in (← Lean.collectAxioms n) do
      unless used.contains ax do used := used.push ax
      unless allowed.contains ax do
        unexpected := unexpected + 1
        IO.println s!"Unexpected dependency {mod} {n} {ax}"
  IO.FS.writeFile "constants.txt" (String.intercalate "\n" (names.qsort (· < ·)).toList ++ "\n")
  IO.println s!"COLLECT_AXIOMS_SUMMARY checked={names.size} non_standard={unexpected} distinct_axioms={used.toList}"
  if names.isEmpty || unexpected != 0 then throwError "Axiom check failed"
```

</details>

Save the block as `$cert/Audit.lean`. Both checker runs were pinned to CPU 0 with `LEAN_NUM_THREADS=1`. The deliberately missing module failed with exit code 1. Replay of the umbrella succeeded with exit code 0, and its verbose log names all 28 family modules.

```bash
nice -n 10 lean -s 65536 -j1 -DwarningAsError=true Audit.lean > axioms.txt
if LEAN_NUM_THREADS=1 taskset -c 0 nice -n 10 leanchecker \
    MathProofs.ProjectiveNine.NoSuchModule169 >negative.txt 2>&1; then
  exit 5
else
  test "$?" = 1
fi
LEAN_NUM_THREADS=1 taskset -c 0 nice -n 10 leanchecker --verbose \
  MathProofs.ProjectiveNine 2>&1 | tee replay.txt
test "$(grep -c '^replaying MathProofs.ProjectiveNine' replay.txt)" = 28
flock -u 9
```

```text
replaying MathProofs.ProjectiveNine
replaying MathProofs.ProjectiveNine.Certificates
replaying MathProofs.ProjectiveNine.Sectors
replaying MathProofs.ProjectiveNine.Patches
replaying MathProofs.ProjectiveNine.Counting
replaying MathProofs.ProjectiveNine.Routes
replaying MathProofs.ProjectiveNine.Euler
replaying MathProofs.ProjectiveNine.Valence
replaying MathProofs.ProjectiveNine.Graph
replaying MathProofs.ProjectiveNine.Interval
replaying MathProofs.ProjectiveNine.Transport
replaying MathProofs.ProjectiveNine.Pentagons
replaying MathProofs.ProjectiveNine.Frame
replaying MathProofs.ProjectiveNine.Regions
replaying MathProofs.ProjectiveNine.Charge
replaying MathProofs.ProjectiveNine.Accounts
replaying MathProofs.ProjectiveNine.Palette
replaying MathProofs.ProjectiveNine.Shrink
replaying MathProofs.ProjectiveNine.Pieces
replaying MathProofs.ProjectiveNine.Cache
replaying MathProofs.ProjectiveNine.Detour
replaying MathProofs.ProjectiveNine.Main
replaying MathProofs.ProjectiveNine.Facial
replaying MathProofs.ProjectiveNine.Incidence
replaying MathProofs.ProjectiveNine.Ears
replaying MathProofs.ProjectiveNine.External
replaying MathProofs.ProjectiveNine.Checker
replaying MathProofs.ProjectiveNine.Polygon
COLLECT_AXIOMS_SUMMARY checked=940 non_standard=0 distinct_axioms=[propext, Classical.choice, Quot.sound]
```

The audit examined 940 declarations by origin module. The only axioms found were `propext`, `Classical.choice` and `Quot.sound`.

<details>
<summary>Named declarations and axiom output</summary>

```text
'ProjectiveNine.Facial.sectors' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProjectiveNine.Facial.edges' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProjectiveNine.Facial.projective' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProjectiveNine.Facial.marks' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProjectiveNine.incidence_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProjectiveNine.projective_nine' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProjectiveNine.map_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProjectiveNine.toGraph' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProjectiveNine.Obstruction.reduce' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProjectiveNine.Obstruction.euler' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProjectiveNine.Collapse.interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProjectiveNine.Frame.cornerCycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProjectiveNine.Frame.earsCycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProjectiveNine.Patches.accounts' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProjectiveNine.Labelled.ledger' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProjectiveNine.Labelled.other' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProjectiveNine.Corner.exact_cache' does not depend on any axioms
'ProjectiveNine.Tree.refute' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProjectiveNine.impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>

## Manuscript

The [reproduction instructions](preprints/projective-nine/README.md) specify the environment and flags. Two isolated directories containing only the same TeX source, each typeset twice, produced byte-identical 6-page PDFs. The final logs have no warnings or box diagnostics. The committed PDF matches both builds.

| File | SHA-256 |
| --- | --- |
| [paper.tex](preprints/projective-nine/paper.tex) | `6f11a65fa77fade33b482354b2bc688d8bcf923016009b5615b446cdcb4a14c2` |
| [paper.pdf](preprints/projective-nine/paper.pdf) | `670fc7cd7069c828d398b272975720e9ead468f4361ed5cf779b43dc565de26f` |

## Checking the delivered revision

The build, replay and audit above apply to the scoped Lean family. The repository-wide [Lean Action CI](.github/workflows/lean_action_ci.yml) runs separately on push and pull request. From the repository root, compare both runs with the delivered head. Their statuses can change after the push.

```bash
sha=$(git -c core.hooksPath=/dev/null rev-parse HEAD)
gh run list --repo derekblair/math-proofs --commit "$sha" \
  --json databaseId,headSha,event,status,conclusion,url
```
