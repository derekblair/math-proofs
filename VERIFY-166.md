# Verification of PR #166 · Orthogonal lines at order 27

**PASS for both symmetry hypotheses.** The Lean proof starts with the link of an arbitrary cyclic triple system or with the pair colouring of a resolved design and its order-13 symmetry. It checks the exhaustive reductions, the obstruction for all negative cases and the positive classification. The numerical census below provides independent cross-checks.

[PR #166](https://github.com/derekblair/math-proofs/pull/166) · [Paper](preprints/kirkman-27/paper.pdf) · [TeX](preprints/kirkman-27/paper.tex) · [Lean](lean/MathProofs/Kirkman27.lean) · [Proof map](lean/docs/kirkman-27.md)

## What was checked

I compared the [cyclic](research/tomar-cyclic-sts27-orthogonal-line/README-CYCLIC.md), [rotational](research/tomar-cyclic-sts27-orthogonal-line/rotational-extensions/rotational-order13/README-ROTATIONAL.md) and [doubled](research/tomar-cyclic-sts27-orthogonal-line/rotational-extensions/doubled-order13/README-DOUBLED.md) claims with [Tomar, Definition 3.3 and Proposition 6.4](https://hexagonmath.org/pdf/2611.00389v1). A transversal covers the 27 points and takes one block from each of nine retained roles. A resolution must partition all 81 retained blocks. The test permits every omitted four-set, including labellings on which the symmetry need not act by a collineation. No conclusion about unrestricted projective planes of order 12 follows.

* `Kirkman27.Cyclic.regular` recovers the full matching at zero in the original point coordinates, gives a block numbering and excludes every base resolution and second family satisfying even necessary incidence conditions. No invariance of the chosen resolution is assumed. `Cyclic.cyclic` also starts from the difference-family encoding.
* `Kirkman27.order13` derives the role cycle and both point layers from an arbitrary resolved system. The first-class encoding and normalization are part of the proof. All masks are quantified after the coordinate choice. `Kirkman27.Rotational.doubled` excludes the closed-layer case.
* `Kirkman27.positive` certifies an actual starter, all thirteen distinct partitions by mask, the direction classes, projective normals and the three-clique graphs. `Kirkman27.numberOfTransversals` proves an exact bijection with 648 indices for each positive mask.

The [formal proof map](lean/docs/kirkman-27.md) explains the models, bit conventions and trust boundary. The checker authenticates the coverage of each search branch. A search hint cannot hide a permitted option. The normalizer reduction does not require uniqueness of representatives. In particular, the formal search retains 821 presentations for the order-13 case.

A second decoder read back the committed certificate data. Its recursive visits included 263,509 parallel-class nodes, 83,485 resolution nodes, 404,252 starter nodes after the first two choices, 269,907 transversal nodes, and 3,077 nodes in the positive count check. These figures describe the serialization check. The kernel checks the proof separately.

## Independent reconstruction

I used newly written enumerators on the project scratch volume. No fetched dossier program was executed, compiled or imported. I regenerated the classes and candidate masks independently of the supplied local blockers. The Lean data are packed numerical witnesses obtained from that reconstruction.

**Cyclic.** Canonicalize a translated triangle by putting one point at zero and minimizing the other two over the three origins. Reject repeated unsigned differences and difference 9. Cover the remaining twelve differences using four of the 72 candidates. The 144 labelled solutions give eight representatives under units modulo 27. For each development, exact cover on points lists parallel classes and exact cover on blocks lists arbitrary resolutions. In both searches, branching at a column with the fewest remaining options only chooses the order. The independent enumeration checked invariance under translation by nine after solving. It grouped the resolutions under translation, then sorted parallel classes meeting every role at most once by the set of nine roles they touch.

| Development | Parallel classes | Labelled resolutions | Translation orbits | Masks with a transversal | Masks with at least nine |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 | 769 | 0 | 0 | 0 | 0 |
| 1 | 814 | 0 | 0 | 0 | 0 |
| 2 | 625 | 6 | 2 | 17 | 0 |
| 3 | 751 | 77,360 | 8,604 | 64,616 | 12 |
| 4 | 589 | 96,440 | 10,724 | 13,270 | 2 |
| 5 | 679 | 0 | 0 | 0 | 0 |
| 6 | 526 | 0 | 0 | 0 | 0 |
| 7 | 652 | 54 | 6 | 15 | 2 |
| Total | 5,405 | 173,860 | 19,336 | 77,918 | 16 |

The count of 19,336 translation orbits agrees numerically with [Topalova, §3.4 and Table 3](https://dergipark.org.tr/en/download/article-file/226206). For each group take the bitwise union of the transversals' block masks. In all 13,825,240 tests this has size below 81. The formal proof checks common-support deletions instead of relying on these counts.

**Order thirteen.** Remove the fixed-point block. The exact-cover columns consist of 24 points, 12 within-layer offsets and 12 cross offsets. I enumerated the 1,640 legal triangles, reduced the choices for a single-layer triangle under simultaneous dilation and layer exchange, and independently expanded the resulting orbits back to 14,520 distinct labelled starters. The 657 representatives agree with [Tomar, Remark 6.3](https://hexagonmath.org/pdf/2611.00389v1). Every developed representative covered all 351 unordered pairs exactly once. Anchoring the infinity block at role zero gives every transversal up to simultaneous rotation. Sorting by role support up to rotation gives 55 masks per representative.

| Number of transversals | 0 | 1 | 2 | 12 | 24 | 648 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| All 36,135 tests | 35,790 | 323 | 17 | 1 | 3 | 1 |
| Closed-layer subset of 1,540 tests | 1,512 | 27 | 0 | 1 | 0 | 0 |

Of the five cases with at least nine candidates, the unions have sizes 45, 66, 68, 78 and 81. The 45-block union even contains all nine eligible infinity blocks. Full coverage occurs only in the affine example. For the closed-layer subfamily the enumeration found 176 labelled starters with the first layer interior, giving 28 representatives. Restoring rotations gives 20,020 masks, 364 nonempty and 13 with at least nine, all deficient.

**Positive witness.** For the survivor I used the fixed point as zero. For each nonzero vector, its negative is the third point on its line to zero. Adding two different vectors is negation of the third point on their line, and doubling is negation. Choosing the first three S points as basis gives the coordinate table in the paper. The checks use the actual triples and the displayed partition. Directions are represented by the smaller ternary code of a vector and its negative.

## Provenance and isolation

The draft started at `47b3f8c6b3b509b9f355f40e07d56300a714df36`. The first pushed commit `895a227e333b801188a91bb2048423a156cad99a` incorporated master `1b5b27b92b65a74729239bc75202a4b1fa0a23c7`. Git hooks were disabled. The original research tree is unchanged. The proof build used `46a5f00c456cce4d29ce09e99e507951245ba68b`. Subsequent documentation and PDF commits preserve the checked sources. All nine external revisions matched the repository manifest.

```bash
src=46a5f00c456cce4d29ce09e99e507951245ba68b
git -c core.hooksPath=/dev/null diff --exit-code 47b3f8c6b "$src" -- research/tomar-cyclic-sts27-orthogonal-line
git -c core.hooksPath=/dev/null diff --exit-code "$src" HEAD -- lean/MathProofs/Kirkman27{,.lean}
git -c core.hooksPath=/dev/null diff --exit-code 1b5b27b92 HEAD -- lean/lean-toolchain lean/lakefile.lean lean/lake-manifest.json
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

Run in Bash from the repository root with `TC` pointing to the pinned toolchain, `PKGS` to the materialized dependencies and `WORK` to a scratch directory on the project volume. The commands below include the machine's disk guard. Across 68 files (5903 lines), the scan found no uses of `sorry`, `admit`, `native_decide` or the other constructs listed below. All 68 compiler invocations exited 0 with warnings treated as errors.

```bash
set -euo pipefail
export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=core.hooksPath GIT_CONFIG_VALUE_0=/dev/null
src=46a5f00c456cce4d29ce09e99e507951245ba68b
export PATH="$TC/bin:$PATH" LEAN_SYSROOT="$TC"
exec 9>/tmp/dominic-lean-build.lock
flock 9
ulimit -s 65536
df -h / .
test "$(df -k / | awk 'NR==2{print $4}')" -ge 104857600
cert=$(mktemp -d "$WORK/fresh.XXXXXX")
mkdir "$cert/src" "$cert/out"
git archive "$src" lean/MathProofs/Kirkman27{,.lean} lean/Mathproofs.lean \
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
scope=(MathProofs/Kirkman27.lean MathProofs/Kirkman27/*.lean)
if grep -nE 'sorry|admit|native_decide|^axiom|^opaque|implemented_by|@\[extern|^unsafe' "${scope[@]}"; then
  exit 3
else
  test "$?" = 1
fi
cat >"$cert/modules" <<'MODULES'
MathProofs.Kirkman27.Trace
MathProofs.Kirkman27.Cover
MathProofs.Kirkman27.Incidence
MathProofs.Kirkman27.Layout
MathProofs.Kirkman27.Grid
MathProofs.Kirkman27.Translate
MathProofs.Kirkman27.Resolve
MathProofs.Kirkman27.Unindexed
MathProofs.Kirkman27.Starter
MathProofs.Kirkman27.Transversal
MathProofs.Kirkman27.Example
MathProofs.Kirkman27.Partition
MathProofs.Kirkman27.Affine
MathProofs.Kirkman27.Count
MathProofs.Kirkman27.Differences
MathProofs.Kirkman27.Cyclic0
MathProofs.Kirkman27.Cyclic1
MathProofs.Kirkman27.Cyclic2
MathProofs.Kirkman27.Cyclic3
MathProofs.Kirkman27.Cyclic4
MathProofs.Kirkman27.Cyclic5
MathProofs.Kirkman27.Cyclic6
MathProofs.Kirkman27.Cyclic7
MathProofs.Kirkman27.Cyclic
MathProofs.Kirkman27.Origin
MathProofs.Kirkman27.Regular
MathProofs.Kirkman27.Change
MathProofs.Kirkman27.Doubled
MathProofs.Kirkman27.Orbits
MathProofs.Kirkman27.Encode
MathProofs.Kirkman27.First
MathProofs.Kirkman27.Pure
MathProofs.Kirkman27.Slices
MathProofs.Kirkman27.Start0
MathProofs.Kirkman27.Start24
MathProofs.Kirkman27.Start48
MathProofs.Kirkman27.Start72
MathProofs.Kirkman27.Start96
MathProofs.Kirkman27.Start120
MathProofs.Kirkman27.Start144
MathProofs.Kirkman27.Start168
MathProofs.Kirkman27.Start192
MathProofs.Kirkman27.Start200
MathProofs.Kirkman27.Start224
MathProofs.Kirkman27.Start248
MathProofs.Kirkman27.Start272
MathProofs.Kirkman27.Start296
MathProofs.Kirkman27.Normalize
MathProofs.Kirkman27.Scan0
MathProofs.Kirkman27.Scan80
MathProofs.Kirkman27.Scan160
MathProofs.Kirkman27.Scan240
MathProofs.Kirkman27.Scan320
MathProofs.Kirkman27.Scan400
MathProofs.Kirkman27.Scan480
MathProofs.Kirkman27.Scan560
MathProofs.Kirkman27.Scan640
MathProofs.Kirkman27.Scan720
MathProofs.Kirkman27.Scan800
MathProofs.Kirkman27.Scans
MathProofs.Kirkman27.Rotational
MathProofs.Kirkman27.Triples
MathProofs.Kirkman27.Design
MathProofs.Kirkman27.Colour
MathProofs.Kirkman27.Chart
MathProofs.Kirkman27.Action
MathProofs.Kirkman27.Main
MathProofs.Kirkman27
MODULES
while read -r m; do
  f=${m//.//}
  mkdir -p "$cert/out/$(dirname "$f")"
  df -h / | tail -1
  test "$(df -k / | awk 'NR==2{print $4}')" -ge 104857600
  nice -n 10 lean -s 65536 -j2 -DwarningAsError=true -R . -o "$cert/out/$f.olean" \
    -i "$cert/out/$f.ilean" "$f.lean"
done <"$cert/modules"
cd "$cert"
```

The only local Lean options set in the family govern recursion depth and heartbeat limits. All decision certificates reduce in the kernel.

## Kernel replay and axiom audit

Four type checks instantiate the link, difference-family, resolved-action and starter theorems. The audit prints named dependencies, then runs `Lean.collectAxioms` over every declaration originating in the scoped modules, including private and generated declarations. An empty result or any other axiom would fail the audit.

<details>
<summary>Audit.lean</summary>

```lean
import MathProofs.Kirkman27
import Lean

open Kirkman27

example (s : Nat) (hs : Cover Cyclic.families s) :
    ∃ j u v order, Cyclic.Presents s (Cyclic.seeds j) u v order = true ∧
      ∀ R T, ¬ Cyclic.Orthogonal (Cyclic.develop (Cyclic.seeds j) v) R T :=
  Cyclic.cyclic s hs

open Rotational in
example (s : Nat) (hs : Cover starters s) :
    ∃ t, Coordinates s (selected t) ∧ Cover starters (selected t) ∧
      ∀ r, (Feasible t r ↔ Line t r) ∧
        (Line t r ↔ t = code winner ∧ Intrinsic r) ∧
        (Line t r → Affine t ∧ ThreeCliques t r) :=
  rotational s hs

example (B : Nat → Prop) (h : Cyclic.Link B) :
    ∃ j u v, Cyclic.Units u v = true ∧ (∀ p, B p ↔ Hit (Cyclic.linkOf (Cyclic.seeds j) u) p) ∧
      ∀ R T, ¬ Cyclic.Orthogonal (Cyclic.develop (Cyclic.seeds j) v) R T :=
  Cyclic.regular B h

open Rotational in
example (D : Design) (A : Action D) :
    ∃ (Q : Chart D) (s t : Nat), Names Q.firstClass s ∧ Coordinates s (selected t) ∧
      Cover starters (selected t) ∧
      ∀ r, (Feasible t r ↔ Line t r) ∧
        (Line t r ↔ t = code winner ∧ Intrinsic r) ∧
        (Line t r → Affine t ∧ ThreeCliques t r) :=
  order13 D A

#print axioms Cyclic.regular
#print axioms order13
#print axioms positive
#print axioms numberOfTransversals
#print axioms Cyclic.cyclic
#print axioms Rotational.rotational
#print axioms Rotational.doubled
#print axioms Rotational.affine
#print axioms Rotational.witness
#print axioms Rotational.distinct
#print axioms Rotational.partition
#print axioms Rotational.split
#print axioms Rotational.intrinsic_iff

open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let root := `MathProofs.Kirkman27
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

Save the block as `$cert/Audit.lean`. Both checker runs were pinned to CPU 0 with `LEAN_NUM_THREADS=1`. The deliberately missing module failed with exit code 1. Replay of the umbrella succeeded with exit code 0, and its verbose log names all 68 family modules.

```bash
nice -n 10 lean -DwarningAsError=true Audit.lean > axioms.txt
if LEAN_NUM_THREADS=1 taskset -c 0 nice -n 10 leanchecker \
    MathProofs.Kirkman27.NoSuchModule166 >negative.txt 2>&1; then
  exit 5
else
  test "$?" = 1
fi
LEAN_NUM_THREADS=1 taskset -c 0 nice -n 10 leanchecker --verbose \
  MathProofs.Kirkman27 2>&1 | tee replay.txt
test "$(grep -c '^replaying MathProofs.Kirkman27' replay.txt)" = 68
flock -u 9
```

```text
replaying MathProofs.Kirkman27
replaying MathProofs.Kirkman27.Colour
replaying MathProofs.Kirkman27.Transversal
replaying MathProofs.Kirkman27.Doubled
replaying MathProofs.Kirkman27.Scan320
replaying MathProofs.Kirkman27.Chart
replaying MathProofs.Kirkman27.Scan720
replaying MathProofs.Kirkman27.Start120
replaying MathProofs.Kirkman27.Differences
replaying MathProofs.Kirkman27.Cyclic6
replaying MathProofs.Kirkman27.Unindexed
replaying MathProofs.Kirkman27.Encode
replaying MathProofs.Kirkman27.Scan560
replaying MathProofs.Kirkman27.Start248
replaying MathProofs.Kirkman27.Affine
replaying MathProofs.Kirkman27.Cyclic2
replaying MathProofs.Kirkman27.Start48
replaying MathProofs.Kirkman27.Scan800
replaying MathProofs.Kirkman27.Change
replaying MathProofs.Kirkman27.Start96
replaying MathProofs.Kirkman27.Count
replaying MathProofs.Kirkman27.Start296
replaying MathProofs.Kirkman27.Action
replaying MathProofs.Kirkman27.Layout
replaying MathProofs.Kirkman27.Cyclic3
replaying MathProofs.Kirkman27.Start200
replaying MathProofs.Kirkman27.Cyclic0
replaying MathProofs.Kirkman27.Cyclic4
replaying MathProofs.Kirkman27.Triples
replaying MathProofs.Kirkman27.Translate
replaying MathProofs.Kirkman27.Origin
replaying MathProofs.Kirkman27.Scan400
replaying MathProofs.Kirkman27.Scans
replaying MathProofs.Kirkman27.Scan240
replaying MathProofs.Kirkman27.First
replaying MathProofs.Kirkman27.Regular
replaying MathProofs.Kirkman27.Scan160
replaying MathProofs.Kirkman27.Cyclic1
replaying MathProofs.Kirkman27.Pure
replaying MathProofs.Kirkman27.Scan640
replaying MathProofs.Kirkman27.Main
replaying MathProofs.Kirkman27.Cover
replaying MathProofs.Kirkman27.Scan480
replaying MathProofs.Kirkman27.Start272
replaying MathProofs.Kirkman27.Start0
replaying MathProofs.Kirkman27.Start24
replaying MathProofs.Kirkman27.Incidence
replaying MathProofs.Kirkman27.Example
replaying MathProofs.Kirkman27.Scan0
replaying MathProofs.Kirkman27.Start224
replaying MathProofs.Kirkman27.Start168
replaying MathProofs.Kirkman27.Cyclic7
replaying MathProofs.Kirkman27.Start192
replaying MathProofs.Kirkman27.Partition
replaying MathProofs.Kirkman27.Start72
replaying MathProofs.Kirkman27.Cyclic5
replaying MathProofs.Kirkman27.Resolve
replaying MathProofs.Kirkman27.Scan80
replaying MathProofs.Kirkman27.Design
replaying MathProofs.Kirkman27.Start144
replaying MathProofs.Kirkman27.Cyclic
replaying MathProofs.Kirkman27.Normalize
replaying MathProofs.Kirkman27.Slices
replaying MathProofs.Kirkman27.Grid
replaying MathProofs.Kirkman27.Rotational
replaying MathProofs.Kirkman27.Starter
replaying MathProofs.Kirkman27.Trace
replaying MathProofs.Kirkman27.Orbits
COLLECT_AXIOMS_SUMMARY checked=1625 non_standard=0 distinct_axioms=[propext, Quot.sound, Classical.choice]
```

The audit examined 1625 declarations by origin module. The only axioms found were `propext`, `Classical.choice` and `Quot.sound`.

<details>
<summary>Named declarations and axiom output</summary>

```text
'Kirkman27.Cyclic.regular' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kirkman27.order13' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kirkman27.positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kirkman27.numberOfTransversals' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kirkman27.Cyclic.cyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kirkman27.Rotational.rotational' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kirkman27.Rotational.doubled' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kirkman27.Rotational.affine' depends on axioms: [propext]
'Kirkman27.Rotational.witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kirkman27.Rotational.distinct' depends on axioms: [propext, Quot.sound]
'Kirkman27.Rotational.partition' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kirkman27.Rotational.split' depends on axioms: [propext, Quot.sound]
'Kirkman27.Rotational.intrinsic_iff' depends on axioms: [propext, Quot.sound]
```

</details>

## Manuscript

The [reproduction instructions](preprints/kirkman-27/README.md) specify the environment and flags. Two isolated directories containing only the same TeX source, each typeset twice, produced byte-identical 6-page PDFs. The final logs have no warnings or box diagnostics. The committed PDF matches both builds.

| File | SHA-256 |
| --- | --- |
| [paper.tex](preprints/kirkman-27/paper.tex) | `9e94b8784e3377b4befff176c4fb8fc7fcdd81727e39d0785cda560a9509172c` |
| [paper.pdf](preprints/kirkman-27/paper.pdf) | `d329f12738e2bf01d3a68dbf69c4a91185e43b88cba425b345ce2d22b3dd3a6d` |
