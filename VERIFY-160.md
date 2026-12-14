# Verification of PR #160 · Adaptive and static bounds for ideal rotating shares

**PASS for the four-view headline, including independent repetitions.** The optimal whole-target probabilities are $5/8$ adaptively and $1/2$ with fixed tables. The ratio for $r$ independent copies is $(5/4)^r$ under the stated scope restriction. An unrelated small-field edge case in one companion note is recorded below.

[PR #160](https://github.com/derekblair/math-proofs/pull/160) · [Manuscript](preprints/ideal-refresh/paper.pdf) · [TeX](preprints/ideal-refresh/paper.tex) · [Lean](lean/MathProofs/IdealRefresh.lean) · [Proof map](lean/docs/ideal-refresh.md)

## Statement review

I compared the [original paper claim](research/reports/2026-11-29-ideal-adaptive-refresh/README.md) with [the new public statements](lean/MathProofs/IdealRefresh/Main.lean). The original [Lean companion](research/reports/2026-11-29-ideal-adaptive-refresh/refresh-row-optima.lean) treats the normalized truth tables. The new proof starts with the raw worlds and includes the full reduction, optimization over decisions, chronological witnesses and repeated-product law.

* **Sample space.** Seven independent fair bits are represented by `World`. `coordinates` is a two-sided equivalence with the four endpoint bits and three other bits. `card_world` and `score_eq` justify the denominator 128 and the split into sixteen eight-world problems. The decoder must get both target bits correct.
* **Local upper bound.** Fixing the endpoint values allows simulation of both outer queries. The remaining tree has only two middle queries, in either order. For the adaptive plan the maximum correct counts per branch with $k=0,1,2,3,4$ selected entries are bounded by $0,2,2,3,4$. The two caps sum to at most five. For static tables the upper bound is sixteen correct worlds **summed over the four row-flip pairs**. It would be false to assert four for each pair. `decode_le` permits any final decoder. `row_bounds` checks all 256 ordered pairs of tables by kernel reduction.
* **Strategies.** The inductive predicate `Play` allows early stopping, selecting the next site and copy from past replies, and an arbitrary final vector guess at a leaf. Every branch erases its one queried site. Fixed tables are quantified outside the entire strategy, with separate choices for each copy and site. The clock flag permits either a global chronological restriction or no ordering restriction. No query reads more than one view of one copy.
* **Exactness.** `adaptivePlan` and `staticPlan` achieve 80 and 64 correct raw worlds using four chronological queries. `repeat_schedule` executes all copies in global time order. `interleaved_le` bounds even interleavings chosen from the transcript, using products of optimal local weighted counts. `adaptive_count` and `static_count` give $80^r$ and $64^r$ correct tuples out of $128^r$. `headline` proves both greatest achievable probabilities over the rationals for every $r$ including zero. `mixture_le` covers finite independent mixtures with rational weights. The ordinary averaging argument for general independent coins is in the paper.
* **Comparison.** The first-coordinate pairs of times are 01 and 23. The only second-coordinate pair is 12, intersecting both. Hence coordinate routing obtains one bit. No single time or coordinate covers all three pairs, while both coordinates cover them. The resulting cover cost is two. These elementary comparisons are in the manuscript and are independent of the formal optimization.

## Independent raw-world enumeration

I wrote the following check using just the original seven-bit coordinates. For each of $16^4$ fixed table assignments it splits the 128 worlds by the four replies, then takes the largest target count in every resulting bin. The adaptive calculation instead memoizes the subset of remaining worlds and the unused views. Binary answers contribute the sum of the two continuation counts. The order-restricted version tries only the earliest unused view. Filling skipped sites with constants makes four queries sufficient to model stopping. This calculation and both explicit witness checks agree with the Lean results. None is used as a premise.

<details>
<summary>Standalone check in Python 3.10+ using the standard library</summary>

```python
from itertools import product
from functools import cache
from collections import Counter

worlds=list(product((0,1),repeat=7))
def views(s,t,u,v,a,b,c):
    return ((s^u,t^a),(u,b),(s^v,t^b),(v,c))
keys=[sum(1<<i for i,w in enumerate(worlds) if w[:2]==k)
      for k in product((0,1),repeat=2)]
def table(j,m):
    bits=0
    for i,w in enumerate(worlds):
        x,y=views(*w)[j]
        if m>>(2*x+y)&1: bits |= 1<<i
    return bits
masks=[[table(j,m) for m in range(16)] for j in range(4)]
all_worlds=(1<<128)-1
@cache
def leaf(w):
    return max((k&w).bit_count() for k in keys)
def fixed_tables(rect,j):
    if j==4:
        yield sum(map(leaf,rect))
        return
    for mask in masks[j]:
        children=tuple(z for w in rect for z in (w&mask,w&~mask) if z)
        yield from fixed_tables(children,j+1)
@cache
def optimum(w,available,chrono):
    if not available or not w: return leaf(w)
    sites=available[:1] if chrono else available
    return max(optimum(w&mask,tuple(k for k in available if k!=j),chrono)+
               optimum(w&~mask,tuple(k for k in available if k!=j),chrono)
               for j in sites for mask in masks[j])
hist=Counter(fixed_tables([all_worlds],0))
print('fixed',sorted(hist.items()))
assert sum(hist.values())==16**4 and max(hist)==64
for c in (True,False):
    optimum.cache_clear()
    result=optimum(all_worlds,(0,1,2,3),c)
    print('chronological' if c else 'any',result,optimum.cache_info())
    assert result==80
for small in (True,False):
    wins=0
    for w in worlds:
        ((r,_),(u,y),(h,z),(q,_))=views(*w)
        first=r
        second=(u==first and y==0) if small else u
        third=z if small and second else h
        fourth=q
        if small:
            guess=(0,third) if second else (third^fourth,0)
        else:
            guess=(first^second,0)
        wins+=guess==w[:2]
    print('witness',small,wins)
    assert wins==(80 if small else 64)
```

</details>

```text
fixed [(32, 14336), (40, 11264), (48, 19584), (49, 2048), (52, 2816), (54, 2048), (56, 6656), (60, 2048), (64, 4736)]
chronological 80 CacheInfo(hits=69892, misses=45821, maxsize=None, currsize=45821)
any 80 CacheInfo(hits=467162, misses=57127, maxsize=None, currsize=57127)
witness True 80
witness False 64
```

The fixed histogram lists pairs of correct-world counts and numbers of table tuples. The two adaptive runs visit 45,821 and 57,127 states, respectively, including empty and terminal subsets. Of the 65,536 fixed choices, 4,736 attain 64. The witness rows show the adaptive and static plans in that order.

## Other material on the branch

The title and the opening result in the [dossier](research/reports/2026-11-29-ideal-adaptive-refresh/) concern the four rotating views. The additional reports use different observation models. The verdict does not extend the Lean theorem to multipartite simulation, second moments, Shannon information, rank-constrained Fourier design, public labels, quantum states or the [quaternary pad optimum](research/reports/pq-quaternary-pad-optimum/QUATERNARY-PAD-OPTIMUM.md). In particular, none of the quantitative conclusions here concerns a deployed system.

**Boundary correction in the [guarded nonlinear note](research/reports/2026-11-29-ideal-adaptive-refresh/pq-guarded-nonlinear-refresh.md).** Its assertion that the projected law is never uniform on a proper affine coset needs $m>1$. The stated odd-$m$ range includes $m=1,d=2$. Over the two-element field $x^3=x$, so a fair input gives exactly $(0,0)$ and $(1,1)$ with equal probability. These form the diagonal subgroup, missing $(0,1)$. Their parity is always zero. The audit below checks injectivity, the exact range, the group identity, closure under XOR and the constant parity using `Boundary.diagonal`. Every element is its own inverse. For odd $m\ge 3$ the note's spectral value $2^{-(m-1)/2}$ is strictly below one, whereas a proper affine coset has a nonzero linear form constant on it. The exception leaves the displayed spectral formula at $m=1$ and the $m=281$ illustration unaffected.

## Provenance and isolation

The PR started at `b02b5a58f8a5122d34559c35a76fa3c12d5889a3`. Union commit `50fcddbaeafafe4e0b65879953246ca018cafb4c` brought in master `210af353f3d165c5b15d45dde1bf2db48818f9df`. The 28 original files remain in the two report trees `832ee91f8eda69c4bd7a02f5c7de120f110fe207` and `0ec289eac384c7b7d89f96bfc37765dbc66e2af5`. I treated the dossiers as data only and did not run or compile their programs. The new umbrella is imported by [Mathproofs.lean](lean/Mathproofs.lean).

The checked proof commit is `c299cd2a3a39b45f443ba355a28cdf901bba621d`. The manuscript, proof map, catalog and receipt follow it. While the builds waited, master advanced to `9a576cbcf7cecf471158dbcfb8d35a0f90969c01`. Union `d0ea08d854cec3f5806e519cb248337a04e8d644` retains both library imports. The checked family sources and toolchain files are byte-identical across that update. All nine dependency revisions matched the repository manifest.

```bash
export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=core.hooksPath GIT_CONFIG_VALUE_0=/dev/null
src=c299cd2a3a39b45f443ba355a28cdf901bba621d
git diff --exit-code "$src" HEAD -- lean/MathProofs/IdealRefresh{,.lean}
git diff --exit-code d0ea08d85 HEAD -- lean/Mathproofs.lean
git diff --exit-code b02b5a58f HEAD -- research/reports/{2026-11-29-ideal-adaptive-refresh,pq-quaternary-pad-optimum}
git diff --exit-code 210af353f HEAD -- lean/lean-toolchain lean/lakefile.lean lean/lake-manifest.json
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

Run in Bash from the repository root with `TC` pointing to the pinned toolchain, `PKGS` to the materialized dependencies and `WORK` to a scratch directory on the project volume. The commands below include the machine's disk guard. The family scan found no matches across eight Lean files and 790 lines. All eight compiler invocations exited 0 with warnings treated as errors.

```bash
set -euo pipefail
export PATH="$TC/bin:$PATH" LEAN_SYSROOT="$TC"
exec 9>/tmp/dominic-lean-build.lock
flock 9
df -h / .
test "$(df -k / | awk 'NR==2{print $4}')" -ge 104857600
cert=$(mktemp -d "$WORK/fresh.XXXXXX")
mkdir "$cert/src" "$cert/out"
git archive "$src" lean/MathProofs/IdealRefresh{,.lean} lean/Mathproofs.lean \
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
scope=(MathProofs/IdealRefresh.lean MathProofs/IdealRefresh/*.lean)
if grep -nE 'sorry|admit|native_decide|set_option|^axiom|^opaque|implemented_by|@\[extern|^unsafe' "${scope[@]}"; then
  exit 3
else
  test "$?" = 1
fi
cat >"$cert/modules" <<'MODULES'
MathProofs.IdealRefresh.Model
MathProofs.IdealRefresh.Cells
MathProofs.IdealRefresh.Upper
MathProofs.IdealRefresh.Product
MathProofs.IdealRefresh.Schedule
MathProofs.IdealRefresh.Attainment
MathProofs.IdealRefresh.Main
MathProofs.IdealRefresh
MODULES
while read -r m; do
  f=${m//.//}
  mkdir -p "$cert/out/$(dirname "$f")"
  nice -n 10 lean -DwarningAsError=true -R . -o "$cert/out/$f.olean" \
    -i "$cert/out/$f.ilean" "$f.lean"
done <"$cert/modules"
cd "$cert"
```

## Kernel replay and axiom audit

Four type checks instantiate the exact product probabilities, both count statements and the single-copy result. The audit prints the dependencies of 33 named family declarations and a separate small-field counterexample, then calls `Lean.collectAxioms` on every declaration from the family, including private names and generated declarations. It fails on an empty result or an unexpected axiom.

<details>
<summary>Audit.lean</summary>

```lean
import MathProofs.IdealRefresh
import Lean

open IdealRefresh

example (r : ℕ) (c : Bool) :
    IsGreatest (achievable (r := r) (Adaptive c)) ((5/8 : ℚ)^r) ∧
    IsGreatest (achievable (r := r) (Static c)) ((1/2 : ℚ)^r) :=
  headline r c

example (r : ℕ) (c : Bool) :
    IsGreatest {n | ∃ g : Decoder r, Adaptive c g ∧ wins g = n} (80^r) :=
  adaptive_count r c

example (r : ℕ) (c : Bool) :
    IsGreatest {n | ∃ g : Decoder r, Static c g ∧ wins g = n} (64^r) :=
  static_count r c

example (c : Bool) :
    IsGreatest (achievable (r := 1) (Adaptive c)) (5/8) ∧
    IsGreatest (achievable (r := 1) (Static c)) (1/2) :=
  one_copy c

#print axioms IdealRefresh.card_world
#print axioms IdealRefresh.score_eq
#print axioms IdealRefresh.first_view
#print axioms IdealRefresh.left_view
#print axioms IdealRefresh.right_view
#print axioms IdealRefresh.last_view
#print axioms IdealRefresh.decode_le
#print axioms IdealRefresh.row_bounds
#print axioms IdealRefresh.adaptive_core
#print axioms IdealRefresh.conditional_le
#print axioms IdealRefresh.adaptive_le
#print axioms IdealRefresh.fixed_le
#print axioms IdealRefresh.mem_counts
#print axioms IdealRefresh.mass_le
#print axioms IdealRefresh.optimizer
#print axioms IdealRefresh.value_step
#print axioms IdealRefresh.independent_mass
#print axioms IdealRefresh.interleaved_le
#print axioms IdealRefresh.wins_eq
#print axioms IdealRefresh.independent_wins
#print axioms IdealRefresh.wins_le
#print axioms IdealRefresh.batch
#print axioms IdealRefresh.repeat_schedule
#print axioms IdealRefresh.adaptive_legal
#print axioms IdealRefresh.static_legal
#print axioms IdealRefresh.adaptive_score
#print axioms IdealRefresh.static_score
#print axioms IdealRefresh.adaptive_count
#print axioms IdealRefresh.static_count
#print axioms IdealRefresh.headline
#print axioms IdealRefresh.one_copy
#print axioms IdealRefresh.gap
#print axioms IdealRefresh.mixture_le
namespace Boundary

-- Multiplication in the two-element field is Boolean conjunction.
def graph (x : Bool) : IdealRefresh.Key := (x, (x && x) && x)
def add (a b : IdealRefresh.Key) : IdealRefresh.Key := (xor a.1 b.1, xor a.2 b.2)

theorem diagonal :
    Function.Injective graph ∧
    Set.range graph = {p : IdealRefresh.Key | p.1 = p.2} ∧
    (false, true) ∉ Set.range graph ∧
    graph false = (false, false) ∧
    (∀ x y, add (graph x) (graph y) = graph (xor x y)) ∧
    (∀ x, xor (graph x).1 (graph x).2 = false) := by
  refine ⟨fun _ _ h => congrArg Prod.fst h, ?_, ?_, rfl, ?_, ?_⟩
  · ext p
    constructor
    · rintro ⟨x,rfl⟩
      cases x <;> rfl
    · rintro (h : p.1 = p.2)
      exact ⟨p.1, Prod.ext rfl (by simp [graph,h])⟩
  · rintro ⟨x,h⟩
    cases x <;> simp [graph] at h
  · intro x y
    cases x <;> cases y <;> rfl
  · intro x
    cases x <;> rfl

#print axioms Boundary.diagonal

end Boundary

open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let root := `MathProofs.IdealRefresh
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

Save the block as `$cert/Audit.lean`. The two checker runs used CPU 0 with one thread. The deliberately missing module failed with exit code 1. Replay of the umbrella succeeded with exit code 0, and its verbose log names all eight family modules.

```bash
nice -n 10 lean -DwarningAsError=true Audit.lean > axioms.txt
if LEAN_NUM_THREADS=1 taskset -c 0 nice -n 10 leanchecker \
    MathProofs.IdealRefresh.NoSuchModule160 >negative.txt 2>&1; then
  exit 5
else
  test "$?" = 1
fi
LEAN_NUM_THREADS=1 taskset -c 0 nice -n 10 leanchecker --verbose \
  MathProofs.IdealRefresh 2>&1 | tee replay.txt
test "$(grep -c '^replaying MathProofs.IdealRefresh' replay.txt)" = 8
flock -u 9
```

```text
replaying MathProofs.IdealRefresh
replaying MathProofs.IdealRefresh.Attainment
replaying MathProofs.IdealRefresh.Schedule
replaying MathProofs.IdealRefresh.Upper
replaying MathProofs.IdealRefresh.Model
replaying MathProofs.IdealRefresh.Cells
replaying MathProofs.IdealRefresh.Main
replaying MathProofs.IdealRefresh.Product
COLLECT_AXIOMS_SUMMARY checked=240 non_standard=0 distinct_axioms=[propext, Classical.choice, Quot.sound]
```

The audit examined 240 declarations by origin module. The only axioms found were `propext`, `Classical.choice` and `Quot.sound`.

<details>
<summary>Named declarations and axiom output</summary>

```text
'IdealRefresh.card_world' depends on axioms: [propext, Classical.choice, Quot.sound]
'IdealRefresh.score_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IdealRefresh.first_view' does not depend on any axioms
'IdealRefresh.left_view' does not depend on any axioms
'IdealRefresh.right_view' depends on axioms: [propext]
'IdealRefresh.last_view' does not depend on any axioms
'IdealRefresh.decode_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'IdealRefresh.row_bounds' depends on axioms: [propext, Quot.sound]
'IdealRefresh.adaptive_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'IdealRefresh.conditional_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'IdealRefresh.adaptive_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'IdealRefresh.fixed_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'IdealRefresh.mem_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
'IdealRefresh.mass_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'IdealRefresh.optimizer' depends on axioms: [propext, Classical.choice, Quot.sound]
'IdealRefresh.value_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'IdealRefresh.independent_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'IdealRefresh.interleaved_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'IdealRefresh.wins_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'IdealRefresh.independent_wins' depends on axioms: [propext, Classical.choice, Quot.sound]
'IdealRefresh.wins_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'IdealRefresh.batch' depends on axioms: [propext, Classical.choice, Quot.sound]
'IdealRefresh.repeat_schedule' depends on axioms: [propext, Classical.choice, Quot.sound]
'IdealRefresh.adaptive_legal' does not depend on any axioms
'IdealRefresh.static_legal' does not depend on any axioms
'IdealRefresh.adaptive_score' depends on axioms: [propext, Classical.choice, Quot.sound]
'IdealRefresh.static_score' depends on axioms: [propext, Classical.choice, Quot.sound]
'IdealRefresh.adaptive_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'IdealRefresh.static_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'IdealRefresh.headline' depends on axioms: [propext, Classical.choice, Quot.sound]
'IdealRefresh.one_copy' depends on axioms: [propext, Classical.choice, Quot.sound]
'IdealRefresh.gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'IdealRefresh.mixture_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Boundary.diagonal' depends on axioms: [propext, Quot.sound]
```

</details>

## Manuscript

The [reproduction instructions](preprints/ideal-refresh/README.md) specify the environment and flags. Two isolated directories containing only the same TeX source, each typeset twice, produced byte-identical 5-page PDFs. The final logs have no warnings or box diagnostics. The committed PDF matches both builds.

| File | SHA-256 |
| --- | --- |
| [paper.tex](preprints/ideal-refresh/paper.tex) | `8e436c33ab1b2f45f827b24857482d510b1e8a849901727c46a7f33b0045947a` |
| [paper.pdf](preprints/ideal-refresh/paper.pdf) | `604ec27e039157853ecd7ed79e201d538e51abd99ffc659ee0b9d92f6c793d4f` |
