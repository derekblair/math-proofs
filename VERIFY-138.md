# PR #138: verification receipt

> **Tranche 7 (math-formalize7-138, §25).** The verdict is still **PARTIAL**, with a smaller gap.
> Lean now excludes every nested pair — whether the smaller complement is attached or atomic
> (`TwoZero.nested_absurd`) — and every incomparable pair with an attached complement, including one
> attached and one atomic complement (`TwoZero.incomparable_one_attached_absurd`), for all `n ≥ 13`
> and without finite checks (§25). This replaces four of the dossier's six C++ censuses by proofs.
> `BoundedCrossFree` now says exactly that the pair is incomparable, has two atomic complements and
> `n < 1024`, so `BoundedResidualLargeCrossRest 3` and `4` are left with one family: incomparable
> pairs with two atomic complements (not both of size three) and `13 ≤ n ≤ 1023`. `|F| ≥ 4n + 10`
> still holds for every `n ≥ 1024` from `VaughanThree` alone, and the full headline still follows
> from `HeightFive`, `FranklTwelve`, `VaughanThree`, `BoundedResidualLargeCrossRest 3` and
> `BoundedResidualLargeCrossRest 4`.
>
> **Tranche 6 (math-formalize6-138, §23–§24).** The verdict is still **PARTIAL**, with a smaller,
> now purely bounded gap. Lean now excludes nested gaps of at least five (§22), incomparable pairs
> with two three-point complements (§23), every attached nested pair — audit gap G1 is discharged —
> and, for the three remaining infinite tails, nested atomic pairs for `n ≥ 512`, one-attached
> incomparable pairs for `n ≥ 64` and both-atomic incomparable pairs for `n ≥ 1024` (§24). So every
> `TwoZero` pair has `n < 1024` (`CriticalPair.card_lt_1024`), and `|F| ≥ 4n + 10` holds for every
> `n ≥ 1024` from `VaughanThree` alone (`headline_of_large`). The full headline follows from
> `HeightFive`, `FranklTwelve`, `VaughanThree`, `BoundedResidualLargeCrossRest 3` and
> `BoundedResidualLargeCrossRest 4` (`headline_of_boundedResidualLargeCrossRest`), the bounded
> configurations `n < 1024` of the dossier's six C++ censuses.
>
> **Tranche 5 (math-formalize5-138, §22).** The verdict is still **PARTIAL**, with a smaller gap.
> Lean now excludes nested gaps of at least five between the two extra members, without weighted
> pairing or finite checks. Every remaining pair is incomparable or has nested gap at most four.
> The headline follows from `HeightFive`, `FranklTwelve`, `VaughanThree`,
> `ResidualLargeCrossRest 3` and `ResidualLargeCrossRest 4`
> (`headline_of_residualLargeCrossRest`).
>
> **Tranche 4 (math-formalize4-138, §21).** The verdict is still **PARTIAL**, with a smaller gap.
> Lean now excludes the case `(p, q) = (2, 0)` with at most one large cross union in each of the
> last two bands, without the dossier's finite checks. The headline follows from `HeightFive`,
> `FranklTwelve`, `VaughanThree`, `TwoLargeCrossRest 3` and `TwoLargeCrossRest 4`
> (`headline_of_twoLargeCrossRest`). The last two hypotheses are exactly the remaining
> configurations with two large cross unions.
>
> **Tranche 3, continued (math-formalize3r-138, §20).** The verdict is still **PARTIAL**, with
> a smaller gap. Lean now proves the case `(p, q) = (1, 1)` of the last two bands for `n ≥ 13`,
> given Vaughan's bound on three-element members, without the dossier's disjoint-support bound
> or its finite checks. The headline follows from `HeightFive`, `FranklTwelve`, `VaughanThree`,
> `AtMostOneExtra 3` and `AtMostOneExtra 4` (`headline_of_atMostOneExtra`). The last two
> hypotheses are the case `(2, 0)` of each of the last two bands.
>
> **Tranche 3 update (math-formalize2-138, §19).** The verdict is still **PARTIAL**, with a
> smaller gap. Vaughan's three-sets theorem enters as a third named published input,
> `VaughanThree`, and closes the sixth band's case `(p, q) = (1, 0)`. The headline now follows
> from `HeightFive`, `FranklTwelve`, `VaughanThree` and two hypotheses, `BandRest 3` and
> `BandRest 4` (`headline_of_bandRest`). Together these cover four of the twelve cases of the
> last two bands: `(1, 1)` and `(2, 0)` in each.
>
> **Tranche 2 update (math-formalize-138, §18).** The verdict is still **PARTIAL**, with a
> smaller gap. Lean now also proves:
> - `|F| ≥ 4n + 6` from `HeightFive` alone;
> - `|F| ≥ 4n + 8` and the headline, from `HeightFive`, `FranklTwelve` (Vučković–Živković)
>   and two hypotheses, `FifthBandRest` and `SixthBandRest`. Together these cover five of the
>   twelve cases of the last two bands.
>
> §1–§17 below are the tranche-1 record and §18 the tranche-2 record. Both are unchanged.

**Verdict: PARTIAL (headline).** PR #138 claims that every minimum height-six counterexample
has at least `4n + 10` members. This lane states that headline exactly in Lean
(`FranklHeightSix.Headline`) but does not prove it. With standard axioms only, it proves:
- `|F| ≥ 4n − 2`, unconditionally (`tian_bound`).
- `|F| ≥ 4n + 2` and `|F| ≥ 4n + 4`, assuming the height-five theorem as the hypothesis
  `HeightFive` (`floor_bound`, `third_band_bound`). This excludes the first three of the PR's
  six size bands.
- `HeightFive → RemainingBandsExcluded → Headline` (`headline_of_remainingBandsExcluded`).

**Exact remaining gap: `RemainingBandsExcluded`**, the three bands `|F| = 4n + 4, 4n + 6,
4n + 8` (`t = 2n + 2, 2n + 3, 2n + 4`). The PR argues them on paper in `EXCLUDE-S3.md`, `s4/`
and `s5/`. Those arguments use two more published theorems (Vučković–Živković, Vaughan) and
exact C++ censuses. Apart from that gap, the height-five theorem remains a hypothesis, as it
is in the PR.

| Bar item | Result |
|---|---|
| Headline theorem proved | **Not met.** `Headline` is stated exactly (§4). It is proved only from `HeightFive` and `RemainingBandsExcluded`. |
| Fresh build on the pinned toolchain (Lean 4.35.0, Mathlib `56a00585`), empty output directory | 18 of 18 modules exit 0, with warnings as errors and no messages (§5) |
| No `sorry`, `admit` or `native_decide` | None (§6) |
| `#print axioms`: standard axioms only | Yes. All 501 constants of the development use only `propext`, `Classical.choice` and `Quot.sound` (§7). |
| `leanchecker` replay | 17 of 17 modules exit 0 (§8) |
| Paper PDF present, claiming exactly what Lean proves | Yes. 13 pages, sha256 `a4ba5d16…` (§15) |
| CI builds the new Lean | Yes, through `lean/Mathproofs.lean` (§14) |

**Identity of this verification.**
- Lane: math-verify-138, on bakkie, 2026-12-10.
- PR: #138 in `derekblair/math-proofs`, *Exclude six size bands for height-six Frankl
  counterexamples*. Base `master`, **draft**, open, with no comments or reviews.
- Branch: `brian/frankl-height-six-near-floor`.
- PR head at the start: **`3b516ac152e86658bf002a774c0b93a19eaab9cc`**. It has 5 commits on
  base `e49cbaf4d`. They add 46 files and 4,159 lines, all under
  `research/dossiers/frankl-height-six-near-floor/`, written `D/` below.
- Lane commits, all fast-forward pushes:
  - `b8593469c` merges master `1847c25b394305c49cf67ace948d215a6e824417` into the branch.
    There were no conflicts: `git merge-tree --write-tree 1847c25b 3b516ac15` exits 0.
  - `917fe393e` formalizes the first two bands.
  - `01759c0c1` formalizes the third band.
  - **`c8403967121fc71f498d02210ddf18d33f000373`** wraps one 102-character Lean line. This is
    the **verified Lean head**: §5–§8 were run on its tree.
  - The commit after it adds this receipt, the preprint and the `CONTENTS.md` entry. It
    changes no Lean file.
- The lane changed no file of the PR's dossier.
  `git diff --quiet 3b516ac15 HEAD -- research/dossiers/frankl-height-six-near-floor`
  exits 0.

## 1. What the pull request contains

Write `|F| = 2t`. Tian's argument gives `t ≥ 2n − 1`, and the PR excludes
`t = 2n − 1, …, 2n + 4`.

| Part | Files (`D/…`) |
|---|---|
| Bands `t = 2n − 1, 2n` | `EXCLUDE-FLOOR.md`, with `CrossTight.lean`, `SmallFiber.lean`, `ShortSetMajority.lean` |
| Band `t = 2n + 1` | `EXCLUDE-NEXT.md`, with `TrimmedFiber.lean`, `AtomicBand.lean` |
| Band `t = 2n + 2` | `EXCLUDE-S3.md`, with `S3Arithmetic.lean` and `AtomicFourth.lean` |
| Band `t = 2n + 3` | `s4/`: 8 documents, 4 C++ censuses, `check2.py`, `DeficitTwo.lean`, `S4Arithmetic.lean`, `replay.sh` |
| Band `t = 2n + 4` | `s5/`: 5 documents, 4 C++ censuses, `scout_s5.py`, `S5Arithmetic.lean`, `replay.sh` |
| Shared and side material | `PRINCIPAL-COMPLEMENTS.md` with `PrincipalComplements.lean` and `HeightTwoFiber.lean`; `PRIVATE-MOMENTS.md` with `PrivateMoments.lean` and `check_private.py`; `EXTENSION-REPLAY.md`; `SHA256SUMS` |

The dossier has 13 Lean files. None of them is under `lean/` or imported by
`lean/Mathproofs.lean`, so CI does not build them (§9, §14).

## 2. Headline claims (exact)

The PR body states the headline as follows:

> any smallest empty-set-free strict-majority counterexample of inclusion height at most six
> must have at least 4n+10 sets, with n its ground-set size. This excludes 4n+8 in addition
> to the five smaller sizes, with the same minimum-member-count then minimum-universe
> convention.

It also states its own scope:

> The structural reductions are paper; finite C++ and Python checks operate on scalar
> profiles, and Lean covers finite-set and scalar parts only. No end-to-end Lean claim,
> general height-six solution, or priority claim.

The six bands and the PR documents that exclude them are:

| `t` | `\|F\|` | PR document | External inputs the document uses |
|---|---|---|---|
| `2n − 1`, `2n` | `4n − 2`, `4n` | `EXCLUDE-FLOOR.md` | Tian §2; the height-five theorem |
| `2n + 1` | `4n + 2` | `EXCLUDE-NEXT.md` | Tian §2; the height-five theorem |
| `2n + 2` | `4n + 4` | `EXCLUDE-S3.md` | also Vučković–Živković (`n ≥ 13`) and Vaughan (three-sets) |
| `2n + 3` | `4n + 6` | `s4/EXCLUDE-S4.md` and 7 companions | as `2n + 2`, plus C++ censuses |
| `2n + 4` | `4n + 8` | `s5/EXCLUDE-S5.md` and 4 companions | as `2n + 2`, plus C++ censuses |

## 3. Independent re-derivation

- **Bands `t = 2n − 1, 2n, 2n + 1`.** The lane re-derived these in full. The Lean proofs
  (§5–§8) and the written proofs of the paper (§15) are that derivation, step by step. They
  follow `EXCLUDE-FLOOR.md` and `EXCLUDE-NEXT.md` with these differences:
  1. The partner `y` of the critical point is chosen by minimality, not by the height-five
     theorem.
  2. The cross-complement bound is proved in a general form (`IsMinimum.principal_card_le`):
     `|U \ C_a| ≤ 2` whenever `N₁₁ ≤ n + 3` and some member contains `x` but neither `y` nor
     `a`. All three bands use this form.
  3. In band `2n + 1`, case (C) with at most three points outside `E` is closed by averaging,
     with three uncovered points for the pairs whose union is `E`.
  4. In the attached block, the strict chain `E ⊊ C_a ⊊ C_z ⊊ U` gives `d ≤ 1` directly. The
     incidence bound with `κ = 2` then finishes the block. No weighted incidence count is
     needed.
  5. In the atomic block with `b ≥ 5`, a short argument through the quota for
     `u + v > n + 1` replaces the dossier's case analysis over `n ≥ 14`, `n = 13` and
     `n ≤ 12`. The incidence bound used there is the dossier's (★), rewritten.

  The written arguments of the PR for these bands are correct (§11). The differences above
  are simplifications, not repairs.
- **Bands `t = 2n + 2, 2n + 3, 2n + 4`.** These were not re-derived in Lean. Three audits
  re-derived them step by step on paper (§11), and the lane re-ran the censuses (§10, §11).

## 4. Statement fidelity

The Lean definitions are in `lean/MathProofs/FranklHeightSix/Basic.lean` and `Main.lean`.

```lean
def UnionClosed (F : Finset (Finset α)) : Prop := ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

def HeightLE (F : Finset (Finset α)) (h : ℕ) : Prop :=
  ∀ C ⊆ F, IsChain (· ⊆ ·) (C : Set (Finset α)) → C.card ≤ h

structure Counterexample (h : ℕ) (F : Finset (Finset α)) : Prop where
  nonempty : F.Nonempty
  members : ∀ A ∈ F, A.Nonempty
  closed : UnionClosed F
  height : HeightLE F h
  noMajority : ∀ x, 2 * freq F x ≤ F.card

structure IsMinimum (h : ℕ) (F : Finset (Finset α)) : Prop where
  counterexample : Counterexample h F
  card_le : ∀ G : Finset (Finset α), Counterexample h G → F.card ≤ G.card
  ground_le : ∀ G : Finset (Finset α), Counterexample h G → G.card = F.card →
    (ground F).card ≤ (ground G).card

def Headline : Prop :=
  ∀ F : Finset (Finset ℕ), IsMinimum 6 F → 4 * (ground F).card + 10 ≤ F.card

def HeightFive : Prop := ∀ G : Finset (Finset ℕ), ¬ Counterexample 5 G

def RemainingBandsExcluded : Prop :=
  ∀ F : Finset (Finset ℕ), IsMinimum 6 F →
    F.card ≠ 4 * (ground F).card + 4 ∧ F.card ≠ 4 * (ground F).card + 6 ∧
      F.card ≠ 4 * (ground F).card + 8
```

Here `ground F` is `⋃ F` and `freq F x` is the number of members containing `x`.

The proved endpoints, verbatim:

```lean
theorem tian_bound {F : Finset (Finset ℕ)} (hF : IsMinimum 6 F) :
    4 * (ground F).card ≤ F.card + 2
theorem floor_bound (H5 : HeightFive) {F : Finset (Finset ℕ)} (hF : IsMinimum 6 F) :
    4 * (ground F).card + 2 ≤ F.card
theorem third_band_bound (H5 : HeightFive) {F : Finset (Finset ℕ)} (hF : IsMinimum 6 F) :
    4 * (ground F).card + 4 ≤ F.card
theorem headline_of_remainingBandsExcluded (H5 : HeightFive) (hR : RemainingBandsExcluded) :
    Headline
-- In ThirdBand.lean, for families over any type with decidable equality:
theorem IsMinimum.card_ne_four_mul_add_two (hF : IsMinimum 6 F) (h8 : 8 ≤ (ground F).card) :
    F.card ≠ 4 * (ground F).card + 2
```

| Informal element | Lean | Fidelity |
|---|---|---|
| "empty-set-free" | `members : ∀ A ∈ F, A.Nonempty` | Exact |
| "strict-majority counterexample": no element lies in more than half of the members | `noMajority : ∀ x, 2 * freq F x ≤ F.card`, with `F` nonempty and union-closed | Exact |
| "inclusion height at most six" | `HeightLE F 6`: every chain has at most six members | Exact. The dossier counts members too: its seven-member chains contradict height six (for example `EXCLUDE-FLOOR.md`, the large-closure step). |
| "smallest … minimum-member-count then minimum-universe convention" | `IsMinimum 6 F`: fewest members, then smallest `ground`, among all counterexamples over `ℕ` | Exact. Every finite family relabels into `ℕ` without changing its size, universe size, height or frequencies. |
| "`n` its ground-set size" | `(ground F).card`, the size of `⋃ F` | Exact. Points outside `⋃ F` lie in no member, so a minimum-universe counterexample has none. |
| Headline `\|F\| ≥ 4n + 10` | `Headline` | **Stated exactly. Not proved.** |
| Tian's floor `\|F\| ≥ 4n − 2` | `tian_bound`; the general `IsMinimum.tian_bound` holds for every height bound and type | Proved, unconditionally |
| Bands `t = 2n − 1, 2n` | `floor_bound` | Proved, assuming `HeightFive` as the PR does |
| Band `t = 2n + 1` | `IsMinimum.card_ne_four_mul_add_two` (needs only `n ≥ 8`); `third_band_bound` | Proved. `HeightFive` enters only through `n ≥ 8`. |
| Bands `t = 2n + 2, 2n + 3, 2n + 4` | `RemainingBandsExcluded` | **Hypothesis. Not proved: this is the gap.** |
| Height-five theorem (Shimizu; Wang) | `HeightFive` | Hypothesis, as in the PR. This lane did not compare it with the statements proved in those works. |
| `PRINCIPAL-COMPLEMENTS.md`: `\|U \ C_a\| ≤ 2` for every `a` | `IsMinimum.principal_card_le` | Proved only under `N₁₁ ≤ n + 3` and a member containing `x` but neither `y` nor `a`. That form is all bands 1–3 need. |

The Lean `Headline` is the PR's headline, with no weakening. `headline_of_remainingBandsExcluded`
shows that the formalized bands plus `RemainingBandsExcluded` give exactly that headline.

## 5. Fresh build (pinned toolchain, empty output directory)

**Pin on the branch:** `lean/lean-toolchain` is `leanprover/lean4:v4.35.0`, and
`lean/lake-manifest.json` pins Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. These are
master's pins.

**Binary:** `~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean`, which reports
"Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc,
Release)".

**Dependencies:** the prebuilt Mathlib `56a00585` package oleans in
`~/lean-cache/mathlib-56a00585/packages/*/.lake/build/lib/lean`. They were used read-only.
Nothing was installed or rebuilt.

The output directory `$OUT` did not exist before the build. Each module was compiled from
`lean/`, one at a time in import order, under a memory cap:

```sh
export LEAN_PATH=$(ls -d ~/lean-cache/mathlib-56a00585/packages/*/.lake/build/lib/lean | sort | paste -sd:):$OUT
systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 \
  ~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean -DwarningAsError=true --root=. \
  -o $OUT/MathProofs/<M>.olean -i $OUT/MathProofs/<M>.ilean MathProofs/<M>.lean
```

A module counts as passing only if it exits 0 and its `.olean` exists.

| Module (`lean/MathProofs/…`) | Lines | Exit | Wall time (s) | Max RSS (MiB) |
|---|---:|---:|---:|---:|
| `FranklHeightSix/Basic.lean` | 142 | 0 | 0.6 | 1736 |
| `FranklHeightSix/Small.lean` | 102 | 0 | 0.7 | 1731 |
| `FranklHeightSix/Deletion.lean` | 100 | 0 | 0.6 | 1723 |
| `FranklHeightSix/Height.lean` | 231 | 0 | 0.7 | 1758 |
| `FranklHeightSix/Minimality.lean` | 234 | 0 | 0.8 | 1765 |
| `FranklHeightSix/Staircase.lean` | 231 | 0 | 0.9 | 1757 |
| `FranklHeightSix/LargeClosure.lean` | 171 | 0 | 0.8 | 1738 |
| `FranklHeightSix/CrossBound.lean` | 232 | 0 | 0.8 | 1762 |
| `FranklHeightSix/LowWeight.lean` | 127 | 0 | 0.8 | 1764 |
| `FranklHeightSix/Floor.lean` | 167 | 0 | 0.9 | 1881 |
| `FranklHeightSix/Trim.lean` | 138 | 0 | 0.8 | 1866 |
| `FranklHeightSix/ThirdBand/Basic.lean` | 210 | 0 | 0.9 | 1871 |
| `FranklHeightSix/ThirdBand/Regular.lean` | 120 | 0 | 1.0 | 1902 |
| `FranklHeightSix/ThirdBand/Scalar.lean` | 123 | 0 | 1.3 | 1811 |
| `FranklHeightSix/ThirdBand/Exceptional.lean` | 758 | 0 | 2.0 | 1961 |
| `FranklHeightSix/ThirdBand.lean` | 54 | 0 | 0.8 | 1862 |
| `FranklHeightSix/Main.lean` | 62 | 0 | 0.7 | 1842 |
| `FranklHeightSix.lean` (umbrella) | 35 | 0 | 0.6 | 1823 |
| **Total** | **3,237** | | | |

No module printed any message. The script ended with `FRESH_BUILD_STATUS=0`. Every line is
at most 100 characters.

## 6. Forbidden-token scan

```sh
cd lean
grep -rnE '\bsorry\b|\badmit\b|native_decide|^\s*axiom\b|implemented_by|@\[extern|\bunsafe\b|maxHeartbeats|skipKernelTC|decide \+kernel' \
  MathProofs/FranklHeightSix MathProofs/FranklHeightSix.lean
```

The output is empty, and `grep` exits 1 (no match). The word "external" occurs twice, in
docstrings that call `HeightFive` an external input. The only `decide` in the development is
a plain one at `LowWeight.lean:69`, which settles a small finite goal. The only `set_option`
is `hygiene false`, scoped to nine local notation declarations in
`ThirdBand/Exceptional.lean`. Nothing touches heartbeats, recursion depth or the kernel.

## 7. Axioms (verbatim, from the fresh build)

An `#eval` metaprogram enumerated every constant whose module has the prefix
`MathProofs.FranklHeightSix` and collected the axioms of each with `collectAxioms`. It then
ran `#print axioms` on the main theorems. It was compiled against the fresh build output of
§5 and exited 0 (2.7 s, 1845 MiB).

```text
modules: 17; theorems: 429; other constants: 72
axioms used (union): [Quot.sound, Classical.choice, propext]
constants with a non-standard axiom: 0 []
'FranklHeightSix.tian_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.floor_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.third_band_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_remainingBandsExcluded' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.IsMinimum.card_ne_four_mul_add_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.IsMinimum.four_mul_add_four_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.Exceptional.false' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.hard_case_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.ThirdPair.not_caseA' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.ThirdPair.not_caseB' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.ThirdPair.not_caseC' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The 17 modules are the 18 files of §5 without the umbrella, which defines nothing. The 72
other constants include definitions, structures and compiler-generated auxiliaries.
`Headline`, `HeightFive` and `RemainingBandsExcluded` are definitions of propositions, so the
headline itself has no `#print axioms` line.

## 8. `leanchecker` replay

`leanchecker` comes from the same 4.35.0 toolchain, with the same `LEAN_PATH`, under
`MemoryMax=16G`. It was run once per module, as `leanchecker MathProofs.FranklHeightSix.<M>`.
It matches module names by prefix, so the run for `ThirdBand` also re-checks its four
submodules, which explains that run's memory.

| Module (`MathProofs.FranklHeightSix.…`) | Exit | Wall time (s) | Max RSS (MiB) |
|---|---:|---:|---:|
| `Basic` | 0 | 1.1 | 1447 |
| `Small` | 0 | 1.1 | 1449 |
| `Deletion` | 0 | 1.1 | 1449 |
| `Height` | 0 | 1.1 | 1456 |
| `Minimality` | 0 | 1.1 | 1450 |
| `Staircase` | 0 | 1.2 | 1454 |
| `LargeClosure` | 0 | 1.1 | 1450 |
| `CrossBound` | 0 | 1.1 | 1464 |
| `LowWeight` | 0 | 1.2 | 1475 |
| `Floor` | 0 | 1.2 | 1563 |
| `Trim` | 0 | 1.1 | 1555 |
| `ThirdBand.Basic` | 0 | 1.2 | 1556 |
| `ThirdBand.Regular` | 0 | 1.3 | 1556 |
| `ThirdBand.Scalar` | 0 | 1.3 | 1466 |
| `ThirdBand.Exceptional` | 0 | 1.3 | 1559 |
| `ThirdBand` | 0 | 2.7 | 6643 |
| `Main` | 0 | 1.1 | 1559 |

No run printed any output. The script ended with `LEANCHECKER_STATUS=0`.

## 9. The PR's own Lean files

The 13 dossier Lean files were compiled in place, one at a time, under `MemoryMax=12G`, on
two pins:
- the PR's own pin, Lean 4.34.1 (commit `5045d005…`) with Mathlib `d13f23b7`, as
  `EXTENSION-REPLAY.md` specifies;
- master's pin, Lean 4.35.0 with Mathlib `56a00585`.

```sh
export LEAN_PATH=$(ls -d ~/lean-cache/mathlib-<pin>/packages/*/.lake/build/lib/lean | sort | paste -sd:)
cd research/dossiers/frankl-height-six-near-floor
systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0 <toolchain>/lean <file>.lean
```

| File (`D/…`) | Exit, 4.34.1 | Time (s) | Exit, 4.35.0 | Time (s) | Max RSS (MiB), 4.35.0 |
|---|---:|---:|---:|---:|---:|
| `AtomicBand.lean` | 0 | 1.4 | 0 | 1.1 | 1769 |
| `AtomicFourth.lean` | 0 | 6.7 | 0 | 5.5 | 3048 |
| `CrossTight.lean` | 0 | 0.2 | 0 | 0.2 | 487 |
| `HeightTwoFiber.lean` | 0 | 0.6 | 0 | 0.6 | 1613 |
| `PrincipalComplements.lean` | 0 | 0.2 | 0 | 0.2 | 478 |
| `PrivateMoments.lean` | 0 | 0.8 | 0 | 0.7 | 1829 |
| `S3Arithmetic.lean` | 0 | 0.1 | 0 | 0.1 | 470 |
| `ShortSetMajority.lean` | 0 | 0.6 | 0 | 0.6 | 1615 |
| `SmallFiber.lean` | 0 | 0.8 | 0 | 0.8 | 1733 |
| `TrimmedFiber.lean` | 0 | 0.7 | 0 | 0.7 | 1833 |
| `s4/DeficitTwo.lean` | 0 | 0.6 | 0 | 0.7 | 1790 |
| `s4/S4Arithmetic.lean` | 0 | 24.6 | 0 | 16.8 | 4219 |
| `s5/S5Arithmetic.lean` | 0 | 33.1 | 0 | 23.7 | 4709 |

- **Axioms.** On each pin the files print 42 axiom lines. 18 are
  `[propext, Classical.choice, Quot.sound]`, 11 are `[propext, Quot.sound]`, 7 are
  `[propext]`, and 6 do not depend on any axioms. All are standard.
- **Warnings.** The only other messages are warnings: linter warnings in `TrimmedFiber`, and
  deprecation warnings for `if_neg` in `AtomicBand` and `AtomicFourth`.
- **Automation.** No file uses `sorry`, `admit`, `native_decide` or an `axiom` declaration.
  The finite checks use `decide +kernel`, which is kernel reduction. The census theorems in
  `S4Arithmetic`, `S5Arithmetic` and `AtomicFourth` raise `maxHeartbeats` and `maxRecDepth`
  for those declarations only.
- **Manifest.** `sha256sum -c D/SHA256SUMS` passes 7 of 7.

These files prove finite-set and scalar lemmas. They do not state the band exclusions,
which matches the PR's own description (§2).

## 10. The PR's non-Lean replays

Each was run in place at `b8593469c`; the dossier is identical at every later head. Python
was 3.14.10, and the replay scripts compile their censuses with the system `c++` (GCC 16.2.1,
`-std=c++17 -O3`). The two replay scripts ran under `MemoryMax=4G`.

| Command | Exit | Time (s) | Max RSS (MiB) | Output (tail) |
|---|---:|---:|---:|---|
| `bash s4/replay.sh` | 0 | 39.6 | 225 | `OK`, then `FRANKL_S4_EXACT_REPLAY_COMPLETE` |
| `bash s5/replay.sh` | 0 | 64.3 | 231 | `FRANKL_S5_EXACT_REPLAY_COMPLETE` |
| `python3 check_private.py` | 0 | 0.0 | 11 | `240 family/draw moments and 21090 exact sampled tuples` |

The replays reproduce the PR's recorded completion markers. They are not independent of the
PR's reasoning: they encode its reduced conditions. §11 records the independent checks.

## 11. Independent audits of the written arguments

Four audit agents, each working from a fresh context, each read one part of the dossier and
re-derived every step. The lane checked each reported gap itself.

| Audit | Scope | Verdict |
|---|---|---|
| 1 | `EXCLUDE-FLOOR.md`, `PRINCIPAL-COMPLEMENTS.md` | No error and no gap that affects validity. Every step was re-derived. Random tests covered the deficit bound (5,403 instances), the deletion step (1,395) and a larger-slack lemma (2,344). Brute force confirmed the low-weight maximum of 6. |
| 2 | `EXCLUDE-NEXT.md`, `EXCLUDE-S3.md` | No error. Exact integer searches found no solution of any case system for band `2n + 1` at `8 ≤ n ≤ 320` or band `2n + 2` at `13 ≤ n ≤ 320`, apart from points the side-cap argument excludes. The Lean decision checks were replayed in Python. |
| 3 | `s4/` (band `2n + 3`) | No error. One gap, G1, needing a text and code fix. One citation gap. Case coverage and census prunes were checked, the latter by switching off single filters. |
| 4 | `s5/` (band `2n + 4`) | No error. G1 again, inherited from `s4/`, and a minor gap G3. All censuses pass unmodified, and mutation testing confirms the filters the documents call decisive. |

The gaps:
- **G1, the attached-B roster bound (bands `2n + 3`, `2n + 4`).** In the case of two nested
  exceptional complements `B ⊊ L` with `|L \ B| = k`, the dossier bounds the two rectangle
  sides by `U + V ≤ n − b`. This is at `s4/NESTED-BOTH.md:56–57`, inherited at
  `s5/S5-NESTED-AND-ONE.md:63` and `:91`. In code it is line 30 of
  `s4/nested_both_final.cpp` and of `s5/nested_both_lambda1_joint.cpp`:
  `if(attached&&U+V>n-b)continue;`.
  - The height-two argument gives only `U + V ≤ n − b − k + 2`, which is `n − b + 1` when
    `k = 1`.
  - The bound is load-bearing: deleting the line leaves 1,626,694 residual profiles on
    `13 ≤ n ≤ 160`.
  - **Lane re-run.** The lane applied the corrected condition `U+V>n-b+(k==1)` to fresh copies
    of both programs, after a diff confirmed that line 30 was the only change. It compiled
    them with `g++ -std=c++17 -O3` and ran each on its full range:

    ```text
    s5_k1: NESTED_TWO_REALIZED_EXACT 13 511 residual 0 EXIT 0 TIME 27.9 s RSS 11 MiB
    s4_k1: NESTED_TWO_REALIZED_EXACT 13 511 residual 0 EXIT 0 TIME 28.6 s RSS 11 MiB
    ```

  - Audit 4 reports that the analytic argument for `n ≥ 512` needs only `U + V ≤ n`.
  - So the conclusion stands, but the text and the code both need the corrected bound.
- **G2, Vaughan's theorem is not stated precisely (bands `2n + 2` to `2n + 4`).** Audits 2
  and 3 found this independently.
  - The dossier uses the theorem only through paraphrases. Each point lies in at most two
    triples (`s4/ONE-EXCEPTION.md:9`), applied after adjoining the empty set
    (`s4/NESTED-BOTH.md:142`).
  - `EXCLUDE-S3.md` cites the theorem (`:6–7`) and uses it (`:92–96`) without stating its
    hypotheses or conclusion.
  - The implicit step: `F ∪ {∅}` is union-closed with `2t + 1` members, and every point lies
    in at most `t` of them. So it fails the ordinary conjecture, and Vaughan's theorem
    applies.
  - Audit 2 checked the use against the published abstract (JCMCC 49 (2004) 73–84).
  - The fix is to state the theorem and the `F ∪ {∅}` step.
- **G3, the endpoint `n = 64` (band `2n + 4`).** `s5/S5-ONE-EXCEPTION.md:29–31` claims
  `S ≥ 17n/12 > 4(n + 4)/3` for `n ≥ 64`, but the two sides are equal at `n = 64`.
  - The lane confirmed this: `17n > 16n + 64` holds exactly when `n > 64`.
  - The conclusion still holds. The sharper bound `d ≤ 1 + ⌊√(3n)⌋` covers `n = 64`, as does
    integrality, and `scout_s5.py` already scans `n ≤ 65`.
- **Minor points with no effect on validity:**
  - `CrossTight.deficit_cancels` uses one `t` for two quantities. It applies after a shift.
  - Six `CrossTight` theorems are cited nowhere.
  - `EXCLUDE-FLOOR.md` names none of its Lean files.
  - `EXCLUDE-FLOOR.md:24–25` cites the height-five theorem where minimality suffices.
  - Some notation clashes.

Taken together: the audits found no error in any band. Bands `2n − 1` to `2n + 1` hold as
written. Bands `2n + 2` to `2n + 4` hold given the cited theorems, once G1–G3 are repaired.
The lane re-ran the G1-corrected censuses itself; the rest of their audit is the agents'
work and was not re-derived by the lane.

## 12. Prior art

The brief asks the lane to note prior art found in the dossier, and to flag the claim if it
appears already known. The dossier cites only its inputs (§13): Tian (arXiv:2608.25147v1),
Shimizu (Zenodo 23244603, aiXiv:2610.01371), Wang (Zenodo 23252932, aiXiv:2610.01315),
Vučković–Živković and Vaughan. It makes no priority claim. A web and arXiv search on
2026-12-10 found these results on the conjecture at bounded height:
- arXiv:2112.06659, *Union-closed Sets Conjecture Holds for Height No More Than 3 and Height
  No Less Than N-1*;
- arXiv:2412.18740, *Chain Conditions and Optimal Elements in Generalized Union-Closed
  Families of Sets* (chains of at most three sets);
- arXiv:2509.12537, *An averaging result for union-closed families of sets* (height four);
- arXiv:2608.25147, *Frankl's Conjecture at Height Four and the Structure of Height-Five
  Counterexamples*, which the dossier cites as Tian;
- the height-five works of Shimizu (Zenodo 23244603) and Wang (Zenodo 23252932), which the
  dossier cites.

None treats height six. The claim does not appear to be already known.

## 13. External inputs

| Input | Used by | Status here |
|---|---|---|
| Tian, arXiv:2608.25147v1, §2 | all bands | Reproved in Lean (Lemmas 2.1–2.3 and Proposition 2.5 in the form used) |
| Height-five theorem (Shimizu; Wang) | all bands, for `n ≥ 8` and the choice of `y` | Hypothesis `HeightFive`, used only for `n ≥ 8`. The choice of `y` uses minimality instead. |
| Vučković–Živković 12-element theorem | bands `2n + 2` to `2n + 4`, for `n ≥ 13` | Not used by the Lean |
| Vaughan, three-sets in a union-closed family | bands `2n + 2` to `2n + 4` | Not used by the Lean (G2) |

## 14. CI, pins and merge

- **What CI builds.** `.github/workflows/lean_action_ci.yml` builds the `lean/` package.
  `lean/Mathproofs.lean` imports `MathProofs.FranklHeightSix` (line 58), so every run from
  `917fe393e` on compiles the new development. The 13 dossier files are outside the package,
  so no CI run compiles them; §9 is the only build evidence for them.
- **Runs.** All are "Lean Action CI".

  | Head | Run (push) | Run (pull_request) | Result |
  |---|---|---|---|
  | `3b516ac15` (PR at the start) | 46213439582 | 46213443704 | success, success |
  | `b8593469c` (merge of master) | 48567862489 | 48567859770 | success, success |
  | `917fe393e` (bands 1–2) | 48575715399 | 48575725058 | success, success |
  | `01759c0c1` (band 3) | 48591205705 | 48591228919 | success, success |
  | `c84039671` (verified Lean head) | 48596087668 | 48596104664 | success, success |

- **Pins.** The branch now has master's pins (§5). The dossier files compile under both its
  own pin and master's (§9).
- **Merge.** Master `1847c25b` merged cleanly. After the merge the branch is 0 commits behind
  `origin/master`.
- **Not done, per the brief.** The PR was not merged, not taken out of draft, and not
  commented on.

## 15. Paper

**Location.**
[`preprints/frankl-height-six-near-floor-December-10-2026/`](preprints/frankl-height-six-near-floor-December-10-2026/),
containing `paper.tex`, `paper.pdf` and `README.md`. This is a new folder in the existing
`preprints/<slug>/` layout, with no new top-level structure. `CONTENTS.md` has an entry for
it.

**Title.** *Minimum height-six Frankl counterexamples: Tian's floor and the first three size
bands* (draft, 10 December 2026).

**What it claims.** Exactly what Lean proves. Its status table (Table 1) lists:
- the three bounds `|F| ≥ 4n − 2`, `4n + 2` and `4n + 4`, with their hypotheses;
- the reduction of the headline to the three remaining bands;
- the headline itself, as stated in Lean and **not proved**.

**Contents.**
- Tian's reduction (§3), the height-six tools (§4), and the first two bands (§5).
- The third band (§6), each step with its Lean name. Remark 6.16 lists the departures from
  `EXCLUDE-NEXT.md`.
- The reduction (§7), the verification record (§8), and the PR's other material, including
  the audit gap G1 (§9).
- Scope and limitations (§10).

**Build.** Tectonic 0.17.0
(`~/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic`),
offline, with its cached bundle. No TeX installation was used or changed.

```sh
cd preprints/frankl-height-six-near-floor-December-10-2026
SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --keep-logs --outdir <scratch> paper.tex
```

The build exits 0, and two builds are byte-identical. `SOURCE_DATE_EPOCH` is
2026-12-10T00:00:00Z.

**Log.** There are 0 overfull boxes and 0 undefined references. There are 4 underfull lines,
all in paragraphs set around long monospace Lean names.

**PDF.**
- 13 pages, US letter, PDF 1.5, 135,660 bytes, not encrypted.
- `pdffonts` lists 19 fonts, all embedded (Latin Modern and `MSBM10`).
- The source is ASCII only: `LC_ALL=C grep -P '[^\x00-\x7F]' paper.tex` finds nothing.

**Visual check.** All 13 pages were rendered and inspected. There is no clipping, overlap,
missing glyph or blank page.

**Digests (sha256).**

```text
a4ba5d1608a3e2fa2581b9420ba033d4bbd3b27e9507c6c4c9d933b28f1dc2df  paper.pdf
8ebcabcf704b74a7660ad306223ff5578071e49c2e3a0534d7c6424e461e7e7c  paper.tex
3fadf37b5b2888dca81915b7ae75229833348fa70458c21069ffa345a5694ac5  README.md
```

## 16. Files (sha256)

**The Lean development, at the verified Lean head `c84039671`:**

```text
f9adf845ffa549a5d546816ce0e4836817dd2426465da28233769ced74ff304c  lean/MathProofs/FranklHeightSix.lean
5d0805e83da4169f2ffa3e0d77f30826d6d05f2f622cdeade958308dc943aab9  lean/MathProofs/FranklHeightSix/Basic.lean
780179a09aa32eabdfd7599a50025618c89bbdd875b3dc62802f06551c228001  lean/MathProofs/FranklHeightSix/CrossBound.lean
6c84dfdd648cbd832eb64f0fd0e6bb071fd5aa85ecc920722eb7754ba222cd8b  lean/MathProofs/FranklHeightSix/Deletion.lean
36a7728bdc411103dd10d548fc79314b9866f9dac04cbf8c4e4b6e51afb80208  lean/MathProofs/FranklHeightSix/Floor.lean
51934f694a93c32ed0a116f536efe955b9a5a44709280edf0fe3704ad4d626c4  lean/MathProofs/FranklHeightSix/Height.lean
55c00fbe8b7292b2e7f5a58e5bc7f3f83ae5bc240aee56905217426fea4a51f8  lean/MathProofs/FranklHeightSix/LargeClosure.lean
8e0ac3c924f308d245da1ab30dec65581e0ff47f797c62cfa8c2eabff0461fa5  lean/MathProofs/FranklHeightSix/LowWeight.lean
efdf66e30f452d3b656910ba98b64a25d55f3abce98fe4618d7dcdb4b51e1fea  lean/MathProofs/FranklHeightSix/Main.lean
94361b458c59c4fa5477aa7327d6f77c40925d9225e4e4fc6f79a357b1e8e920  lean/MathProofs/FranklHeightSix/Minimality.lean
0c70ab3ba0a01a4e8c6cec24d3065d1011bfe1ffcb011b151fafa2fead684280  lean/MathProofs/FranklHeightSix/Small.lean
d851747fd9442ebba612e7dc23ae9b58000640e5efd160888f464e1befb2a6f1  lean/MathProofs/FranklHeightSix/Staircase.lean
c813c0d46ba45e456338ab7ffeb78b02e5f560a3a686dd5026793cca0904efba  lean/MathProofs/FranklHeightSix/ThirdBand.lean
a3d45079c88ae5174f9247786694b35584db4d026d385bbde8eab548f8c9aa70  lean/MathProofs/FranklHeightSix/ThirdBand/Basic.lean
eb5ffb8728f7f6ef05f36c5b00155bce45998c74401dda18da329acee1489d12  lean/MathProofs/FranklHeightSix/ThirdBand/Exceptional.lean
b6abd1ad5838b8f836982b709932636156810a7747c797ecaf9f09ba2e4c8d47  lean/MathProofs/FranklHeightSix/ThirdBand/Regular.lean
4465926ebac9ca90ce9da59b9c12a77f0fdcc648aaa0989802232e57f93fbbf6  lean/MathProofs/FranklHeightSix/ThirdBand/Scalar.lean
c20f463c4f573bae6b0f6bb807c604560b27d2f0d465d096047102a8a3c424ed  lean/MathProofs/FranklHeightSix/Trim.lean
fe9945f9ed33be1ea473b4a65e20b027ec1b0c543cb5dffd3337ed826ae3453c  lean/docs/frankl-height-six-near-floor.md
```

`lean/Mathproofs.lean` gains the line `import MathProofs.FranklHeightSix`.

**The PR's dossier,** all 46 files, relative to `D/`. They are unchanged since `3b516ac15`.

```text
c49f29726e256dc8375ad68dd66c88be00f0561cb8138bc693834c1396c4dc51  AtomicBand.lean
4a383aacaca585e6010449f3b010279f6e96c3e0bd40b2cb578e26f1dd1fa8ed  AtomicFourth.lean
20bf1fa0c54269005cc312997dace08acfa2f6d234efb97d5f1c7fef6440fdf9  CrossTight.lean
884e212b1fc6abb4252692288e0b26a5b7ea3a99c753a5c7886f1a658c88d958  EXCLUDE-FLOOR.md
8e6edfeefeaa5fec3f2176cc51e93ba20061d2c354c6ef85dee27143dd8978f1  EXCLUDE-NEXT.md
f69fb38cfeaf96ab398dec6865b8ea5b1da1a032dc6e3d42dea34394862c2bf2  EXCLUDE-S3.md
2c4e95cf60fd16da2c5581485d4c99285c95953bb0840e7c70fc5e7b1287ca2d  EXTENSION-REPLAY.md
e304ee7348d8675036b1bb6212dbb169ea44a9f8e9da053a0d7521f84bfcb20c  HeightTwoFiber.lean
7161a8cf8bb329727bc83589c8357910d156e7e4be7c433b314258604b14593e  PRINCIPAL-COMPLEMENTS.md
9b30fff4789102727d0b88a2a13c3072e6a24ea29a0fbd96a66fd27ce99fe1e6  PRIVATE-MOMENTS.md
15435adb395435e3b993e945baf2b12606f342d643d5a8920de10e31d7fb89d9  PrincipalComplements.lean
0dc1d4d593f2cf8f96a831597dc907b0e9750202f10c48f1f44a2a8fcb98e9b6  PrivateMoments.lean
41564d8e39abc40c7aa2e0b1cfba11ecb1e726b23a7cc0329c621286779e4a77  S3Arithmetic.lean
e76bf8a5a7e22f7c05521e6ff4548009901912c0da86caa702c0a06645221af5  SHA256SUMS
63accc2a39d809653acfb6abca30052ada9054ea51951cd7419e25622f75a59a  ShortSetMajority.lean
c86c9415c5e541cd24820d7c1c5e37c104826a4ca6e08733e7998df8db54aaa0  SmallFiber.lean
ce65daf70c6d0ee8e2cd6e9021a2ab5fa5ec12020d8cd6b84e8b172202fe6c18  TrimmedFiber.lean
558eb297460de9de5ad31dd8cb3dbfa861b2df2e846aeaeeecbc5228a71f980e  check_private.py
563f5c0889b3dc338871a126d6ba8710cd5de57f8255b236d07fd2629e1347bd  s4/ASYMPTOTIC.md
67b3f1d3fa900e2355c1ac9ad6e31d9107008d27dfc0d8b91a3559f238834b29  s4/DeficitTwo.lean
a393a3cfb61c97a6af57fe6f34628ac4f73c3bb65cb425d003fce8f3c43f72d9  s4/EXCLUDE-S4.md
32f79144a4025d4e61df4757ad09c3166cb70a908e6e2bbeea7ab39c700de348  s4/FINITE-METHOD.md
8f47eab16e10f1f670856edc3aa1d7aa75c1cb3efb70e01d78501c6ce4401e12  s4/INCOMPARABLE.md
5390623466c920ae5680b7a471f753a0afaddb7d76edf916c23c29cf148b7b3e  s4/NESTED-BOTH.md
5790be1ecbe41d134f1ba71a8aa531be0048bc73691a2ef7541759ba3fa25122  s4/ONE-EXCEPTION.md
bc8512e00fd98c60b3c925279015df047e2f6fcb1e0966418896cc1049b2430b  s4/ONE-LARGE-REALIZED.md
46d15eda69b99c90320c7d79cb9175fd94dc480a7819caa5816c9462923138ec  s4/REPLAY.md
78cc042e40f5f90269f623b5f3996fc49e8831becf2aa91023f5ec845fd0ace2  s4/S4Arithmetic.lean
4ff03983273df5461ae92f1bc297499aadc82194bb3a1ba78fc4af0d51344cc3  s4/both_atomic.cpp
aeb44b8cd0075161ae878015d547982497c6257781553bca980a38a83f28c3cd  s4/check2.py
c85b83cf2016a985d6cafd479ad7199bb7f93f8d490ef583e9c6e44602dd7f4a  s4/nested_both_final.cpp
0a0598d9a0bff9079fd7bbc3344322790dbc13b671798df20663ed9a5e148401  s4/one_attached.cpp
d5af0720e43de42bfc2edb41fcd6e3374dc0a2da26286ef6f9712a2a61cfdf6a  s4/one_large_realized.cpp
a9c5ef97882116378597a352f9f72476ccdeff0f0fe03a21bab1e72378055992  s4/replay.sh
85ace6a449cbe205d12cc0783026e17b6ace136d1ea71937cdd0c9e6dfc21ee3  s5/EXCLUDE-S5.md
ccaaac30ae29c257e1caba4a72b9e2b9491fab6d5dbccc66db25910f30b3e1e0  s5/REPLAY.md
b6fb3101a41ac6fa14cfbf5fbe070dc10dd046e2085c5b3307baeaf58388a9a5  s5/S5-INCOMPARABLE.md
50bbe738210c281100b780a229d35d950e3b7875ffc8ceb6f3eadfcaeec9209d  s5/S5-NESTED-AND-ONE.md
68acea25e6f482ab7c316f9b92c4f996ed4ff24ab7c14f387ab1a5efc697d83e  s5/S5-ONE-EXCEPTION.md
6f2b4a737e3126cc73cfd52938dfd4b3626792ff32dbf36dbd8d3903b5629ae1  s5/S5Arithmetic.lean
ef883f65d6b2d6703348fa65146e93e9703fb531c923506b941b656bf7b03d0c  s5/both_atomic.cpp
1ead288aeafe1d60c6bf62037049155239e35880a14d1226f819301c4a80f8c5  s5/nested_both_lambda1_joint.cpp
3fca5790ade944cd8e7d406c2075675072a8982ca4cd13d2890d4351e3934bcd  s5/one_attached.cpp
3d64de7e94a364ce42871823e3b3569e9f7e46e76ea48811abe26b58c80a5d1f  s5/one_large_lambda1.cpp
086a74a41f9e29418c130a25d4a889a93f24f15de79f89b633f690c1037d479a  s5/replay.sh
3fc2c96b150e560534067d3c1ed953a584abaa325723c2e8df4f36483b8fc099  s5/scout_s5.py
```

## 17. Observations for the coordinator

1. **What a PASS would need: `RemainingBandsExcluded` in Lean.** The third band took about
   1,400 lines (`Trim` and `ThirdBand/`), built on about 1,600 lines of shared foundations.
   The remaining bands are larger:
   - **`t = 2n + 2`** is fully analytic. It needs two more external theorems as named
     hypotheses, like `HeightFive`: Vučković–Živković for `n ≥ 13`, and Vaughan's three-sets
     theorem, stated exactly (G2).
   - **`t = 2n + 3` and `2n + 4`** need the structural case analysis of `s4/` and `s5/`. They
     also need the censuses as kernel-checked certificates, over ranges up to `n = 1023`.
     The dossier already kernel-checks its `n ≤ 63` banks with `decide +kernel` in 17–33 s.

   A formalize lane could take `t = 2n + 2` first.
2. **G1 must be fixed in the dossier before anyone relies on bands `2n + 3` and `2n + 4`.**
   The text needs fixing at `s4/NESTED-BOTH.md:56–57` and `s5/S5-NESTED-AND-ONE.md:63, 91`,
   and the code at line 30 of `s4/nested_both_final.cpp` and of
   `s5/nested_both_lambda1_joint.cpp`. With the corrected bound the censuses still return
   residual 0 (§11). This lane did not edit the dossier.
3. **G2 and G3** are citation and endpoint repairs. They do not change any outcome (§11).
4. **CI never builds the dossier Lean.** This holds for all 13 files, as it did for PRs #137
   and #291. §9 is the only build evidence for them.
5. **Review records.** The PR body and `EXTENSION-REPLAY.md` mention an independent review,
   but the dossier contains no review record. §11 is this lane's.
6. **`HeightFive` could be narrowed.** The Lean uses it only for `n ≥ 8`. A proof of `n ≥ 8`
   for minimum height-six counterexamples, by another route, would make `floor_bound` and
   `third_band_bound` unconditional.

## 18. Tranche 2: formalizing the remaining bands (math-formalize-138)

**Verdict: PARTIAL (headline).** `FranklHeightSix.Headline` (`|F| ≥ 4n + 10`) is still not
proved. Tranche 2 replaces the gap `RemainingBandsExcluded` (three whole bands) with two
hypotheses that cover five of the twelve cases of the last two bands. With standard axioms
only, Lean now also proves:
- **`|F| ≥ 4n + 6`, assuming `HeightFive` only** (`fourth_band_bound`). This is the whole band
  `t = 2n + 2` (`EXCLUDE-S3.md`). Its core, `IsMinimum.card_ne_four_mul_add_four`, assumes
  `n ≥ 8` instead of `HeightFive`.
- **`|F| ≥ 4n + 8`, assuming `HeightFive`, `FranklTwelve` and `FifthBandRest`**
  (`fifth_band_bound`). This is the band `t = 2n + 3` (`s4/`) except two cases. Its core,
  `IsMinimum.card_ne_four_mul_add_six`, assumes `n ≥ 13` and the conclusion of `FifthBandRest`
  for the family at hand.
- **`|F| ≠ 4n + 8` when `n ≥ 13` and every critical pair has `N11 < n`**
  (`IsMinimum.card_ne_four_mul_add_eight`). This is the band `t = 2n + 4` (`s5/`) except three
  cases.
- **`HeightFive → FranklTwelve → FifthBandRest → SixthBandRest → Headline`**
  (`headline_of_bandRests`).

**Exact remaining gap: `FifthBandRest` and `SixthBandRest`** (`Main.lean`), verbatim:

```lean
def FifthBandRest : Prop :=
  ∀ F : Finset (Finset ℕ), IsMinimum 6 F → ∀ x y, CriticalPair F x y 3 →
    (F.filter (fun A => x ∈ A ∧ y ∈ A)).card + (F.filter (fun A => x ∉ A ∧ y ∉ A)).card ≤
      2 * (ground F).card

def SixthBandRest : Prop :=
  ∀ F : Finset (Finset ℕ), IsMinimum 6 F → ∀ x y, CriticalPair F x y 4 →
    (F.filter (fun A => x ∈ A ∧ y ∈ A)).card < (ground F).card
```

`CriticalPair F x y k` (`Band/Basic.lean`) holds when:
- `x` and `y` are distinct undominated points of the universe;
- `|F| = 4n + 2k`;
- `x` lies in `2n + k` members, which is half of them;
- `y` lies in more than `n + k/2` of the members avoiding `x`, that is, `2N01 > 2n + k`.

Write the cells of a critical pair as `N11 = n − 1 + p` and `N00 = n − 1 + p + q`, where
`2(p + q) < k + 2` (paper, Lemma 6.1). The two hypotheses then exclude exactly these cases:
- fifth band (`k = 3`): `(p, q) = (1, 1)` and `(2, 0)`;
- sixth band (`k = 4`): `(p, q) = (1, 0)`, `(1, 1)` and `(2, 0)`.

Given `HeightFive`, both hypotheses are consequences of the old gap:
- `remainingBandsExcluded_iff` shows that `RemainingBandsExcluded` is equivalent to
  `LastTwoBandsExcluded`;
- `bandRests_of_lastTwoBandsExcluded` derives both hypotheses from `LastTwoBandsExcluded`,
  with no further assumption.

They concern only the cases not formalized here.

The dossier argues these five cases in the following files, using Vaughan's theorem and exact
C++ censuses:
- `s4/ONE-EXCEPTION.md` (`q = 1`), `s4/ONE-LARGE-REALIZED.md`, `s4/INCOMPARABLE.md` and
  `s4/NESTED-BOTH.md`;
- `s5/S5-ONE-EXCEPTION.md`, `s5/S5-NESTED-AND-ONE.md` and `s5/S5-INCOMPARABLE.md`.

None of this is formalized. The audit gap G1 (§11) lies in the `(2, 0)` cases, inside this
gap.

**Why the sixth band's case `(1, 0)` stays open.** The fifth band's argument for the
exceptional case does not carry over:
- `Exceptional.exists_inside`, and with it `Exceptional.bounds`, is proved only for `k ≤ 3`.
- Even granting them for `k = 4`, the integer facts are consistent at `n = 13`.
  `(b, d, u, v, W, Wt, T) = (4, 5, 8, 9, 16, 44, 25)` satisfies every field of
  `ExceptionalBounds 13 16 b d u v W Wt T`, as checked by an exact integer script.

The fifth band needs `n ≥ 13` for the same reason. For each `8 ≤ n ≤ 12` the `k = 3` facts
have integer solutions, for example `(4, 5, 7, 8, 16, 40, 22)` at `n = 12`. This is why
`FranklTwelve` enters.

### 18.1 Named hypotheses and external inputs

| Hypothesis | Lean statement | Source | Used for |
|---|---|---|---|
| `HeightFive` | `∀ G : Finset (Finset ℕ), ¬ Counterexample 5 G` | Shimizu; Wang, cited by the PR (unchanged from tranche 1) | `n ≥ 8` only (`Counterexample.eight_le_ground`) |
| `FranklTwelve` | `∀ G : Finset (Finset ℕ), UnionClosed G → (∃ A ∈ G, A.Nonempty) → (ground G).card ≤ 12 → ∃ x, G.card ≤ 2 * freq G x` | Vučković–Živković, cited by the PR for `n ≥ 13` | `n ≥ 13` only (`Counterexample.thirteen_le_ground`, applied to `F ∪ {∅}`) |
| `FifthBandRest` | above | the remaining gap | two cases of the fifth band |
| `SixthBandRest` | above | the remaining gap | three cases of the sixth band |

`FranklTwelve` is the usual form of Frankl's conjecture for families whose union has at most
twelve points. The empty set is allowed as a member, and the point may be taken anywhere,
since a point outside the union has frequency 0.

**No merged repository theorem discharges `HeightFive` or `FranklTwelve`.** The command
`git grep -n -i -E "heightfive|height.five|frankltwelve|twelve.element|union.closed|unionclosed|frankl" origin/master -- lean ':!lean/MathProofs/FranklHeightSix*' ':!lean/docs/frankl*'`
prints nothing (`origin/master` = `1847c25b3`). Both stay hypotheses.

| Input (update of §13) | Status after tranche 2 |
|---|---|
| Height-five theorem | Hypothesis `HeightFive`, used only for `n ≥ 8` (unchanged) |
| Vučković–Živković 12-element theorem | Hypothesis `FranklTwelve`, used only for `n ≥ 13`, by the fifth and sixth bands. The fourth band does not use it. |
| Vaughan, three-sets in a union-closed family | Not used. Two weight bounds replace it in the formalized cases: the top weight (`top_weight`, `IsMinimum.cell00_top_weight`) and the trace weight (`Exceptional.trace_weight`, `trace_key`). |
| Exact C++ censuses | Not used. The dossier uses them only in the five open cases. |

No input enters silently. Every theorem that uses an input takes it as an explicit
`HeightFive`, `FranklTwelve`, `FifthBandRest` or `SixthBandRest` argument. The development
contains no `native_decide` and no `decide +kernel` certificate (§18.4).

**Departures from the dossier.** Remarks 6.7, 7.3 and 8.3 of the paper list them; the
main ones are:
- The fourth band needs neither Vučković–Živković nor Vaughan, and holds for `n ≥ 8`.
- In the fifth and sixth bands, the case `(0, 1)` uses the top weight instead of Vaughan.
- The case `(0, 2)` uses one proper-fibre argument for both bands (`BandPair.not_caseD`). It
  bounds `|T00 ∩ A|` relative to `m`, which removes the dossier's Vaughan branch for `m ≤ 8`
  in the sixth band.
- The fifth band's case `(1, 0)` uses the trace weight and `fifth_case_absurd`, instead of
  Vaughan and the arithmetic replays of `s4/ONE-EXCEPTION.md`.

### 18.2 Commits

All lane commits are fast-forward pushes onto `brian/frankl-height-six-near-floor`, starting
from the tranche-1 head `3b25373cd`:
- `93eddb99e` formalizes the fourth band.
- `19040f338` formalizes the fifth band except two cases, and two cases of the sixth band.
- **`4cf89cfb64adcd07263862b06290e1496ee4bcf8`** closes the sixth band's case `q = 2` without
  Vaughan's theorem. This is the **verified Lean head**: §18.3–§18.6 were run on its tree.
- The commit after it adds this section, the updated preprint and the `CONTENTS.md` entry.
  It changes no Lean file.

Master was still `1847c25b3`, an ancestor of the branch, so no merge was needed. The lane
changed no file of the PR's dossier:
`git diff --quiet 3b516ac15 HEAD -- research/dossiers/frankl-height-six-near-floor` exits 0.

### 18.3 Fresh build

The setup is as in §5: the same toolchain, the same Mathlib oleans, an empty output
directory, one module at a time in import order, and `MemoryMax=16G`.

| Module (`lean/MathProofs/…`) | Lines | Exit | Wall time (s) | Max RSS (MiB) |
|---|---:|---:|---:|---:|
| `FranklHeightSix/Basic.lean` | 150 | 0 | 0.7 | 1739 |
| `FranklHeightSix/Small.lean` | 129 | 0 | 0.8 | 1738 |
| `FranklHeightSix/Deletion.lean` | 100 | 0 | 0.7 | 1723 |
| `FranklHeightSix/Height.lean` | 231 | 0 | 0.8 | 1758 |
| `FranklHeightSix/Minimality.lean` | 234 | 0 | 0.9 | 1763 |
| `FranklHeightSix/Staircase.lean` | 231 | 0 | 1.1 | 1756 |
| `FranklHeightSix/LargeClosure.lean` | 171 | 0 | 1.0 | 1742 |
| `FranklHeightSix/CrossBound.lean` | 232 | 0 | 0.9 | 1764 |
| `FranklHeightSix/LowWeight.lean` | 141 | 0 | 1.0 | 1761 |
| `FranklHeightSix/Floor.lean` | 167 | 0 | 1.2 | 1874 |
| `FranklHeightSix/Trim.lean` | 138 | 0 | 1.0 | 1869 |
| `FranklHeightSix/Band/Basic.lean` | 258 | 0 | 1.3 | 1867 |
| `FranklHeightSix/Band/Regular.lean` | 255 | 0 | 1.7 | 1942 |
| `FranklHeightSix/Band/Exceptional.lean` | 828 | 0 | 2.9 | 1976 |
| `FranklHeightSix/ThirdBand/Scalar.lean` | 100 | 0 | 1.7 | 1812 |
| `FranklHeightSix/ThirdBand.lean` | 62 | 0 | 1.2 | 1872 |
| `FranklHeightSix/FourthBand/Scalar.lean` | 182 | 0 | 3.9 | 1843 |
| `FranklHeightSix/FourthBand.lean` | 61 | 0 | 1.1 | 1873 |
| `FranklHeightSix/FifthBand/Scalar.lean` | 128 | 0 | 3.5 | 1807 |
| `FranklHeightSix/FifthBand.lean` | 65 | 0 | 1.2 | 1888 |
| `FranklHeightSix/SixthBand.lean` | 46 | 0 | 1.1 | 1885 |
| `FranklHeightSix/Main.lean` | 146 | 0 | 0.9 | 1856 |
| `FranklHeightSix.lean` (umbrella) | 44 | 0 | 0.7 | 1828 |
| **Total** | **4,099** | | | |

No module printed any message. The script ended with `FRESH_BUILD_STATUS=0`. Tranche 2
generalized the tranche-1 files `ThirdBand/Basic.lean`, `ThirdBand/Regular.lean` and
`ThirdBand/Exceptional.lean` to all bands, as `Band/Basic.lean`, `Band/Regular.lean` and
`Band/Exceptional.lean`, and removed the originals.

### 18.4 Forbidden tokens and layout

```sh
cd lean
grep -rnE '\bsorry\b|\badmit\b|native_decide|^\s*axiom\b|implemented_by|@\[extern|\bunsafe\b|maxHeartbeats|skipKernelTC|decide \+kernel' \
  MathProofs/FranklHeightSix MathProofs/FranklHeightSix.lean
```

The output is empty, and `grep` exits 1 (no match). The scan also found:
- The only `decide` is the plain one at `LowWeight.lean:69`, as in tranche 1.
- The only `set_option` lines are the nine `set_option hygiene false in` lines in
  `Band/Exceptional.lean`, which scope the cell notations.
- No line is longer than 100 characters, and no line has trailing whitespace.

### 18.5 Axioms (verbatim, from the fresh build)

This is the metaprogram of §7, extended with `#print axioms` lines for the new theorems. It
was compiled against the output of §18.3 and exited 0.

```text
modules: 22; theorems: 630; other constants: 88
axioms used (union): [Quot.sound, Classical.choice, propext]
constants with a non-standard axiom: 0 []
'FranklHeightSix.tian_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.floor_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.third_band_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.fourth_band_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.fifth_band_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_bandRests' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.bandRests_of_lastTwoBandsExcluded' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_lastTwoBandsExcluded' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.remainingBandsExcluded_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_remainingBandsExcluded' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.IsMinimum.card_ne_four_mul_add_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.IsMinimum.card_ne_four_mul_add_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.IsMinimum.four_mul_add_six_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.IsMinimum.card_ne_four_mul_add_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.IsMinimum.card_ne_four_mul_add_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.Counterexample.thirteen_le_ground' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.fifth_case_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.BandPair.not_caseD' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.top_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.Exceptional.bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.Exceptional.trace_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.hard_case_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.fourth_case_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.trace_key' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.BandPair.not_caseA' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.BandPair.not_caseB' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.BandPair.not_caseC' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The 22 modules are the 23 files of §18.3 without the umbrella. `Headline`, `HeightFive`,
`FranklTwelve`, `FifthBandRest`, `SixthBandRest`, `RemainingBandsExcluded` and
`LastTwoBandsExcluded` are definitions of propositions, so they have no `#print axioms` line.

### 18.6 `leanchecker` replay

This uses the setup of §8, one run per module. Prefix matching makes the runs for
`ThirdBand`, `FourthBand` and `FifthBand` also re-check their `Scalar` submodules. That is why
those three runs use more memory.

| Module (`MathProofs.FranklHeightSix.…`) | Exit | Wall time (s) | Max RSS (MiB) |
|---|---:|---:|---:|
| `Basic` | 0 | 1.3 | 1445 |
| `Small` | 0 | 1.4 | 1447 |
| `Deletion` | 0 | 1.3 | 1447 |
| `Height` | 0 | 1.4 | 1454 |
| `Minimality` | 0 | 1.4 | 1448 |
| `Staircase` | 0 | 1.5 | 1453 |
| `LargeClosure` | 0 | 1.4 | 1448 |
| `CrossBound` | 0 | 1.4 | 1462 |
| `LowWeight` | 0 | 1.4 | 1473 |
| `Floor` | 0 | 1.5 | 1561 |
| `Trim` | 0 | 1.4 | 1553 |
| `Band.Basic` | 0 | 1.5 | 1555 |
| `Band.Regular` | 0 | 2.0 | 1561 |
| `Band.Exceptional` | 0 | 1.9 | 1558 |
| `ThirdBand.Scalar` | 0 | 1.5 | 1464 |
| `ThirdBand` | 0 | 2.2 | 2361 |
| `FourthBand.Scalar` | 0 | 1.7 | 1465 |
| `FourthBand` | 0 | 2.3 | 2427 |
| `FifthBand.Scalar` | 0 | 1.7 | 1470 |
| `FifthBand` | 0 | 2.4 | 2407 |
| `SixthBand` | 0 | 1.6 | 1562 |
| `Main` | 0 | 1.4 | 1561 |

No run printed any output. The script ended with `LEANCHECKER_STATUS=0`.

### 18.7 CI

`lean/Mathproofs.lean` still imports `MathProofs.FranklHeightSix` (line 58). The umbrella
reaches all 22 modules: the metaprogram of §18.5 imports only the umbrella and found all 22.
Every CI run is "Lean Action CI".

| Head | Run (push) | Run (pull_request) | Result |
|---|---|---|---|
| `3b25373cd` (tranche-1 head) | 48600625403 | 48600634412 | success, success |
| `93eddb99e` (fourth band) | 48615261809 | 48615276802 | success, success |
| `19040f338` (fifth band, sixth band in part) | 48622311302 | 48622325706 | success, success |
| `4cf89cfb6` (verified Lean head) | 48624403473 | 48624414687 | success, success |

At `4cf89cfb6` the PR was open, still a draft, `MERGEABLE`, and had no comments or reviews. The
PR was not merged, not taken out of draft, and not commented on.

### 18.8 Paper

**Title.** *Minimum height-six Frankl counterexamples: four size bands and a reduction of the
last two* (draft, 10 December 2026). It is in the same folder, and its `CONTENTS.md` entry and
`README.md` are updated.

**What it claims.** Exactly what Lean proves. Its status table (Table 1) lists:
- the bounds `|F| ≥ 4n − 2`, `4n + 2`, `4n + 4`, `4n + 6` and `4n + 8`, each with its
  hypotheses;
- the reduction of the headline to the five remaining cases;
- the headline itself, as stated in Lean and **not proved**.

The paper names the Lean declaration of every step. A script extracted the 144 distinct
`\lean{…}` names in `paper.tex` and compared them with a dump of every constant the 22
modules define, including private ones, allowing a namespace prefix. The result:
- 127 names match a constant of the development.
- 14 names are not declarations: the axiom names, the toolchain commands, the scanned tokens
  and two commit hashes.
- 3 names have no match, as expected. `proper_fiber_cap` is the dossier's theorem in
  `s4/DeficitTwo.lean` and is cited as such. `W` and `Wt` are parameters of
  `ExceptionalBounds`, cited to explain the notation.

An independent read-only review compared every statement in the band sections, the abstract
and Table 1 with its cited declarations, and rechecked the arithmetic and both witnesses. It
found no false step. It reported three overstatements, which were corrected before the PDF
was built:
- the bounds `(d − 1)² ≤ …` now carry the condition `d ≥ 1`, which Lean's truncated
  subtraction makes automatic;
- Proposition 6.15 is stated as an existence claim, like `Exceptional.bounds`;
- the relation to `RemainingBandsExcluded` is stated under `HeightFive`, as
  `remainingBandsExcluded_iff` is.

**Contents.**
- §3–§5 are as in tranche 1, with `FranklTwelve` added (Lemma 3.1) and the top weight added
  (Lemma 4.6).
- The band setting is §6: the cells, the regular cases (A)–(D) and the exceptional case.
- The bands `t = 2n + 1` to `2n + 4` are §7–§10.
- The reduction to `FifthBandRest` and `SixthBandRest` is §11.
- The verification record is §12. §12.2 lists what is not machine-checked.
- The PR's other material, including the audit gap G1, is §13. Scope is §14.

**Build.** The command of §15, with Tectonic 0.17.0, offline and with its cached bundle. The
build exits 0, and two builds are byte-identical.

**Log.** There are 0 overfull boxes and 0 undefined references. There are 4 underfull lines,
all in paragraphs set around long monospace Lean names.

**PDF.**
- 17 pages, US letter, PDF 1.5, 162,108 bytes, not encrypted.
- `pdffonts` lists 19 fonts, all embedded (Latin Modern and `MSBM10`).
- The source is ASCII only: `LC_ALL=C grep -P '[^\x00-\x7F]' paper.tex` finds nothing.

**Visual check.** All 17 pages were rendered and inspected. There is no clipping,
overlap, missing glyph or blank page.

**Digests (sha256).**

```text
e1a796cdebf0ba713cd80dc546ad4cb3ca359347e8320bb2928bd61903a38096  paper.pdf
61302596033480ab3cabb829ecf812055aa3a5624ce57ab7d6d3442b8f2d5214  paper.tex
e3934b9a84602e86eb8792a14aaf8d27cd40f19fa2ae201bebe31e1889161bdc  README.md
```

### 18.9 Files (sha256)

**The Lean development, at the verified Lean head `4cf89cfb6`:**

```text
76d7e1fc479755b2251adb7a1d8f7ae344fbca3dbe698d6831c11047e968d1e8  lean/MathProofs/FranklHeightSix.lean
d27a2f8b93972c7ba71dfad2c33558d727048c438fb2bd8203c95b072a824983  lean/MathProofs/FranklHeightSix/Band/Basic.lean
fda4c0a9e07944a47292e18efc0012661fda995be983fa6f778b66d29a862cd1  lean/MathProofs/FranklHeightSix/Band/Exceptional.lean
d31b41f83f4f4d3f0f19e996d19a2817da60a8d685e9b70203a715168d8a70fa  lean/MathProofs/FranklHeightSix/Band/Regular.lean
ae1b293014165ac1bf1405e2d1f91e472c6e3dbb192f42598bd20a2613aa52c4  lean/MathProofs/FranklHeightSix/Basic.lean
780179a09aa32eabdfd7599a50025618c89bbdd875b3dc62802f06551c228001  lean/MathProofs/FranklHeightSix/CrossBound.lean
6c84dfdd648cbd832eb64f0fd0e6bb071fd5aa85ecc920722eb7754ba222cd8b  lean/MathProofs/FranklHeightSix/Deletion.lean
474d660429e01b4a0ae9daaf48b0601e161dd2699c17bd47c172693b7ed90c8a  lean/MathProofs/FranklHeightSix/FifthBand.lean
7e8c64dbeb3f68a4ea53ea171907eb33a405f5adcf579def4d0aa4bfd563db78  lean/MathProofs/FranklHeightSix/FifthBand/Scalar.lean
36a7728bdc411103dd10d548fc79314b9866f9dac04cbf8c4e4b6e51afb80208  lean/MathProofs/FranklHeightSix/Floor.lean
4c300012e4fff9ca534e1ecb93c0cbfbbd2a4a85a66ef6d1995accf1bba8fce3  lean/MathProofs/FranklHeightSix/FourthBand.lean
7d3c3d762c7a6b4da43ca93675168b3ecde2c8356488abf9b23b70c8272a8933  lean/MathProofs/FranklHeightSix/FourthBand/Scalar.lean
51934f694a93c32ed0a116f536efe955b9a5a44709280edf0fe3704ad4d626c4  lean/MathProofs/FranklHeightSix/Height.lean
55c00fbe8b7292b2e7f5a58e5bc7f3f83ae5bc240aee56905217426fea4a51f8  lean/MathProofs/FranklHeightSix/LargeClosure.lean
c2dc761e497524414a18a2362c75ae1fac6f1fbbd6853d069b3f94ed3aa6bb92  lean/MathProofs/FranklHeightSix/LowWeight.lean
ae189c8e3f6e571959b2970436c140f5fc733c3ca3ea57345bad232262b02a1e  lean/MathProofs/FranklHeightSix/Main.lean
94361b458c59c4fa5477aa7327d6f77c40925d9225e4e4fc6f79a357b1e8e920  lean/MathProofs/FranklHeightSix/Minimality.lean
d0b86efb3bdbb45e6ae453e36701aa8864e639bb3e5fdb005f26687b21344f6f  lean/MathProofs/FranklHeightSix/SixthBand.lean
4cbef41bad060dd0a6d20e7b45a8968c3dc14c47fc6d7fdd567e5a04470c2bbd  lean/MathProofs/FranklHeightSix/Small.lean
d851747fd9442ebba612e7dc23ae9b58000640e5efd160888f464e1befb2a6f1  lean/MathProofs/FranklHeightSix/Staircase.lean
bb32c63a9d235c453b4f944ac88456e8e12a4318503a167e2a4bf22fbfbbaf6b  lean/MathProofs/FranklHeightSix/ThirdBand.lean
21a5255031df1ff7a9a8f9823191427e594971eeca2731bb486d9106154d1a29  lean/MathProofs/FranklHeightSix/ThirdBand/Scalar.lean
c20f463c4f573bae6b0f6bb807c604560b27d2f0d465d096047102a8a3c424ed  lean/MathProofs/FranklHeightSix/Trim.lean
```

**The scope document, at the receipt commit.** It differs from `4cf89cfb6` by one corrected
row: `BandPair` does not require `x` to be critical, and `CriticalPair` adds that.

```text
57153da392500d3a1dae716d0bf7e8a9febd4e9781372df336cbce766c68b9af  lean/docs/frankl-height-six-near-floor.md
```

### 18.10 Bar

| Bar item | Result |
|---|---|
| `Headline` proved, modulo only hypotheses the PR itself carries, explicitly named | **Not met.** It is proved from `HeightFive` and `FranklTwelve`, both carried by the PR and named, and from `FifthBandRest` and `SixthBandRest`, which the PR does not carry: they are the gap. |
| Fresh build | 23 of 23 files exit 0, with warnings as errors and no messages (§18.3) |
| No `sorry`, `admit` or `native_decide` | None (§18.4) |
| `#print axioms`: standard only | Yes. 630 theorems and 88 other constants use only `propext`, `Classical.choice` and `Quot.sound` (§18.5). |
| `leanchecker` replay | 22 of 22 modules exit 0 (§18.6) |
| Paper PDF present, claiming exactly what Lean proves | Yes. 17 pages, sha256 `e1a796cd…` (§18.8) |
| CI | Success on every tranche-2 head, push and pull request (§18.7) |

**What a PASS still needs.** The five cases of `FifthBandRest` and `SixthBandRest`. The
dossier argues them with Vaughan's theorem and exact censuses over ranges up to `n = 1023`.
Formalizing them would need two things:
- Vaughan's theorem, either as a further named hypothesis stated exactly, or proved.
- The censuses as kernel-checked certificates.

G1 (§11) must be fixed in the dossier text first. The sixth band's case `(1, 0)` also needs
structure beyond the exceptional-case facts used here, because those facts are consistent
at `n = 13`.

## 19. Tranche 3: Vaughan's theorem and the sixth band's case (1, 0) (math-formalize2-138)

**Verdict: PARTIAL (headline).** `FranklHeightSix.Headline` (`|F| ≥ 4n + 10`) is still not
proved. Tranche 3 adds Vaughan's three-sets theorem as a third named published input,
`VaughanThree`, and uses it to close the sixth band's case `(p, q) = (1, 0)`. The gap shrinks
from five cases to four. With standard axioms only, Lean now also proves:
- **`HeightFive → FranklTwelve → VaughanThree → BandRest 3 → BandRest 4 → Headline`**
  (`headline_of_bandRest`).
- **`|F| ≠ 4n + 8` when `n ≥ 13`, no point lies in three three-element members, and every
  critical pair has `N11 + N00 ≤ 2n`** (`IsMinimum.card_ne_four_mul_add_eight_of_triples`).
  This is the band `t = 2n + 4` (`s5/`) except two cases.
- **`FifthBandRest ↔ BandRest 3`** (`fifthBandRest_iff`) and **`SixthBandRest → BandRest 4`**
  (`bandRest_four_of_sixthBandRest`). So the new gap is never stronger than the tranche-2 gap.

Every tranche-2 theorem is kept with its statement unchanged, including
`headline_of_bandRests`, which does not use Vaughan's theorem. A metaprogram checked this
mechanically. It dumped the elaborated type of every constant of the development, and the body
of every definition, from two builds: a fresh build of the tranche-2 tree `deffb2b9d` (23 of
23 files exit 0) and the build of §19.3. All 303 tranche-2 constants, 9 of them private, are
present with identical types and bodies, and 23 constants are new.

**Exact remaining gap: `BandRest 3` and `BandRest 4`** (`Main.lean`), verbatim:

```lean
def BandRest (k : ℕ) : Prop :=
  ∀ F : Finset (Finset ℕ), IsMinimum 6 F → ∀ x y, CriticalPair F x y k →
    (F.filter (fun A => x ∈ A ∧ y ∈ A)).card + (F.filter (fun A => x ∉ A ∧ y ∉ A)).card ≤
      2 * (ground F).card
```

For a critical pair, `N11 + N00 = 2n − 2 + 2p + q`, and `p + q ≤ 2` in these bands. So
`BandRest 3` and `BandRest 4` exclude exactly the cases `(p, q) = (1, 1)` and `(2, 0)` of the
fifth and sixth bands. The dossier argues them in these files:
- `s4/ONE-EXCEPTION.md` and `s5/S5-ONE-EXCEPTION.md`, for `(1, 1)`;
- `s4/ONE-LARGE-REALIZED.md`, `s4/INCOMPARABLE.md`, `s4/NESTED-BOTH.md`,
  `s5/S5-NESTED-AND-ONE.md` and `s5/S5-INCOMPARABLE.md`, for `(2, 0)`.

These arguments also use exact censuses. None of this is formalized. The audit gap G1 (§11)
still lies inside the gap, in the `(2, 0)` cases.

**The new input, verbatim** (`Basic.lean`):

```lean
def VaughanThree : Prop :=
  ∀ G : Finset (Finset ℕ), UnionClosed G → ∀ a : ℕ, ∀ A ∈ G, ∀ B ∈ G, ∀ C ∈ G,
    A ≠ B → A ≠ C → B ≠ C → A.card = 3 → B.card = 3 → C.card = 3 → a ∈ A → a ∈ B → a ∈ C →
      ∃ x, G.card ≤ 2 * freq G x
```

**Source.** Pulaj, *Characterizing 3-sets in union-closed families* (arXiv:1903.02317), states
as its Theorem 7: "(Vaughan 2004). Any UC family that contains three 3-sets with a common
element satisfies Frankl's conjecture." Pulaj's bibliography gives the source as T. P. Vaughan,
*Three-sets in a union-closed family*, J. Combin. Math. Combin. Comput. 49 (2004), 73–84. In
Pulaj's statement of Frankl's conjecture, every nonempty union-closed family `F ≠ {∅}` has an
element in at least half of its sets. `VaughanThree` is that statement for families of finite
sets of naturals:
- the three members make the family nonempty and different from `{∅}`;
- the conclusion allows any point, which is harmless: a point in half of the members of a
  nonempty family lies in its union.

The JCMCC paper itself was not consulted; §11 records that audit 2 checked its abstract. This
precise statement settles the citation part of G2 (§11). The dossier uses the theorem through
the paraphrase "limits each point to at most two triples" (`s4/ONE-EXCEPTION.md:9`), after
adjoining the empty set. `Counterexample.card_triples_le_two` derives exactly that.

**How the case `(1, 0)` of the sixth band closes.**
1. `Counterexample.insert_empty`: adjoining `∅` to a counterexample keeps it union-closed,
   keeps its universe, and leaves no point in half of the members.
   `Counterexample.card_triples_le_two` then applies `VaughanThree` to `F ∪ {∅}`: every point
   lies in at most two three-element members of `F`.
2. `top_weight_of_triples` (`Vaughan.lean`): a nonempty union-closed family of sets of at least
   three points, with sparse triples, has total size `W` with `12|G| + |⋃G| ≤ 3W + 12`. This is
   the dossier's `E ≥ D − 4 + ⌈m/3⌉`. For `F00`, `IsMinimum.cell00_triple_weight_four` gives
   `W_t ≥ 4N00 − 2` once `N00 ≥ 2`.
3. In the case `(1, 0)` of the sixth band `N00 = n`, so `W_t ≥ 4n − 2 > 3n + 4 ≥ 2R + b`, with
   `R = n + 3`. `Exceptional.exists_inside_of_weight`, a generalization of tranche 2's
   `exists_inside`, then gives a member of `F10` inside `E`. `Exceptional.bounds_of_inside`
   gives the integer facts `ExceptionalBounds`.
4. `sixth_case_absurd` (`SixthBand/Scalar.lean`) shows that these facts are inconsistent for
   `n ≥ 13` together with `4n ≤ W_t + 2`. The tranche-2 witness
   `(b, d, u, v, W, Wt, T) = (4, 5, 8, 9, 16, 44, 25)` at `n = 13` (§18) has
   `W_t = 44 < 50 = 4 · 13 − 2`, so the new bound excludes it.
5. `BandPair.sixth_one_absurd` assembles the case. The subcase `|U \ E| ≤ 2` is `not_caseC`
   with `c = 2`, as in the other bands.

The fifth band's case `(1, 0)` still uses the trace weight, not Vaughan's theorem.

### 19.1 Named hypotheses and external inputs

| Hypothesis | Source | Used for |
|---|---|---|
| `HeightFive` | Shimizu; Wang, cited by the PR (unchanged) | `n ≥ 8` only (`Counterexample.eight_le_ground`) |
| `FranklTwelve` | Vučković–Živković, cited by the PR (unchanged) | `n ≥ 13` only (`Counterexample.thirteen_le_ground`) |
| `VaughanThree` | Vaughan 2004, in the form of Pulaj's Theorem 7; cited by the PR (`s4/ONE-EXCEPTION.md:9`, `s5/S5-ONE-EXCEPTION.md:77`) | only through `Counterexample.card_triples_le_two`, and only in the sixth band's case `(1, 0)` |
| `BandRest 3` | the remaining gap | cases `(1, 1)` and `(2, 0)` of the fifth band |
| `BandRest 4` | the remaining gap | cases `(1, 1)` and `(2, 0)` of the sixth band |

**No merged repository theorem discharges `HeightFive`, `FranklTwelve` or `VaughanThree`.**
The command

```sh
git grep -n -i -E "heightfive|height.five|frankltwelve|twelve.element|union.closed|unionclosed|frankl|vaughan" \
  origin/master -- lean ':!lean/MathProofs/FranklHeightSix*' ':!lean/docs/frankl*'
```

prints nothing and exits 1 (`origin/master` = `1847c25b3`). All three stay hypotheses.

| Input (update of §18.1) | Status after tranche 3 |
|---|---|
| Height-five theorem | Hypothesis `HeightFive`, used only for `n ≥ 8` (unchanged) |
| Vučković–Živković 12-element theorem | Hypothesis `FranklTwelve`, used only for `n ≥ 13` (unchanged) |
| Vaughan, three-sets in a union-closed family | Hypothesis `VaughanThree`, used only in the sixth band's case `(1, 0)`. Every other formalized case still replaces it as in §18.1. |
| Exact C++ censuses | Not used. The dossier uses them only in the four open cases. |

No input enters silently. Every theorem that uses an input takes it as an explicit argument.
The development contains no `native_decide` and no `decide +kernel` certificate (§19.4).

### 19.2 Commits

All lane commits are fast-forward pushes onto `brian/frankl-height-six-near-floor`, from the
tranche-2 head `deffb2b9d`:
- **`a88a70c5506b20bc556963e9ee70fb5475f72f7d`** adds `VaughanThree`, `Vaughan.lean` and
  `SixthBand/Scalar.lean`, and closes the sixth band's case `(1, 0)`. It changes 8 Lean files,
  with 474 insertions and 80 deletions.
- **`3c54fcf84e3e0dbfacb7665dd5b7507e4a02d40c`** corrects docstrings that the independent review
  of §19.8 found stale or wrong: the umbrella's module list, where the PR cites Vaughan's
  theorem, and the condition under which `top_weight_of_triples` improves on `top_weight`
  (`3|G| > 2m + 3`). It changes only comments, in 4 Lean files, with 19 insertions and 13
  deletions. This is the **verified Lean head**: §19.3–§19.6 were run on its tree.
- The commit after it adds this section, the updated preprint, its `README.md`, the scope
  document and the `CONTENTS.md` entry. It changes no Lean file.

The checks of §19.3–§19.6 were first run on `a88a70c55`, with the same outcome: 25 of 25
files and 24 of 24 modules exited 0, and the axiom output of §19.5 was identical.

Master was still `1847c25b3`, an ancestor of the branch, so no merge was needed. The lane
changed no file of the PR's dossier:
`git diff --quiet 3b516ac15 HEAD -- research/dossiers/frankl-height-six-near-floor` exits 0.

### 19.3 Fresh build

The setup is as in §5 and §18.3: the same toolchain, the same Mathlib oleans, an empty output
directory, one module at a time in import order, warnings as errors, and `MemoryMax=16G`.

| Module (`lean/MathProofs/…`) | Lines | Exit | Wall time (s) | Max RSS (MiB) |
|---|---:|---:|---:|---:|
| `FranklHeightSix/Basic.lean` | 160 | 0 | 0.6 | 1737 |
| `FranklHeightSix/Small.lean` | 158 | 0 | 0.7 | 1734 |
| `FranklHeightSix/Deletion.lean` | 100 | 0 | 0.7 | 1721 |
| `FranklHeightSix/Height.lean` | 231 | 0 | 0.7 | 1754 |
| `FranklHeightSix/Minimality.lean` | 234 | 0 | 0.7 | 1760 |
| `FranklHeightSix/Staircase.lean` | 231 | 0 | 1.0 | 1763 |
| `FranklHeightSix/LargeClosure.lean` | 171 | 0 | 0.8 | 1738 |
| `FranklHeightSix/CrossBound.lean` | 232 | 0 | 0.7 | 1756 |
| `FranklHeightSix/LowWeight.lean` | 141 | 0 | 0.9 | 1765 |
| `FranklHeightSix/Floor.lean` | 167 | 0 | 1.0 | 1879 |
| `FranklHeightSix/Vaughan.lean` | 63 | 0 | 0.7 | 1849 |
| `FranklHeightSix/Trim.lean` | 138 | 0 | 0.9 | 1864 |
| `FranklHeightSix/Band/Basic.lean` | 300 | 0 | 1.0 | 1878 |
| `FranklHeightSix/Band/Regular.lean` | 255 | 0 | 1.4 | 1934 |
| `FranklHeightSix/Band/Exceptional.lean` | 847 | 0 | 2.2 | 1986 |
| `FranklHeightSix/ThirdBand/Scalar.lean` | 100 | 0 | 1.3 | 1797 |
| `FranklHeightSix/ThirdBand.lean` | 62 | 0 | 0.9 | 1867 |
| `FranklHeightSix/FourthBand/Scalar.lean` | 182 | 0 | 2.8 | 1835 |
| `FranklHeightSix/FourthBand.lean` | 61 | 0 | 0.9 | 1869 |
| `FranklHeightSix/FifthBand/Scalar.lean` | 128 | 0 | 2.7 | 1808 |
| `FranklHeightSix/FifthBand.lean` | 65 | 0 | 1.0 | 1885 |
| `FranklHeightSix/SixthBand/Scalar.lean` | 119 | 0 | 5.3 | 1812 |
| `FranklHeightSix/SixthBand.lean` | 118 | 0 | 1.1 | 1900 |
| `FranklHeightSix/Main.lean` | 187 | 0 | 0.7 | 1857 |
| `FranklHeightSix.lean` (umbrella) | 49 | 0 | 0.5 | 1829 |
| **Total** | **4,499** | | | |

No module printed any message. The script ended with `FRESH_BUILD_STATUS=0`. The new files
are `Vaughan.lean` and `SixthBand/Scalar.lean`.

### 19.4 Forbidden tokens and layout

The command of §18.4 again prints nothing and exits 1 (no match). The scan also found:
- The only `decide` is still the plain one at `LowWeight.lean:69`.
- The only `set_option` lines are still the nine `set_option hygiene false in` lines in
  `Band/Exceptional.lean`.
- No line is longer than 100 characters, and no line has trailing whitespace.

### 19.5 Axioms (verbatim, from the fresh build)

This is the metaprogram of §18.5, with `#print axioms` lines added for the new theorems. It
was compiled against the output of §19.3 and exited 0.

```text
modules: 24; theorems: 694; other constants: 90
axioms used (union): [Quot.sound, Classical.choice, propext]
constants with a non-standard axiom: 0 []
'FranklHeightSix.tian_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.floor_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.third_band_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.fourth_band_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.fifth_band_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_bandRests' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.bandRests_of_lastTwoBandsExcluded' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_lastTwoBandsExcluded' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.remainingBandsExcluded_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_remainingBandsExcluded' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.IsMinimum.card_ne_four_mul_add_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.IsMinimum.card_ne_four_mul_add_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.IsMinimum.four_mul_add_six_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.IsMinimum.card_ne_four_mul_add_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.IsMinimum.card_ne_four_mul_add_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.Counterexample.thirteen_le_ground' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.fifth_case_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.BandPair.not_caseD' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.top_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.Exceptional.bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.Exceptional.trace_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.hard_case_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.fourth_case_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.trace_key' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.BandPair.not_caseA' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.BandPair.not_caseB' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.BandPair.not_caseC' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_bandRest' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.bandRest_four_of_sixthBandRest' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.fifthBandRest_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.IsMinimum.card_ne_four_mul_add_eight_of_triples' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FranklHeightSix.BandPair.sixth_one_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.BandPair.sixth_stair_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.sixth_case_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.top_weight_of_triples' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.four_le_card_ground' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.Counterexample.card_triples_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.Counterexample.insert_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.IsMinimum.cell00_triple_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.IsMinimum.cell00_triple_weight_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.CriticalPair.avoid_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.Exceptional.bounds_of_inside' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.Exceptional.exists_inside_of_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
FranklHeightSix.headline_of_bandRest : FranklHeightSix.HeightFive →
  FranklHeightSix.FranklTwelve →
    FranklHeightSix.VaughanThree → FranklHeightSix.BandRest 3 → FranklHeightSix.BandRest 4 → FranklHeightSix.Headline
def FranklHeightSix.VaughanThree : Prop :=
∀ (G : Finset (Finset ℕ)),
  FranklHeightSix.UnionClosed G →
    ∀ (a : ℕ),
      ∀ A ∈ G,
        ∀ B ∈ G,
          ∀ C ∈ G,
            A ≠ B →
              A ≠ C →
                B ≠ C →
                  A.card = 3 →
                    B.card = 3 → C.card = 3 → a ∈ A → a ∈ B → a ∈ C → ∃ x, G.card ≤ 2 * FranklHeightSix.freq G x
def FranklHeightSix.BandRest : ℕ → Prop :=
fun k =>
  ∀ (F : Finset (Finset ℕ)),
    FranklHeightSix.IsMinimum 6 F →
      ∀ (x y : ℕ),
        FranklHeightSix.CriticalPair F x y k →
          {A ∈ F | x ∈ A ∧ y ∈ A}.card + {A ∈ F | x ∉ A ∧ y ∉ A}.card ≤ 2 * (FranklHeightSix.ground F).card
```

The 24 modules are the 25 files of §19.3 without the umbrella. `VaughanThree` and `BandRest`
are definitions of propositions, so they have no `#print axioms` line.

### 19.6 `leanchecker` replay

This uses the setup of §8 and §18.6, one run per module.

| Module (`MathProofs.FranklHeightSix.…`) | Exit | Wall time (s) | Max RSS (MiB) |
|---|---:|---:|---:|
| `Basic` | 0 | 1.0 | 1445 |
| `Small` | 0 | 1.1 | 1447 |
| `Deletion` | 0 | 1.1 | 1447 |
| `Height` | 0 | 1.1 | 1454 |
| `Minimality` | 0 | 1.1 | 1448 |
| `Staircase` | 0 | 1.2 | 1453 |
| `LargeClosure` | 0 | 1.0 | 1449 |
| `CrossBound` | 0 | 1.1 | 1462 |
| `LowWeight` | 0 | 1.1 | 1473 |
| `Floor` | 0 | 1.1 | 1561 |
| `Vaughan` | 0 | 1.1 | 1555 |
| `Trim` | 0 | 1.1 | 1553 |
| `Band.Basic` | 0 | 1.2 | 1556 |
| `Band.Regular` | 0 | 1.5 | 1559 |
| `Band.Exceptional` | 0 | 1.5 | 1557 |
| `ThirdBand.Scalar` | 0 | 1.2 | 1464 |
| `ThirdBand` | 0 | 1.6 | 2213 |
| `FourthBand.Scalar` | 0 | 1.3 | 1463 |
| `FourthBand` | 0 | 1.8 | 2376 |
| `FifthBand.Scalar` | 0 | 1.3 | 1468 |
| `FifthBand` | 0 | 1.8 | 2451 |
| `SixthBand.Scalar` | 0 | 1.3 | 1468 |
| `SixthBand` | 0 | 1.9 | 2598 |
| `Main` | 0 | 1.1 | 1562 |

No run printed any output. The script ended with `LEANCHECKER_STATUS=0`.

### 19.7 CI

`lean/Mathproofs.lean` still imports `MathProofs.FranklHeightSix`. The umbrella reaches all
24 modules: the metaprogram of §19.5 imports only the umbrella and found all 24. Every CI run
is "Lean Action CI".

| Head | Run (push) | Run (pull_request) | Result |
|---|---|---|---|
| `deffb2b9d` (tranche-2 head) | 48630370756 | 48630380437 | success, success |
| `a88a70c55` (Vaughan increment) | 48639012089 | 48639023757 | success, success |
| `3c54fcf84` (verified Lean head) | 48645306618 | 48645324178 | success, success |

At `3c54fcf84` the PR was open, still a draft, `MERGEABLE` and `CLEAN`, and had no comments
or reviews. The PR was not merged, not taken out of draft, and not commented on.

### 19.8 Paper

**Title.** *Minimum height-six Frankl counterexamples: four size bands and a reduction of the
last two* (draft, 10 December 2026), unchanged. It is in the same folder, and its `CONTENTS.md`
entry and `README.md` are updated.

**What changed.**
- §2 adds `VaughanThree`, quoted from Pulaj's Theorem 7, and the references add Pulaj's
  paper. The paper says that Vaughan's paper itself was not consulted.
- Lemma 3.1 adds `card_triples_le_two`. Lemma 4.7 (`top_weight_of_triples`,
  `four_le_card_ground`) is new. Lemma 6.5 adds the triple-weight bounds.
- Lemma 6.10 gives the member `X0` of `F10` inside `E` whenever `W_t > 2R + b`, and
  Proposition 6.15 takes `X0` as given (`exists_inside_of_weight`, `bounds_of_inside`).
- §10 closes the sixth band's case `(1, 0)` (Theorems 10.1 and 10.2). §11 adds the reduction
  to `BandRest 3` and `BandRest 4` (Theorem 11.1) and keeps Proposition 11.2.
- The abstract, Table 1, §12, §13 and §14 describe the new gap.

**What it claims.** Exactly what Lean proves. Its status table (Table 1) lists:
- the bounds `|F| ≥ 4n − 2`, `4n + 2`, `4n + 4`, `4n + 6` and `4n + 8`, each with its
  hypotheses;
- Theorem 10.2, `|F| ≠ 4n + 8` for `n ≥ 13` given sparse triples and `N11 + N00 ≤ 2n`;
- the reduction of the headline to the four remaining cases with Vaughan's theorem
  (Theorem 11.1), and to the five cases without it (Proposition 11.2);
- the headline itself, as stated in Lean and **not proved**.

**Name check.** As in §18.8, a script (`namecheck.py`) extracted the 164 distinct `\lean{…}`
names in the final `paper.tex` and compared them with a dump of the 326 constants the 24
modules define, including private ones, allowing a namespace prefix:
- 147 names match a constant of the development.
- 14 names are not declarations: the axiom names, the toolchain commands, the scanned tokens,
  the Mathlib commit and the Lean commit.
- 3 names have no match, as expected. `proper_fiber_cap` is the dossier's theorem in
  `s4/DeficitTwo.lean`, and `W` and `Wt` are parameters of `ExceptionalBounds`.

**Independent review.** A read-only reviewer compared the changed passages with the Lean at
`a88a70c55`, recomputed each case of Theorem 10.1, and checked the quotation against Pulaj's
paper (arXiv v1, p. 6) and its statement of Frankl's conjecture. It reported that a brute force
over `13 ≤ n ≤ 40` finds no solution of the facts of Theorem 10.1 with `W_t ≥ 4n − 2`, and
without that bound solutions only at `n = 13`. It found one false sentence, one overclaim, one
gap, two stale passages and four nits. All were corrected before the PDF was built:
- **False:** the earlier hypothesis `RemainingBandsExcluded` does not imply `FranklTwelve` or
  `VaughanThree`. The end of §11 now says that it implies the case hypotheses, and that the old
  reduction needed neither theorem.
- **Overclaim:** the last three statements of Lemma 3.1 are stated over `ℕ`, not over any type
  (§3).
- **Gap:** §12.2 now also lists `FifthBandRest` and `SixthBandRest`.
- **Stale:** §12.1 cites this receipt, which this section now completes. §14 adds that the
  second statement of Theorem 10.2, and so Theorem 11.1, needs the bound on three-element
  members.
- **Nits:** "the first two bounds" of Lemma 6.5 in §1; the excess notation after Lemma 4.7;
  "on paper and with exact computer checks" in the abstract and Table 1; the proof of
  Proposition 11.2 cites the first statement of Theorem 10.2.

The reviewer also found three docstring errors in the Lean, corrected in `3c54fcf84` (§19.2).
The false sentence also had a counterpart in `CONTENTS.md`, corrected too, and two looser
sentences in `README.md` and the scope document were made exact.

**Contents.**
- §2–§5 are as in tranche 2, with `VaughanThree` (§2) and Lemma 4.7 added and Lemma 3.1
  extended.
- The band setting is §6, with Lemmas 6.5 and 6.10 and Proposition 6.15 as above.
- The bands `t = 2n + 1` to `2n + 4` are §7–§10.
- The reductions are §11. The verification record is §12, and §12.2 lists what is not
  machine-checked.
- The PR's other material, including the audit gap G1, is §13. Scope is §14.

**Build.** The command of §15, with Tectonic 0.17.0, offline and with its cached bundle. The
build exits 0, and two builds are byte-identical. Table 1 grew by two rows; its placement is
now `[!ht]`, which keeps it on page 2 as in tranche 2 instead of after the references.

**Log.** There are 0 overfull boxes and 0 undefined references. There are 4 underfull lines,
all in paragraphs set around long monospace Lean names.

**PDF.**
- 19 pages, US letter, PDF 1.5, 174,580 bytes, not encrypted.
- `pdffonts` lists 19 fonts, all embedded (Latin Modern and `MSBM10`).
- The source is ASCII only: `LC_ALL=C grep -P '[^\x00-\x7F]' paper.tex` finds nothing.

**Visual check.** All 19 pages were rendered and inspected. There is no clipping, overlap,
missing glyph or blank page.

**Digests (sha256).**

```text
ba845330abcbb19e9c729992269960295aa8e5466e99bf2084c90223a6dcca52  paper.pdf
4ec29c3fc51492483fd96a1ef5ce6bf62d78efe10ebec7c125927b4f7820a0cf  paper.tex
cc4b0ec5604bf48d93ee5c9db695ccda904803e79797d79fed48f188a077ce27  README.md
```

### 19.9 Files (sha256)

**The Lean development, at the verified Lean head `3c54fcf84`.** Files new or changed in
tranche 3 (`git diff --name-only deffb2b9d 3c54fcf84`) are marked with `*`.

```text
889c1f83ba7025164ec845ed2fa3903de63b053a168a887c098512f41bfc1e8b  lean/MathProofs/FranklHeightSix/Band/Basic.lean  *
f33114e56a96acc03123b74f9e14cf887acbd5b77898f8a68c6cbb83bc5b9b3a  lean/MathProofs/FranklHeightSix/Band/Exceptional.lean  *
d31b41f83f4f4d3f0f19e996d19a2817da60a8d685e9b70203a715168d8a70fa  lean/MathProofs/FranklHeightSix/Band/Regular.lean
d82e76f5dae47337757c6e42fc33e79c5647bfce4acd9e458190d5c3179db0be  lean/MathProofs/FranklHeightSix/Basic.lean  *
780179a09aa32eabdfd7599a50025618c89bbdd875b3dc62802f06551c228001  lean/MathProofs/FranklHeightSix/CrossBound.lean
6c84dfdd648cbd832eb64f0fd0e6bb071fd5aa85ecc920722eb7754ba222cd8b  lean/MathProofs/FranklHeightSix/Deletion.lean
474d660429e01b4a0ae9daaf48b0601e161dd2699c17bd47c172693b7ed90c8a  lean/MathProofs/FranklHeightSix/FifthBand.lean
7e8c64dbeb3f68a4ea53ea171907eb33a405f5adcf579def4d0aa4bfd563db78  lean/MathProofs/FranklHeightSix/FifthBand/Scalar.lean
36a7728bdc411103dd10d548fc79314b9866f9dac04cbf8c4e4b6e51afb80208  lean/MathProofs/FranklHeightSix/Floor.lean
4c300012e4fff9ca534e1ecb93c0cbfbbd2a4a85a66ef6d1995accf1bba8fce3  lean/MathProofs/FranklHeightSix/FourthBand.lean
7d3c3d762c7a6b4da43ca93675168b3ecde2c8356488abf9b23b70c8272a8933  lean/MathProofs/FranklHeightSix/FourthBand/Scalar.lean
51934f694a93c32ed0a116f536efe955b9a5a44709280edf0fe3704ad4d626c4  lean/MathProofs/FranklHeightSix/Height.lean
55c00fbe8b7292b2e7f5a58e5bc7f3f83ae5bc240aee56905217426fea4a51f8  lean/MathProofs/FranklHeightSix/LargeClosure.lean
5029dabd14cff91410446180928b3d942a08e6e837a1ae96f8a6c61e4f8d0b58  lean/MathProofs/FranklHeightSix.lean  *
c2dc761e497524414a18a2362c75ae1fac6f1fbbd6853d069b3f94ed3aa6bb92  lean/MathProofs/FranklHeightSix/LowWeight.lean
afbc20efa59f68cb0189e78aca9b3ed7312769755d81b563b1bf8a03ff3d78be  lean/MathProofs/FranklHeightSix/Main.lean  *
94361b458c59c4fa5477aa7327d6f77c40925d9225e4e4fc6f79a357b1e8e920  lean/MathProofs/FranklHeightSix/Minimality.lean
595a9bd0860ef590e7089a2d7a818418174259b473ca74d706644a3d80494c50  lean/MathProofs/FranklHeightSix/SixthBand.lean  *
befee4b855cb6c91dcdf319a4688c44232a552ddaa9285fa3a5a9d86544bc085  lean/MathProofs/FranklHeightSix/SixthBand/Scalar.lean  *
123e2f2071c97c9a8521321b5b03f69034c334a30eebf71e4866ec8cb8afc0de  lean/MathProofs/FranklHeightSix/Small.lean  *
d851747fd9442ebba612e7dc23ae9b58000640e5efd160888f464e1befb2a6f1  lean/MathProofs/FranklHeightSix/Staircase.lean
bb32c63a9d235c453b4f944ac88456e8e12a4318503a167e2a4bf22fbfbbaf6b  lean/MathProofs/FranklHeightSix/ThirdBand.lean
21a5255031df1ff7a9a8f9823191427e594971eeca2731bb486d9106154d1a29  lean/MathProofs/FranklHeightSix/ThirdBand/Scalar.lean
c20f463c4f573bae6b0f6bb807c604560b27d2f0d465d096047102a8a3c424ed  lean/MathProofs/FranklHeightSix/Trim.lean
c112f70792f372c26dcbc115a9fc987d784432c37741ae9c00001cb349612bf8  lean/MathProofs/FranklHeightSix/Vaughan.lean  *
```

**The scope document, at the receipt commit:**

```text
dbbd49ca724bb638b8efbaa3ab1b95031632c754ea7ccaa7a15e9a8888565ddd  lean/docs/frankl-height-six-near-floor.md
```

### 19.10 Bar

| Bar item | Result |
|---|---|
| `Headline` proved, modulo only hypotheses the PR itself carries, explicitly named | **Not met.** It is proved from `HeightFive`, `FranklTwelve` and `VaughanThree`, all carried by the PR and named, and from `BandRest 3` and `BandRest 4`, which the PR does not carry: they are the gap. |
| Fresh build | 25 of 25 files exit 0, with warnings as errors and no messages (§19.3) |
| No `sorry`, `admit` or `native_decide` | None (§19.4) |
| `#print axioms`: standard only | Yes. 694 theorems and 90 other constants use only `propext`, `Classical.choice` and `Quot.sound` (§19.5). |
| `leanchecker` replay | 24 of 24 modules exit 0 (§19.6) |
| Paper PDF present, claiming exactly what Lean proves | Yes. `paper.pdf`, 19 pages, built from `paper.tex`. Its claims match the Lean, checked by the name check and an independent review (§19.8). |
| CI | Success on the verified Lean head, push and pull request (§19.7) |

### 19.11 The next increment, and why this lane stops here

The next largest increment is the two cases `(p, q) = (1, 1)`. It would reduce the gap to the
two cases `(2, 0)`. This lane stopped before it, under the repository owner's standing rule
that work needing a refactor is flagged before it starts, not bolted on. That case needs one:
- `Band/Exceptional.lean` defines the exceptional case through the structure `Exceptional`,
  whose fields fix the cell counts of the case `(1, 0)`: `N01 = n + k` and `N00 = n`.
- In the case `(1, 1)`, `N01 = n + k − 1` and `N00 = n + 1`, and only `F10` can be trimmed.
- Most of the module's lemmas use the cell counts only through `R` and `T`: the rectangle, the
  height of `D00`, the traces, the incidence bound, the projection and the attached/atomic
  split. A shared core structure, with the cell counts per case, would serve both cases. That
  is a refactor of an 847-line module and of its four callers.

**What the case `(1, 1)` needs beyond that refactor.**
1. **Averaging.** Trim `F10` of `C_y` and leave `F01` untrimmed, so both have
   `R = n + k − 1` members. Averaging over `T00` instead of `U`, the analogues of (E2) and
   (E3) read `R W_t + 2uv ≤ h0 uv + 2R² + R(m + h0)` and `R W + 2uv ≤ 2R² + R(m − h0)`.
   Here `m = |T00|` and `h0 = |T00 \ E|`.
2. **A member of `F10` inside `E`.** This follows from Vaughan's bound with `m`,
   `3W_t ≥ 12n + m`. Without such a member, `12n ≤ 2m + 3h0 + 6R`, which forces
   `n ≤ 6k − 16`. The top weight alone does not force it.
3. **The subcase `|U \ E| ≤ 2`.** Every pair then leaves at most two points uncovered, so
   `W_t ≤ 2R + m + 2`. The top weight `W_t ≥ 3n + m` then gives `n ≤ 2k`.
4. **Two dossier facts not used so far** (`s4/ONE-EXCEPTION.md`):
   - the second trim, which removes a rectangle row and `C_x` as well;
   - the disjoint-support bound `u ≤ 2^{|Q_X|}`, `v ≤ 2^{|Q_Y|}`, with
     `|Q_X| + |Q_Y| ≤ n − b − 2`.
5. **The arithmetic for all `n ≥ 13`.** For the fifth band, the dossier's
   `s4/S4Arithmetic.lean` kernel-checks banks for `13 ≤ n ≤ 63` and both `q = 0, 1` with
   `decide +kernel` (`census13_23`, `census24_43`, `census44_63`). For `q = 1`, its `second`
   adds the support and second-trim conditions. `s4/ONE-EXCEPTION.md` argues `n ≥ 64`
   analytically. Those banks set `maxHeartbeats`, which this development avoids (§18.4).

**Exploratory integer search (not a result, not Lean-checked).** To see which facts are
needed, an exhaustive C++ search (`feasq1c.cpp`, sha256 `a9c4ff80…dced4`, g++ 16.2.1) tested
an integer model of the case `(1, 1)` with `|U \ E| ≥ 3`. The model's basic facts are:
- the `q = 1` analogues of (E1)–(E7), with the first-trim averaging of item 1;
- Vaughan's bound `3W_t ≥ 12(n + 1) − 12 + m`;
- `h0 ∈ [b − κ, b]` and `5 ≤ m ≤ n − b − 2 + h0`.

The extra facts are:
- the support bound;
- the second trim;
- the combined bound `W ≥ max(3d, (d − 1)²) + c(N00 − d)`;
- the per-side quotas `L(u, n + k) + L(v, n + k − 1)`.

The program is invoked as `feasq1c k n0 n1 sup comb side trim2`. It prints, for each `n`, the
number of tuples `(b, d, u, v)` that some admissible `(h0, m)` makes consistent:

| Facts added to the basic ones | `n` tested | Fifth band (`k = 3`) | Sixth band (`k = 4`) |
|---|---|---|---|
| none | 13–60 | consistent for `n = 13`–`16` (19, 8, 25, 7 tuples) | consistent for `n = 13`–`18` (98, 160, 83, 30, 19, 6) |
| support, second trim | 13–60 | none | none |
| second trim | 13–20 | `n = 15` (2) | `n = 13`–`16` (37, 63, 25, 7) |
| second trim, combined | 13–20 | none | `n = 13`–`15` (20, 30, 4) |
| second trim, side quotas | 13–20 | none | `n = 13`–`15` (8, 10, 2) |
| second trim, combined, side quotas | 13–20 | none | `n = 13` (4) |
| support | 13–20 | `n = 14`–`16` (6, 21, 7) | `n = 13`–`18` (50, 113, 78, 30, 19, 6) |
| support, combined, side quotas | 13–20 | none | `n = 13, 14, 15, 17` (11, 8, 4, 2) |

Each run took under 9 s of wall time. So in the sixth band the second trim and the support
bound are both needed at small `n`: without either one, all the other facts together still
leave consistent tuples. In the fifth band either one suffices, with the combined bound and the
side quotas. An all-`n` proof also needs an analytic argument for large `n`. The model is this
lane's own reading of `s4/ONE-EXCEPTION.md`, not the dossier's `check2.py`, and it only plans
the next increment.

## 20. Tranche 3, continued: the case (1, 1) (math-formalize3r-138)

**Verdict: PARTIAL (headline).** `FranklHeightSix.Headline` (`|F| ≥ 4n + 10`) is still not
proved. This lane resumed tranche 3 after the machine rebooted. It proves the case
`(p, q) = (1, 1)` of the fifth and sixth bands, so the gap shrinks from four cases to two, the
case `(2, 0)` of each band. With standard axioms only, Lean now also proves:
- **`HeightFive → FranklTwelve → VaughanThree → AtMostOneExtra 3 → AtMostOneExtra 4 →
  Headline`** (`headline_of_atMostOneExtra`).
- **For `k = 3, 4`, `n ≥ 13` and at most two three-element members through each point, every
  critical pair with `N11 ≤ n` has `N11 + N00 ≤ 2n`** (`CriticalPair.card_add_le_of_le`). This
  excludes the case `(1, 1)` of both bands. It uses neither the dossier's disjoint-support
  bound nor its kernel banks for `13 ≤ n ≤ 63`.
- **`BandRest k ↔ AtMostOneExtra k`** for `k = 3, 4`, given `FranklTwelve` and `VaughanThree`
  (`bandRest_iff_atMostOneExtra`). The direction from `BandRest k` needs neither
  (`atMostOneExtra_of_bandRest`). So the new gap is never stronger than the gap of §19.

Every theorem of §19 keeps its statement. The type dump of §19 (every constant's elaborated
type, and the body of every definition) was taken from fresh builds of the §19 receipt commit
`24c51c4ef`, of the refactor `80ec51045`, and of `39dba6438` and `0660d9d3b` (§20.2). Hygienic
names were normalized. The dump of `0660d9d3b`, which changes only a docstring, is
byte-identical to that of `39dba6438`. Of the 312 named constants at `24c51c4ef`, compiler
auxiliaries and private notations aside:
- 270 are present at the verified Lean head with identical type, body and module;
- 3 are identical but now in `Band/ExceptionalPair.lean` (`card_le_mul_two_pow`,
  `card_le_proj`, `card_le_side`);
- 30 moved from `Exceptional` to `ExceptionalPair`, with types identical once `Exceptional` is
  replaced by `ExceptionalPair`: the hypothesis is generalized and nothing else changes;
- 5 were fields of `Exceptional` and are now fields of `ExceptionalPair`, which it extends
  (`both`, `eight_le`, `not_stair`, `three_le`, `toBandPair`);
- 4 are the constructor and recursors of `Exceptional` (`mk`, `rec`, `recOn`, `casesOn`).

Every theorem of the case `(1, 0)`, of the bands and of the reductions is among the 270. From
`80ec51045` to the verified Lean head, 785 of the 797 constants, auxiliaries included, are
identical. The other 12 are auxiliary proof terms of `Exceptional.bounds_of_inside`, whose
statement is unchanged and whose proof now uses the new shared lemmas. 187 constants are new.

**Exact remaining gap: `AtMostOneExtra 3` and `AtMostOneExtra 4`** (`Main.lean`), verbatim:

```lean
def AtMostOneExtra (k : ℕ) : Prop :=
  ∀ F : Finset (Finset ℕ), IsMinimum 6 F → ∀ x y, CriticalPair F x y k →
    (F.filter (fun A => x ∈ A ∧ y ∈ A)).card ≤ (ground F).card
```

For a critical pair, `N11 = n − 1 + p` and `N11 + N00 = 2n − 2 + 2p + q`, with `p + q ≤ 2` in
these bands. So `AtMostOneExtra k` excludes exactly the case `(p, q) = (2, 0)`: at most one
member besides the staircase contains both points. The dossier argues these cases in
`s4/ONE-LARGE-REALIZED.md`, `s4/INCOMPARABLE.md`, `s4/NESTED-BOTH.md`,
`s5/S5-NESTED-AND-ONE.md` and `s5/S5-INCOMPARABLE.md`. These arguments also use exact censuses.
None of this is formalized. The audit gap G1 (§11) lies inside the remaining gap, in the
`(2, 0)` cases.

**How the case `(1, 1)` closes.** The cells are `(N11, N10, N01, N00) = (n, n + k, n + k − 1,
n + 1)`, with one member `E` beside the staircase. Let `b = |U \ E|`, `B = U \ E`,
`R = n + k − 1`, `T00` the union of `F00`, `o = |E ∩ T00|` and `h0 = |T00 \ E|`.
1. **Refactor.** `80ec51045` split `Band/Exceptional.lean`, as §19.11 proposed.
   `Band/ExceptionalPair.lean` holds the facts that do not depend on the cell sizes, stated for
   the structure `ExceptionalPair`. `Exceptional`, the case `(1, 0)`, extends it.
   `OneOne` (`Band/OneOne.lean`) extends it with the cell sizes of the case `(1, 1)`.
2. **First trim.** `F10` without `C_y`, and `F01`, have `R` members each. Averaging over
   `T00`, a member of `F00`, gives `R W_t + 2u'v ≤ h0 u'v + 2R² + R(o + 2h0)`, with `u'` the
   members of `F10` other than `C_y` inside `E` (`OneOne.point`, `OneOne.avg_one`). If `b ≤ 2`,
   every pair leaves at most two points of `T00` uncovered, so `W_t ≤ 2R + |T00| + 2`, against
   `W_t ≥ 3n + |T00|` (`BandPair.one_one_small`, from `BandPair.point_miss`). With Vaughan's
   bound `3 W_t ≥ 12n + |T00|`, some member `X0` of `F10` lies inside `E`, since otherwise
   `n ≤ 6k − 16` (`OneOne.exists_inside`).
3. **Shared facts.** Given `X0`, the facts of the case `(1, 0)` carry over, with `n + 1 − d`
   members of `F00` not inside `E` (`heightLE_D00_two`, `card_D00_le`, `principal_le_two`,
   `incidence_total`, `trace_weight`, `ExceptionalPair.split`). Moreover `C_y`, `C_x` and
   `T00` are not inside `E` (`not_cy_subset_of_lt`, `not_cx_subset_of_lt`).
4. **Second trim.** This is the dossier's second trim (`s4/ONE-EXCEPTION.md`, "A second
   trimming test for q=1"). It deletes `X0` from the trimmed `F10` and `C_x` from `F01`,
   leaving `R − 1` members each. Averaging over `T00` and over `E ∩ T00`, the sets the dossier
   averages over, gives (`OneOne.point_two`, `OneOne.avg_two`):
   - `(R − 1) W_t + 2(u − 1)v ≤ h0 (u − 1)v + 2(R − 1)² + (R − 1)(o + 2h0)`;
   - `(R − 1) W + 2(u − 1)v ≤ 2(R − 1)² + (R − 1) o`.

   The dossier has `b` where these have `h0`, and its support bound `P` where they have `o`. It
   bounds the points of `T00` in `B` by `b`. It bounds those of `E ∩ T00` that miss the deleted
   row by the size of the union of the complements of the rows on that row's side, which is
   disjoint from the other side's union. The Lean proof counts the top's points exactly instead.
5. **The top's trace.** `T00` is a member of `F00` not inside `E`. So the trace of `F00` on
   `E` is `W ≥ w_D + o + c (n − d)`, where `c` is the projection quota of the other members
   (`wout_ge_top`, `OneOne.quota`, `proj_quota_zero`, `proj_quota_one`). In the second
   inequality of step 4 the term `(R − 1) o` therefore cancels: with `X = W − o`,
   `(R − 1) X + 2(u − 1)v ≤ 2(R − 1)²`. The top's trace `o` takes the place of the dossier's
   support bound `P`.
6. **Arithmetic.** `OneOne.bounds_of_inside` collects these facts as `OneOneBounds`, and
   `one_one_case_absurd` (`Band/OneOne/Scalar.lean`) refutes them for every `n ≥ 13` and
   `R ∈ {n + 2, n + 3}`. The attached block fails by incidence when `b ≥ 5`, and when `b ≤ 4`
   by the first trim with Vaughan's bound, which reduces to `n² − 6n − 31 ≤ 0`
   (`one_one_attached`). In the atomic block, `h0 ∈ {b − 1, b}`. The second trim gives
   `h0 X + 2(b − 1)(n + 1 − d) ≤ 2 h0 (R + 1)` (`one_one_key`), and with Vaughan's bound
   `24n + 2h0 + 3(h0 − 2)X ≤ 6 h0 (R + 1) + 4o` (`one_one_vkey`). The cases `h0 = b − 1`,
   `h0 = b = 3`, `h0 = b = 4` and `h0 = b ≥ 5` then contradict incidence, a quota or
   `(d − 1)² ≤ X` (`one_one_low`, `one_one_b3`, `one_one_b4`, `one_one_b5`).
7. **Assembly.** `BandPair.one_one_absurd` excludes the case `(1, 1)` for `k = 3, 4`. For a
   critical pair, `N11 ≤ N00` (`y` lies in at most half of the members and `x` in exactly half)
   and `N00 ≤ n + 1` (`y` lies in more than half of the members avoiding `x`). So `N11 ≤ n` and
   `N11 + N00 > 2n` force `(1, 1)` (`CriticalPair.card_add_le_of_le`).

**Relation to §19.11.** The exploratory search of §19.11 found that in the sixth band neither
the support bound nor the second trim could be dropped. Its model credited the top of `F00`
with its quota only, through the combined bound `W ≥ max(3d, (d − 1)²) + c(N00 − d)`, and not
with its trace `o`. With the trace credited (step 5), `o` cancels against the second trim's
average over `E ∩ T00`, and the support bound and the finite check are not needed. For the
sixth band, `s5/S5-ONE-EXCEPTION.md` already credits the top's trace to `W` and sharpens
`2b + P` to `2h + min(P, o)`, but it keeps the support bound and the finite check.

### 20.1 Named hypotheses and external inputs

| Hypothesis | Source | Used for |
|---|---|---|
| `HeightFive` | Shimizu; Wang, cited by the PR (unchanged) | `n ≥ 8` only (`Counterexample.eight_le_ground`) |
| `FranklTwelve` | Vučković–Živković, cited by the PR (unchanged) | `n ≥ 13` only (`Counterexample.thirteen_le_ground`) |
| `VaughanThree` | Vaughan 2004, in the form of Pulaj's Theorem 7; cited by the PR (unchanged, §19) | only through `Counterexample.card_triples_le_two`, in the sixth band's case `(1, 0)` and in the case `(1, 1)` of both bands |
| `AtMostOneExtra 3` | the remaining gap | case `(2, 0)` of the fifth band |
| `AtMostOneExtra 4` | the remaining gap | case `(2, 0)` of the sixth band |

**No merged repository theorem discharges `HeightFive`, `FranklTwelve` or `VaughanThree`.**
The command of §19.1 again prints nothing and exits 1 (`origin/master` = `07cd3e281`). All three
stay hypotheses.

| Input (update of §19.1) | Status |
|---|---|
| Height-five theorem | Hypothesis `HeightFive`, used only for `n ≥ 8` (unchanged) |
| Vučković–Živković 12-element theorem | Hypothesis `FranklTwelve`, used only for `n ≥ 13` (unchanged) |
| Vaughan, three-sets in a union-closed family | Hypothesis `VaughanThree`, used in the sixth band's case `(1, 0)` and in the case `(1, 1)` of both bands. In the case `(1, 1)` it gives the weight bound `12 N00 + \|T00\| ≤ 3 W_t + 12` (`cell00_triple_weight`), used for `X0` and as the field `OneOneBounds.vaughan`. The dossier uses it there too. |
| Disjoint-support bound and kernel banks for `13 ≤ n ≤ 63` (`s4/S4Arithmetic.lean`, `s5/S5Arithmetic.lean`) | Not used. The top's trace replaces the support bound (step 5), and `one_one_case_absurd` covers every `n ≥ 13`. |
| Exact C++ censuses | Not used. The dossier uses them only in the two open cases. |

No input enters silently. Every theorem that uses an input takes it as an explicit argument.
The development contains no `native_decide` and no `decide +kernel` certificate (§20.4).

### 20.2 Commits

All lane commits are fast-forward pushes onto `brian/frankl-height-six-near-floor`, from the
§19 head `24c51c4ef`:
- **`80ec51045e674d3bdbb0fcac64d74e97ea5c6f5d`** is the refactor of step 1. It changes 7 Lean
  files and the scope document, with 694 insertions and 577 deletions. A fresh build of its
  tree, with the setup of §20.3, exited 0 for all 26 files (4,615 lines).
- **`8696e5339d8dd16433d65fb0eb4b0ee2a8ba5e90`** merges master `07cd3e281`. It changes no file
  of the development, the preprint or the scope document.
- **`39dba6438a2fa1e73e1265cf7450056599415389`** proves the case `(1, 1)`. It adds
  `Band/OneOne.lean` and `Band/OneOne/Scalar.lean` and changes 6 other Lean files and the scope
  document, with 866 insertions and 77 deletions. Its tree passed every check of §20.3–§20.6:
  28 of 28 files built (5,398 lines), 27 of 27 modules replayed, and the axiom output of §20.5.
- **`0660d9d3bfe86aac496cd53dd37a0547d5641823`** corrects how the module docstring of
  `Band/OneOne.lean` and the scope document describe the dossier's second trim (§20.8). It
  changes 2 files, with 6 insertions and 4 deletions, and no declaration. This is the
  **verified Lean head**: §20.3–§20.6 were run again on its tree.
- The commit after it adds this section, the updated preprint, its `README.md` and the
  `CONTENTS.md` entry. It changes no Lean file.

Master was still `07cd3e281`, an ancestor of the branch, so no further merge was needed. The
lane changed no file of the PR's dossier:
`git diff --quiet 3b516ac15 HEAD -- research/dossiers/frankl-height-six-near-floor` exits 0.

**Commands and exit codes** for the verified Lean head. The tree is a scratch export, and
`$OUT` is an output directory that did not exist before the build.

| Check | Command | Exit |
|---|---|---|
| Export | `git archive 0660d9d3b lean/MathProofs/FranklHeightSix lean/MathProofs/FranklHeightSix.lean \| tar -x` | 0 |
| Fresh build | the `lean -DwarningAsError=true` call of §5, once per file in import order, writing to `$OUT` | 0 for each of the 28 files (§20.3) |
| Type dump | the dump metaprogram of §19, compiled with `lean` against `$OUT` | 0 (978 constants) |
| Axioms | the metaprogram of §20.5, compiled with `lean` against `$OUT` | 0 |
| `leanchecker` | `leanchecker MathProofs.FranklHeightSix.<M>`, once per module, as in §8 | 0 for each of the 27 modules (§20.6) |
| Forbidden tokens | the `grep` of §18.4, on the export | 1 (no match) |
| Merged theorems | the `git grep` of §19.1, on `origin/master` = `07cd3e281` | 1 (no match) |
| Dossier | `git diff --quiet 3b516ac15 HEAD -- research/dossiers/frankl-height-six-near-floor` | 0 |
| Paper | the Tectonic command of §15, twice into fresh directories, then `cmp` of the two PDFs | 0, 0, 0 |
| CI | `gh run watch <run> --exit-status`, for each run of §20.7 | 0 |

### 20.3 Fresh build

The setup is as in §5 and §18.3: the same toolchain, the same Mathlib oleans, an empty output
directory, one module at a time in import order, warnings as errors, and `MemoryMax=16G`, under
the shared build lock. The sources were exported from the commit with `git archive 0660d9d3b`
into a scratch directory; they are byte-identical to the worktree.

| Module (`lean/MathProofs/…`) | Lines | Exit | Wall time (s) | Max RSS (MiB) |
|---|---:|---:|---:|---:|
| `FranklHeightSix/Basic.lean` | 160 | 0 | 0.6 | 1734 |
| `FranklHeightSix/Height.lean` | 231 | 0 | 0.7 | 1753 |
| `FranklHeightSix/Deletion.lean` | 100 | 0 | 0.7 | 1725 |
| `FranklHeightSix/Small.lean` | 158 | 0 | 0.7 | 1735 |
| `FranklHeightSix/Minimality.lean` | 234 | 0 | 0.7 | 1762 |
| `FranklHeightSix/LargeClosure.lean` | 171 | 0 | 0.7 | 1740 |
| `FranklHeightSix/Staircase.lean` | 231 | 0 | 0.8 | 1759 |
| `FranklHeightSix/CrossBound.lean` | 232 | 0 | 0.7 | 1757 |
| `FranklHeightSix/LowWeight.lean` | 141 | 0 | 0.7 | 1758 |
| `FranklHeightSix/Floor.lean` | 167 | 0 | 0.9 | 1880 |
| `FranklHeightSix/Trim.lean` | 138 | 0 | 0.8 | 1866 |
| `FranklHeightSix/Vaughan.lean` | 63 | 0 | 0.6 | 1848 |
| `FranklHeightSix/Band/Basic.lean` | 300 | 0 | 0.9 | 1880 |
| `FranklHeightSix/Band/ExceptionalPair.lean` | 696 | 0 | 1.6 | 1926 |
| `FranklHeightSix/Band/OneOne/Scalar.lean` | 275 | 0 | 2.2 | 1895 |
| `FranklHeightSix/Band/OneOne.lean` | 415 | 0 | 1.7 | 1947 |
| `FranklHeightSix/FourthBand/Scalar.lean` | 182 | 0 | 2.7 | 1838 |
| `FranklHeightSix/FifthBand/Scalar.lean` | 128 | 0 | 2.5 | 1813 |
| `FranklHeightSix/Band/Exceptional.lean` | 298 | 0 | 1.1 | 1903 |
| `FranklHeightSix/Band/Regular.lean` | 255 | 0 | 1.2 | 1924 |
| `FranklHeightSix/ThirdBand/Scalar.lean` | 100 | 0 | 1.2 | 1798 |
| `FranklHeightSix/ThirdBand.lean` | 62 | 0 | 0.8 | 1867 |
| `FranklHeightSix/FourthBand.lean` | 61 | 0 | 0.8 | 1871 |
| `FranklHeightSix/FifthBand.lean` | 67 | 0 | 0.9 | 1883 |
| `FranklHeightSix/SixthBand/Scalar.lean` | 119 | 0 | 5.2 | 1815 |
| `FranklHeightSix/SixthBand.lean` | 119 | 0 | 1.0 | 1910 |
| `FranklHeightSix/Main.lean` | 240 | 0 | 0.7 | 1875 |
| `FranklHeightSix.lean` (umbrella) | 57 | 0 | 0.5 | 1835 |
| **Total** | **5,400** | | | |

No module printed any message. The script ended with `FRESH_BUILD_STATUS=0`. The new files
are `Band/ExceptionalPair.lean` (from `80ec51045`), `Band/OneOne/Scalar.lean` and
`Band/OneOne.lean`. The build of `39dba6438` gave the same result, with 413 lines in
`Band/OneOne.lean`.

### 20.4 Forbidden tokens and layout

The command of §18.4 again prints nothing and exits 1 (no match). The scan also found:
- The only `decide` is still the plain one at `LowWeight.lean:69`.
- The only `set_option` lines are the nine `set_option hygiene false in` lines, now in
  `Band/ExceptionalPair.lean`.
- No line is longer than 100 characters, no line has trailing whitespace, and no file has a
  tab.

### 20.5 Axioms (verbatim, from the fresh build)

This is the metaprogram of §19.5, with `#print axioms` lines added for the new theorems and
`Exceptional.trace_weight` renamed `ExceptionalPair.trace_weight`. It was compiled against the
output of §20.3 and exited 0. Its output for `39dba6438` was byte-identical.

```text
modules: 27; theorems: 869; other constants: 109
axioms used (union, sorted): [Classical.choice, Quot.sound, propext]
constants with a non-standard axiom: 0 []
'FranklHeightSix.tian_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.floor_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.third_band_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.fourth_band_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.fifth_band_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_bandRests' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.bandRests_of_lastTwoBandsExcluded' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_lastTwoBandsExcluded' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.remainingBandsExcluded_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_remainingBandsExcluded' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.IsMinimum.card_ne_four_mul_add_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.IsMinimum.card_ne_four_mul_add_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.IsMinimum.four_mul_add_six_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.IsMinimum.card_ne_four_mul_add_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.IsMinimum.card_ne_four_mul_add_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.Counterexample.thirteen_le_ground' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.fifth_case_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.BandPair.not_caseD' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.top_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.Exceptional.bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.ExceptionalPair.trace_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.hard_case_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.fourth_case_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.trace_key' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.BandPair.not_caseA' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.BandPair.not_caseB' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.BandPair.not_caseC' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_bandRest' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.bandRest_four_of_sixthBandRest' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.fifthBandRest_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.IsMinimum.card_ne_four_mul_add_eight_of_triples' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FranklHeightSix.BandPair.sixth_one_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.BandPair.sixth_stair_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.sixth_case_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.top_weight_of_triples' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.four_le_card_ground' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.Counterexample.card_triples_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.Counterexample.insert_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.IsMinimum.cell00_triple_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.IsMinimum.cell00_triple_weight_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.CriticalPair.avoid_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.Exceptional.bounds_of_inside' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.Exceptional.exists_inside_of_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_atMostOneExtra' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.bandRest_iff_atMostOneExtra' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.bandRest_of_atMostOneExtra' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.atMostOneExtra_of_bandRest' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.CriticalPair.card_add_le_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.BandPair.one_one_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.BandPair.one_one_small' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.one_one_case_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.OneOne.bounds_of_inside' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.OneOne.exists_inside' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.OneOne.avg_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.OneOne.avg_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.OneOne.point_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.OneOne.quota' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.ExceptionalPair.heightLE_D00_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.ExceptionalPair.principal_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.ExceptionalPair.wout_ge_top' depends on axioms: [propext, Classical.choice, Quot.sound]
FranklHeightSix.headline_of_atMostOneExtra : FranklHeightSix.HeightFive →
  FranklHeightSix.FranklTwelve →
    FranklHeightSix.VaughanThree →
      FranklHeightSix.AtMostOneExtra 3 → FranklHeightSix.AtMostOneExtra 4 → FranklHeightSix.Headline
@FranklHeightSix.CriticalPair.card_add_le_of_le : ∀ {α : Type u_1} [inst : DecidableEq α] {F : Finset (Finset α)}
  {x y : α} {k : ℕ},
  FranklHeightSix.CriticalPair F x y k →
    FranklHeightSix.IsMinimum 6 F →
      3 ≤ k →
        k ≤ 4 →
          13 ≤ (FranklHeightSix.ground F).card →
            (∀ (a : α), {A ∈ F | A.card = 3 ∧ a ∈ A}.card ≤ 2) →
              {A ∈ F | x ∈ A ∧ y ∈ A}.card ≤ (FranklHeightSix.ground F).card →
                {A ∈ F | x ∈ A ∧ y ∈ A}.card + {A ∈ F | x ∉ A ∧ y ∉ A}.card ≤ 2 * (FranklHeightSix.ground F).card
def FranklHeightSix.AtMostOneExtra : ℕ → Prop :=
fun k =>
  ∀ (F : Finset (Finset ℕ)),
    FranklHeightSix.IsMinimum 6 F →
      ∀ (x y : ℕ), FranklHeightSix.CriticalPair F x y k → {A ∈ F | x ∈ A ∧ y ∈ A}.card ≤ (FranklHeightSix.ground F).card
```

The 27 modules are the 28 files of §20.3 without the umbrella. Each of the 60 `#print axioms`
lines lists exactly `propext`, `Classical.choice` and `Quot.sound`. `AtMostOneExtra` is a
definition of a proposition, so it has no `#print axioms` line.

### 20.6 `leanchecker` replay

This uses the setup of §8 and §18.6, one run per module.

| Module (`MathProofs.FranklHeightSix.…`) | Exit | Wall time (s) | Max RSS (MiB) |
|---|---:|---:|---:|
| `Basic` | 0 | 1.0 | 1446 |
| `Height` | 0 | 1.1 | 1455 |
| `Deletion` | 0 | 1.0 | 1448 |
| `Small` | 0 | 1.1 | 1448 |
| `Minimality` | 0 | 1.0 | 1450 |
| `LargeClosure` | 0 | 1.0 | 1450 |
| `Staircase` | 0 | 1.1 | 1454 |
| `CrossBound` | 0 | 1.1 | 1463 |
| `LowWeight` | 0 | 1.1 | 1474 |
| `Floor` | 0 | 1.1 | 1562 |
| `Trim` | 0 | 1.0 | 1554 |
| `Vaughan` | 0 | 1.0 | 1556 |
| `Band.Basic` | 0 | 1.2 | 1557 |
| `Band.ExceptionalPair` | 0 | 1.1 | 1556 |
| `Band.OneOne.Scalar` | 0 | 1.7 | 1466 |
| `Band.OneOne` | 0 | 2.4 | 3298 |
| `FourthBand.Scalar` | 0 | 1.3 | 1467 |
| `FifthBand.Scalar` | 0 | 1.2 | 1472 |
| `Band.Exceptional` | 0 | 1.3 | 1559 |
| `Band.Regular` | 0 | 1.5 | 1560 |
| `ThirdBand.Scalar` | 0 | 1.1 | 1465 |
| `ThirdBand` | 0 | 1.6 | 2343 |
| `FourthBand` | 0 | 1.7 | 2347 |
| `FifthBand` | 0 | 1.7 | 2369 |
| `SixthBand.Scalar` | 0 | 1.2 | 1470 |
| `SixthBand` | 0 | 1.8 | 2612 |
| `Main` | 0 | 1.1 | 1567 |

No run printed any output. The script ended with `LEANCHECKER_STATUS=0`. The replay of
`39dba6438` also exited 0 for all 27 modules.

### 20.7 CI

`lean/Mathproofs.lean` still imports `MathProofs.FranklHeightSix` (line 58). The umbrella
reaches all 27 modules: the metaprogram of §20.5 imports only the umbrella and found all 27.
Every CI run is "Lean Action CI".

| Head | Run (push) | Run (pull_request) | Result |
|---|---|---|---|
| `80ec51045` (refactor) | 48698462700 | 48698470335 | success, success |
| `8696e5339` (merge of master) | 48702612926 | 48702622590 | success, success |
| `39dba6438` (the case `(1, 1)`) | 48708115749 | 48708125509 | success, success |
| `0660d9d3b` (verified Lean head) | 48713244476 | 48713251586 | success, success |

At `0660d9d3b` the PR was open, still a draft, `MERGEABLE` and `CLEAN`, and had no comments
or reviews.
The PR was not merged, not taken out of draft, and not commented on.

### 20.8 Paper

**Title.** *Minimum height-six Frankl counterexamples: four size bands and a reduction of the
last two* (draft, 10 December 2026), unchanged. It is in the same folder, and its `CONTENTS.md`
entry and `README.md` are updated.

**What changed.**
- A new §11 proves the case `(1, 1)` of both bands: the first trim (Lemmas 11.1 and 11.2),
  the shared facts (Lemma 11.3), the second trim (Lemma 11.4), the trace with the top
  (Lemma 11.6), the integer facts (O1)–(O7) (Proposition 11.7), the key inequalities
  (Lemma 11.8), their refutation for every `n ≥ 13` (Theorem 11.9) and the assembly
  (Theorem 11.10). Remark 11.5 compares the second trim with the dossier's.
- §12 adds `AtMostOneExtra`, Proposition 12.2 (`bandRest_iff_atMostOneExtra`) and
  Theorem 12.3 (`headline_of_atMostOneExtra`), and keeps Theorem 12.1 and Proposition 12.4.
- §6.3 notes that its facts are stated for `ExceptionalPair`, and Lemma 6.14 cites
  `ExceptionalPair.split`. The end of §10 points to §11.
- The abstract, Table 1, §1, §13, §14 and §15 describe the new gap and where Vaughan's
  theorem is used. §14 now lists all three audit gaps of §11 and all of the dossier's finite
  checks for the bands above the third.

**What it claims.** Exactly what Lean proves. Its status table (Table 1) lists:
- the bounds `|F| ≥ 4n − 2`, `4n + 2`, `4n + 4`, `4n + 6` and `4n + 8`, each with its
  hypotheses;
- Theorem 10.2, `|F| ≠ 4n + 8` for `n ≥ 13` given sparse triples and `N11 + N00 ≤ 2n`;
- Theorem 11.10, the case `(1, 1)`, for `n ≥ 13` given sparse triples;
- the reductions of the headline to the four cases of `BandRest 3` and `BandRest 4`
  (Theorem 12.1), to the two remaining cases (Theorem 12.3), and to the five cases without
  Vaughan's theorem (Proposition 12.4);
- the headline itself, as stated in Lean and **not proved**.

**Name check.** As in §19.8, a script (`namecheck.py`) extracted the 197 distinct `\lean{…}`
names in the final `paper.tex` and compared them with the dump of `0660d9d3b` (978 constants of
the 27 modules, auxiliaries included), allowing a namespace prefix:
- 180 names match a constant of the development.
- 14 names are not declarations: the axiom names, the toolchain commands, the scanned tokens,
  the Mathlib commit and the Lean commit.
- 3 names have no match, as expected. `proper_fiber_cap` is the dossier's theorem in
  `s4/DeficitTwo.lean`, and `W` and `Wt` are parameters of `ExceptionalBounds` and
  `OneOneBounds`.

**Independent review.** A review agent, working from a fresh context, read §11–§12 and every
other changed passage against the Lean and the dossier. It did not run Lean or Tectonic. It
found no mathematical error and no gap in §11–§12. It re-derived every step of Lemmas 11.1–11.4,
11.6 and 11.8, of every case of Theorem 11.9, of Theorem 11.10 and of Proposition 12.2. It
matched each cited statement to its Lean declaration, field by field for `OneOneBounds`. It
reported two exact searches in Python, which the lane did not re-run:
- A step checker tested each stated step of Theorem 11.9 and Lemmas 11.1–11.2 from the premises
  the paper cites, and found no violation for `13 ≤ n ≤ 36`.
- A search of the integer facts (O1)–(O7) found no solution for `13 ≤ n ≤ 45` and
  `R ∈ {n + 2, n + 3}`. A control run over `5 ≤ n ≤ 12` found 304 solutions, all with
  `n ≤ 10`.

It found two false statements about the dossier, one false count of the audit gaps, an
incomplete list of the dossier's finite checks, one overclaim, one citation gap and three
nits. All were corrected before the PDF was built:
- **False (Remark 11.5):** the remark said that the dossier's points outside `B` missing the
  deleted row lie in the varying support of that row's side. `s4/ONE-EXCEPTION.md` says that
  they need not, and enlarges each side's support to the union of the complements of its rows,
  which stays disjoint from the other side's. The remark also said that Lemma 11.4 averages
  over the top "instead", but the dossier averages over the same sets (its `V` is
  `⋃ F00 = T00`). The difference is that the Lean proof counts the top's points exactly. The
  remark now says both. The same two errors were in the module docstring of `Band/OneOne.lean`
  and in the scope document, which `0660d9d3b` corrects.
- **False (§14):** the paper said that the audits found one gap, but §11 records three. §14 now
  describes G1–G3. G3 lies in the dossier's argument for `n ≥ 64` in the sixth band's cases
  `(1, 0)` and `(1, 1)`, which the formalization does not use.
- **Incomplete (§14):** the list of the dossier's finite checks omitted the kernel check
  `s3_atomic_small` (`S3Arithmetic.lean`) for `13 ≤ n ≤ 16` in the band `t = 2n + 2`. It is now
  listed. No formalized case uses it.
- **Overclaim (Table 1):** the equivalence of `AtMostOneExtra k` and `BandRest k` is stated for
  `k = 3, 4` only. The same correction was made in `README.md` and `CONTENTS.md`.
- **Citation gap (Lemma 11.1):** `OneOne.point` assumes `b ≥ 3`. For `b ≤ 2` the inequality is
  derived inside `BandPair.one_one_small` from `BandPair.point_miss`. The proof now says so, and
  §11's introduction says that `OneOne` is the subcase `b ≥ 3`.
- **Nits:**
  - §15 now says that the implication from `AtMostOneExtra k` in Proposition 12.2 also needs the
    bound on three-element members.
  - Lemma 11.6 now treats the subcase `g1 = g2 = 0` of `6S ≤ 7R + 4`.
  - Theorem 11.9 now says that its constant `24R` uses (O2) in the form `3W ≥ 12n + o`.

It also noted that §13.1 cites this record, which this section completes. Its remaining
notes, that `P` and `X` name different things in different passages, were left as they are:
each is defined where it is used, as in §6.

**Contents.**
- §2–§5 are as in §19.
- The band setting is §6. The bands `t = 2n + 1` to `2n + 4` are §7–§10, and the case `(1, 1)`
  of the last two is §11.
- The reductions are §12. The verification record is §13, and §13.2 lists what is not
  machine-checked.
- The PR's other material, including the audit gaps G1–G3, is §14. Scope is §15.

**Build.** The command of §15, with Tectonic 0.17.0, offline and with its cached bundle. The
build exits 0, and two builds are byte-identical. Table 1 grew by two rows; its placement is
now `[!htbp]`, which keeps it on page 2, on a page of its own, instead of after the references.

Tectonic's cache for this session (under `XDG_CACHE_HOME`) lacked 36 of the bundle's 401
cached files, among them the Latin Modern font `lmsy6.pfb`, which the paper of §19 already
uses. They were copied from the machine's main Tectonic cache, where the 365 shared files are
byte-identical. With that, the `paper.tex` of §19 rebuilds to the PDF of §19 exactly
(sha256 `ba845330…a6dcca52`).

**Log.** There are 0 overfull boxes and 0 undefined references. There are 4 underfull lines,
the same 4 as in §19.8.

**PDF.**
- 23 pages, US letter, PDF 1.5, 208,899 bytes, not encrypted.
- `pdffonts` lists 21 fonts, all embedded.
- The source is ASCII only: `LC_ALL=C grep -P '[^\x00-\x7F]' paper.tex` finds nothing.

**Visual check.** All 23 pages were rendered at 80 dpi and inspected. Pages 2, 18, 22 and 23
were viewed directly in the final layout. The other 19 match pages of earlier builds of this
section's edits, which were viewed directly: an exact pixel comparison of the page bodies,
without the page numbers, found no difference. There is no clipping, overlap, missing glyph or
blank page.

**Digests (sha256).**

```text
83e7d251c053a84e1a7b539c70a0ba878ae0c4f3f32e9a5baca768db64c4cd71  paper.pdf
aaf67c5624510c0b104624518914ef9c2c3db498cade7ceaead076207cb0ca59  paper.tex
388c3226e90d28cb3cb3e23a5cd9d4ae12a4f9d843371041309ff4956848293f  README.md
```

### 20.9 Files (sha256)

**The Lean development, at the verified Lean head `0660d9d3b`.** Files new or changed since the
§19 Lean head (`git diff --name-only 3c54fcf84 0660d9d3b`) are marked with `*`. Of these 28
files, only `Band/OneOne.lean` differs from `39dba6438`.

```text
8c3b59746126ffe314d78cf97556cf22be9c4bf8d956baa82dce2b8b2d39ae82  lean/MathProofs/FranklHeightSix.lean  *
889c1f83ba7025164ec845ed2fa3903de63b053a168a887c098512f41bfc1e8b  lean/MathProofs/FranklHeightSix/Band/Basic.lean
a0f9d9d7743cb527648d718d1fc0f05ad8bd85365f195089b8a208f37b8483e6  lean/MathProofs/FranklHeightSix/Band/Exceptional.lean  *
752fc27c112ee7b78ff3e90a77cca7fb10705541a08d7da026e9c75d65696d6e  lean/MathProofs/FranklHeightSix/Band/ExceptionalPair.lean  *
e699b2159702bb877102e324388cdfca9935cf601e9715b8e9a50d2959d8f65f  lean/MathProofs/FranklHeightSix/Band/OneOne.lean  *
95d1234075de440fc568591b9eb6fc3320cf52c8c150ee635beec709f9615f6d  lean/MathProofs/FranklHeightSix/Band/OneOne/Scalar.lean  *
d31b41f83f4f4d3f0f19e996d19a2817da60a8d685e9b70203a715168d8a70fa  lean/MathProofs/FranklHeightSix/Band/Regular.lean
d82e76f5dae47337757c6e42fc33e79c5647bfce4acd9e458190d5c3179db0be  lean/MathProofs/FranklHeightSix/Basic.lean
780179a09aa32eabdfd7599a50025618c89bbdd875b3dc62802f06551c228001  lean/MathProofs/FranklHeightSix/CrossBound.lean
6c84dfdd648cbd832eb64f0fd0e6bb071fd5aa85ecc920722eb7754ba222cd8b  lean/MathProofs/FranklHeightSix/Deletion.lean
978dee92be25ef8b795773a1c352dd756862256c32305beff697adeb7be1603c  lean/MathProofs/FranklHeightSix/FifthBand.lean  *
7e8c64dbeb3f68a4ea53ea171907eb33a405f5adcf579def4d0aa4bfd563db78  lean/MathProofs/FranklHeightSix/FifthBand/Scalar.lean
36a7728bdc411103dd10d548fc79314b9866f9dac04cbf8c4e4b6e51afb80208  lean/MathProofs/FranklHeightSix/Floor.lean
07eb21b2087a922376b3ef488f9e4b82fc01f6e491e6e21d9a8a902370cec560  lean/MathProofs/FranklHeightSix/FourthBand.lean  *
7d3c3d762c7a6b4da43ca93675168b3ecde2c8356488abf9b23b70c8272a8933  lean/MathProofs/FranklHeightSix/FourthBand/Scalar.lean
51934f694a93c32ed0a116f536efe955b9a5a44709280edf0fe3704ad4d626c4  lean/MathProofs/FranklHeightSix/Height.lean
55c00fbe8b7292b2e7f5a58e5bc7f3f83ae5bc240aee56905217426fea4a51f8  lean/MathProofs/FranklHeightSix/LargeClosure.lean
c2dc761e497524414a18a2362c75ae1fac6f1fbbd6853d069b3f94ed3aa6bb92  lean/MathProofs/FranklHeightSix/LowWeight.lean
4ec62f9a9291ae3deccc36d1e4ce109ff8e6c78a97e2e3063361fdfd6660fa43  lean/MathProofs/FranklHeightSix/Main.lean  *
94361b458c59c4fa5477aa7327d6f77c40925d9225e4e4fc6f79a357b1e8e920  lean/MathProofs/FranklHeightSix/Minimality.lean
a0147a2f306ab29dcfb89444c25256ff4975e20fd4f77abc5be8b25629f27c80  lean/MathProofs/FranklHeightSix/SixthBand.lean  *
befee4b855cb6c91dcdf319a4688c44232a552ddaa9285fa3a5a9d86544bc085  lean/MathProofs/FranklHeightSix/SixthBand/Scalar.lean
123e2f2071c97c9a8521321b5b03f69034c334a30eebf71e4866ec8cb8afc0de  lean/MathProofs/FranklHeightSix/Small.lean
d851747fd9442ebba612e7dc23ae9b58000640e5efd160888f464e1befb2a6f1  lean/MathProofs/FranklHeightSix/Staircase.lean
93ffa5e08d217ee0d47c6e8a5cd924bb1728641e5f18b9b24b68d8d35bbfa733  lean/MathProofs/FranklHeightSix/ThirdBand.lean  *
21a5255031df1ff7a9a8f9823191427e594971eeca2731bb486d9106154d1a29  lean/MathProofs/FranklHeightSix/ThirdBand/Scalar.lean
c20f463c4f573bae6b0f6bb807c604560b27d2f0d465d096047102a8a3c424ed  lean/MathProofs/FranklHeightSix/Trim.lean
c112f70792f372c26dcbc115a9fc987d784432c37741ae9c00001cb349612bf8  lean/MathProofs/FranklHeightSix/Vaughan.lean
```

**The scope document, at `0660d9d3b`:**

```text
c19cf6d5ef68349869eee28479360f6aab2543e8d67341ffd78df117724b6d16  lean/docs/frankl-height-six-near-floor.md
```

### 20.10 Bar

| Bar item | Result |
|---|---|
| `Headline` proved, modulo only hypotheses the PR itself carries, explicitly named, with `BandRest 3` and `BandRest 4` discharged | **Not met.** It is proved from `HeightFive`, `FranklTwelve` and `VaughanThree`, all carried by the PR and named, and from `AtMostOneExtra 3` and `AtMostOneExtra 4`, which the PR does not carry: they are the gap. Half of `BandRest 3` and of `BandRest 4` is discharged, the case `(1, 1)`; the case `(2, 0)` is not. |
| Fresh build | 28 of 28 files exit 0, with warnings as errors and no messages (§20.3) |
| No `sorry`, `admit` or `native_decide` | None (§20.4) |
| `#print axioms`: standard only | Yes. 869 theorems and 109 other constants use only `propext`, `Classical.choice` and `Quot.sound` (§20.5). |
| `leanchecker` replay | 27 of 27 modules exit 0 (§20.6) |
| Paper PDF present, claiming exactly what Lean proves | Yes. `paper.pdf`, 23 pages, built from `paper.tex`. Its claims match the Lean, checked by the name check and an independent review (§20.8). |
| CI | Success on the verified Lean head, push and pull request (§20.7) |


## 21. Tranche 4: the case (2, 0) with at most one large cross union (math-formalize4-138)

**Verdict: PARTIAL (headline).** `FranklHeightSix.Headline` (`|F| ≥ 4n + 10`) is still not
proved. This tranche excludes the case `(p, q) = (2, 0)` with at most one large cross union in
both remaining bands, without using the dossier's finite checks. With standard axioms only, Lean
now also proves:
- **For `k = 3, 4`, `n ≥ 13` and at most two three-element members through each point, every
  critical pair has two distinct large cross unions** (`CriticalPair.two_large_crosses`). A cross
  union is `X ∪ Y` with `X ∈ F10` and `Y ∈ F01`; it is large when it misses at least three points.
- **`HeightFive → FranklTwelve → VaughanThree → TwoLargeCrossRest 3 → TwoLargeCrossRest 4 →
  Headline`** (`headline_of_twoLargeCrossRest`).
- **`AtMostOneExtra k ↔ TwoLargeCrossRest k`** for `k = 3, 4`, given `FranklTwelve` and
  `VaughanThree` (`atMostOneExtra_iff_twoLargeCrossRest`). The direction from `AtMostOneExtra`
  needs neither (`twoLargeCrossRest_of_atMostOneExtra`). Thus the new gap is strictly more
  restricted than the gap of §20: it assumes only the configurations with two large cross unions.

**Exact remaining gap: `TwoLargeCrossRest 3` and `TwoLargeCrossRest 4`.** Given the three named
published inputs, these are the configurations of the case `(2, 0)` of the fifth and sixth bands
in which the two extra members `E`, `E'` are both large cross unions. They may be incomparable or
nested. The dossier argues them in `INCOMPARABLE.md`, `ASYMPTOTIC.md`, `FINITE-METHOD.md`,
`NESTED-BOTH.md`, `S5-INCOMPARABLE.md` and `S5-NESTED-AND-ONE.md`, with exact censuses; those
arguments are not formalized here. Audit gap G1 is in the nested configuration and remains inside
this open gap. The three published inputs are still hypotheses, not proved in this development.

The verified Lean head is **`7d0f26461`**. The paper commit **`79302c637`** has a byte-identical
`lean/` tree (`git diff --quiet 7d0f26461 79302c637 -- lean` exits 0). The two commits leading to
the verified head are `a9a2d4b2e`, which generalizes the shared exceptional-pair facts to
`LargeCross`, and `7d0f26461`, which proves the new case and adds the reduction. The snapshot
`83fd7af0a` adds the paper source and README, and `79302c637` adds the rebuilt PDF and CONTENTS
entry.

### 21.1 Dossier transcription and statement identity

The dossier was unchanged from the audited PR source:
`git diff --quiet 3b516ac15 79302c637 -- research/dossiers/frankl-height-six-near-floor` exits 0.
The resumed lane read `s4/EXCLUDE-S4.md` ("Two exceptional F11 members (p=2)"),
`s5/EXCLUDE-S5.md` ("p=2, so q=0"), `s4/ONE-LARGE-REALIZED.md`,
`s5/S5-NESTED-AND-ONE.md` and `s4/NESTED-BOTH.md` against the Lean and paper.

The local caps, trimmed-cell sizes `R = n + k - 2`, deficit cancellation, projection quota and
trace alternatives match the dossier's definitions. The proof departs in the averaging: the local
caps give `f00(z) ≤ a_z` and `f00(z) ≤ b_z`, so `(a_z - f00(z))(b_z - f00(z)) ≥ 0` changes the
error term from `R ∑ e` to `∑ f00 e` (`avg_sum_caps`). The low weight `W ≥ 3n + 7` and the traces
through a realization then replace both Vaughan's weight bound in this case and the exact scalar
checks for `13 ≤ n ≤ 99`. The arithmetic is symbolic for every `n ≥ 13`; no census or kernel bank
is used.

The metaprogram of §19 dumped every constant's elaborated type, and every definition body, from
the fresh builds of `0660d9d3b` (§20) and `7d0f26461` (§21). It found 978 constants before and
1157 after: 906 are byte-identical in kind, module, type and body, 240 are new and 61 old names
are gone. Of the 11 type differences among common names, six are only hygiene hashes and five are
compiler-generated auxiliary renumberings. The 61 removed names are:
- 47 `ExceptionalPair` declarations or auxiliaries whose shared facts moved to `LargeCross`.
  Thirty-one have identical types and bodies after the namespace substitution and hygiene
  normalization. Five named lemmas (`avg_le`, `disjoint_Q`, `pair_le_two_of_not`, `pair_sum_le`
  and `union_eq`) drop an unnecessary `IsMinimum` premise, so their statements are stronger. The
  remaining 11 are regenerated compiler auxiliaries.
- 14 compiler-generated auxiliaries of `IsMinimum.card_ne_four_mul_add_six`, renumbered after its
  proof was split into `fifth_stair_absurd` and `fifth_one_absurd`. The theorem itself is
  byte-identical.

In particular, all previous public endpoints keep their statements. The dump comparison explicitly
confirmed this for `tian_bound`, `floor_bound`, `third_band_bound`, `fourth_band_bound`,
`fifth_band_bound`, `headline_of_bandRests`, `headline_of_bandRest`,
`headline_of_atMostOneExtra`, `headline_of_lastTwoBandsExcluded`,
`headline_of_remainingBandsExcluded`, `IsMinimum.card_ne_four_mul_add_two`,
`IsMinimum.card_ne_four_mul_add_four`, `IsMinimum.card_ne_four_mul_add_six`,
`IsMinimum.card_ne_four_mul_add_eight` and `IsMinimum.card_ne_four_mul_add_eight_of_triples`.
The prior public endpoints and hypothesis definitions are unchanged.

The fresh dump of this resume is byte-identical to the one taken by the stopped Claude lane:
`cmp /tmp/math-verify-138-kimi/dump.tsv <Claude-scratch>/dumps/7d0f26461.tsv` exits 0. Its
sha256 is `792a4e765b6f064fddf1d1fb2c3b7b378fabb256f387f7c02efa1c3f1dd4964e`.

### 21.2 Commands and exit codes

Here `$SP` is `/tmp/math-verify-138-kimi`, `$TOOLS` is the stopped lane's `scratchpad/tools`, and
`$OUT` is `$SP/build`, which did not exist before the fresh build.

| Check | Command | Exit |
|---|---|---|
| Export | `git archive 7d0f26461 lean/MathProofs/FranklHeightSix lean/MathProofs/FranklHeightSix.lean \| tar -x -C $SP/tree` | 0 |
| Fresh build | `python3 -I $TOOLS/fresh_build.py $SP/tree/lean $OUT` | 0 for each of 31 files; final status 0 |
| Axioms | `$TOOLS/run_lean.sh $OUT $TOOLS/Axioms.lean` | 0 |
| `leanchecker` | `python3 -I $TOOLS/leanchecker_all.py $SP/tree/lean $OUT` | 0 for each of 30 modules; final status 0 |
| Type dump | `DUMP_OUT=$SP/dump.tsv $TOOLS/run_lean.sh $OUT $TOOLS/Dump.lean` | 0 (1,157 constants) |
| Dump replay comparison | `cmp $SP/dump.tsv <Claude-scratch>/dumps/7d0f26461.tsv` | 0 |
| Forbidden tokens | the scan of §18.4 on the exported tree | 1 (no match) |
| Dossier | `git diff --quiet 3b516ac15 79302c637 -- research/dossiers/frankl-height-six-near-floor` | 0 |
| Lean tree | `git diff --quiet 7d0f26461 79302c637 -- lean` | 0 |
| Scalar audit | `python3 -I <Claude-scratch>/t4/paper_arith.py` | 0; every identity and positivity check true |
| Scalar certificate | `python3 -I <Claude-scratch>/t4/cert.py` | 0; no failure through `n = 1500`, large-`n` checks true |
| Paper names | `python3 -I $TOOLS/namecheck.py paper.tex $SP/dump.tsv` | 0 |
| Paper | the Tectonic command of §15, twice into `$SP/paper1` and `$SP/paper2`, then `cmp` | 0, 0, 0 |
| PDF structure | `qpdf --check $SP/paper1/paper.pdf` | 0 |
| PDF rendering | `pdftoppm -png -r 80 $SP/paper1/paper.pdf $SP/pages/p` | 0 (28 pages) |
| CI | `gh run watch <run> --exit-status`, for each run of §21.7 | 0, 0 |

All Lean steps used the shared lock `/home/derekblair/projects/math/math-proofs/.git/lean-build.lock`.
There was more than 100 GB free throughout. The build used the pinned Lean 4.35.0 and the read-only
Mathlib `56a00585` oleans, as in §5.

### 21.3 Fresh build

The source was the commit export of §21.2. Every module was compiled into the empty `$OUT`, one at
a time in import order, with `lean -DwarningAsError=true` and `MemoryMax=16G`. No module printed
any message. The script ended with `FRESH_BUILD_STATUS=0`.

| Module (`lean/MathProofs/…`) | Lines | Exit | Wall time (s) | Max RSS (MiB) |
|---|---:|---:|---:|---:|
| `FranklHeightSix/Basic.lean` | 160 | 0 | 0.7 | 1730 |
| `FranklHeightSix/Height.lean` | 231 | 0 | 0.7 | 1759 |
| `FranklHeightSix/Deletion.lean` | 100 | 0 | 0.6 | 1722 |
| `FranklHeightSix/Small.lean` | 158 | 0 | 0.6 | 1734 |
| `FranklHeightSix/Minimality.lean` | 234 | 0 | 0.7 | 1761 |
| `FranklHeightSix/LargeClosure.lean` | 171 | 0 | 0.8 | 1737 |
| `FranklHeightSix/Staircase.lean` | 231 | 0 | 0.8 | 1760 |
| `FranklHeightSix/CrossBound.lean` | 232 | 0 | 0.7 | 1756 |
| `FranklHeightSix/LowWeight.lean` | 141 | 0 | 0.8 | 1763 |
| `FranklHeightSix/Floor.lean` | 167 | 0 | 0.9 | 1873 |
| `FranklHeightSix/Trim.lean` | 167 | 0 | 0.8 | 1867 |
| `FranklHeightSix/Vaughan.lean` | 63 | 0 | 0.6 | 1847 |
| `FranklHeightSix/Band/Basic.lean` | 300 | 0 | 0.9 | 1878 |
| `FranklHeightSix/Band/ExceptionalPair.lean` | 810 | 0 | 1.6 | 1927 |
| `FranklHeightSix/Band/OneOne/Scalar.lean` | 275 | 0 | 2.2 | 1894 |
| `FranklHeightSix/Band/OneOne.lean` | 418 | 0 | 1.7 | 1948 |
| `FranklHeightSix/Band/TwoZero/Scalar.lean` | 203 | 0 | 4.7 | 1857 |
| `FranklHeightSix/Band/TwoZero.lean` | 412 | 0 | 1.4 | 1919 |
| `FranklHeightSix/FourthBand/Scalar.lean` | 182 | 0 | 2.7 | 1836 |
| `FranklHeightSix/FifthBand/Scalar.lean` | 128 | 0 | 2.5 | 1803 |
| `FranklHeightSix/Band/Exceptional.lean` | 299 | 0 | 1.2 | 1904 |
| `FranklHeightSix/Band/Regular.lean` | 255 | 0 | 1.3 | 1921 |
| `FranklHeightSix/ThirdBand/Scalar.lean` | 100 | 0 | 1.2 | 1795 |
| `FranklHeightSix/ThirdBand.lean` | 62 | 0 | 0.8 | 1872 |
| `FranklHeightSix/FourthBand.lean` | 61 | 0 | 0.8 | 1876 |
| `FranklHeightSix/FifthBand.lean` | 98 | 0 | 0.9 | 1886 |
| `FranklHeightSix/SixthBand/Scalar.lean` | 119 | 0 | 5.2 | 1804 |
| `FranklHeightSix/SixthBand.lean` | 121 | 0 | 1.0 | 1901 |
| `FranklHeightSix/LastBands.lean` | 133 | 0 | 1.1 | 1906 |
| `FranklHeightSix/Main.lean` | 301 | 0 | 0.7 | 1879 |
| `FranklHeightSix.lean` (umbrella) | 71 | 0 | 0.5 | 1835 |
| **Total** | **6,403** | | | |

### 21.4 Forbidden tokens and layout

The scan of §18.4 on the exported tree finds no `sorry`, `admit`, `native_decide`, `axiom`,
`implemented_by`, `extern`, `unsafe`, `maxHeartbeats`, `skipKernelTC` or `decide +kernel`; the scan
exits 1 (no match). The only `decide` is the plain finite one at `LowWeight.lean:69`. The only
`set_option` lines are the nine local `set_option hygiene false in` declarations in
`Band/ExceptionalPair.lean`. No line is longer than 100 characters, no line has trailing whitespace
and no file has a tab.

### 21.5 Axioms (verbatim, from the fresh build)

The metaprogram enumerated every constant of the 30 modules, including compiler-generated
auxiliaries, and collected its axioms. It then ran `#print axioms` on 80 main theorems. Every one
lists exactly the standard three. The program exited 0 and printed:

```text
modules: 30; theorems: 1029; other constants: 128
axioms used (union, sorted): [Classical.choice, Quot.sound, propext]
constants with a non-standard axiom: 0 []
'FranklHeightSix.tian_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.floor_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.third_band_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.fourth_band_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.fifth_band_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_bandRests' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.bandRests_of_lastTwoBandsExcluded' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_lastTwoBandsExcluded' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.remainingBandsExcluded_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_remainingBandsExcluded' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.IsMinimum.card_ne_four_mul_add_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.IsMinimum.card_ne_four_mul_add_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.IsMinimum.four_mul_add_six_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.IsMinimum.card_ne_four_mul_add_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.IsMinimum.card_ne_four_mul_add_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.Counterexample.thirteen_le_ground' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.fifth_case_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.BandPair.not_caseD' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.top_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.Exceptional.bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.ExceptionalPair.trace_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.hard_case_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.fourth_case_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.trace_key' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.BandPair.not_caseA' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.BandPair.not_caseB' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.BandPair.not_caseC' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_bandRest' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.bandRest_four_of_sixthBandRest' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.fifthBandRest_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.IsMinimum.card_ne_four_mul_add_eight_of_triples' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FranklHeightSix.BandPair.sixth_one_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.BandPair.sixth_stair_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.sixth_case_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.top_weight_of_triples' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.four_le_card_ground' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.Counterexample.card_triples_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.Counterexample.insert_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.IsMinimum.cell00_triple_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.IsMinimum.cell00_triple_weight_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.CriticalPair.avoid_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.Exceptional.bounds_of_inside' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.Exceptional.exists_inside_of_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_atMostOneExtra' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.bandRest_iff_atMostOneExtra' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.bandRest_of_atMostOneExtra' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.atMostOneExtra_of_bandRest' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.CriticalPair.card_add_le_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.BandPair.one_one_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.BandPair.one_one_small' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.one_one_case_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.OneOne.bounds_of_inside' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.OneOne.exists_inside' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.OneOne.avg_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.OneOne.avg_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.OneOne.point_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.OneOne.quota' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.LargeCross.heightLE_D00_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.ExceptionalPair.principal_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.LargeCross.wout_ge_top' depends on axioms: [propext, Classical.choice, Quot.sound]
FranklHeightSix.headline_of_atMostOneExtra : FranklHeightSix.HeightFive →
  FranklHeightSix.FranklTwelve →
    FranklHeightSix.VaughanThree →
      FranklHeightSix.AtMostOneExtra 3 → FranklHeightSix.AtMostOneExtra 4 → FranklHeightSix.Headline
@FranklHeightSix.CriticalPair.card_add_le_of_le : ∀ {α : Type u_1} [inst : DecidableEq α] {F : Finset (Finset α)}
  {x y : α} {k : ℕ},
  FranklHeightSix.CriticalPair F x y k →
    FranklHeightSix.IsMinimum 6 F →
      3 ≤ k →
        k ≤ 4 →
          13 ≤ (FranklHeightSix.ground F).card →
            (∀ (a : α), {A ∈ F | A.card = 3 ∧ a ∈ A}.card ≤ 2) →
              {A ∈ F | x ∈ A ∧ y ∈ A}.card ≤ (FranklHeightSix.ground F).card →
                {A ∈ F | x ∈ A ∧ y ∈ A}.card + {A ∈ F | x ∉ A ∧ y ∉ A}.card ≤ 2 * (FranklHeightSix.ground F).card
def FranklHeightSix.AtMostOneExtra : ℕ → Prop :=
fun k =>
  ∀ (F : Finset (Finset ℕ)),
    FranklHeightSix.IsMinimum 6 F →
      ∀ (x y : ℕ), FranklHeightSix.CriticalPair F x y k → {A ∈ F | x ∈ A ∧ y ∈ A}.card ≤ (FranklHeightSix.ground F).card
'FranklHeightSix.headline_of_twoLargeCrossRest' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.atMostOneExtra_iff_twoLargeCrossRest' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.atMostOneExtra_of_twoLargeCrossRest' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.twoLargeCrossRest_of_atMostOneExtra' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.CriticalPair.two_large_crosses' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.CriticalPair.exists_twoZero' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.CriticalPair.ground_lt_both' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.IsMinimum.freq_avoid_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.two_large' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.exists_large' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.not_only_large' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.two_zero_case_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.two_zero_small_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.avg_sum_caps' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.LargeCross.trace_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.LargeCross.split' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.ExceptionalPair.toLargeCross' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.BandPair.fifth_stair_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.BandPair.fifth_one_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
FranklHeightSix.headline_of_twoLargeCrossRest : FranklHeightSix.HeightFive →
  FranklHeightSix.FranklTwelve →
    FranklHeightSix.VaughanThree →
      FranklHeightSix.TwoLargeCrossRest 3 → FranklHeightSix.TwoLargeCrossRest 4 → FranklHeightSix.Headline
@FranklHeightSix.CriticalPair.two_large_crosses : ∀ {α : Type u_1} [inst : DecidableEq α] {F : Finset (Finset α)}
  {x y : α} {k : ℕ},
  FranklHeightSix.CriticalPair F x y k →
    FranklHeightSix.IsMinimum 6 F →
      3 ≤ k →
        k ≤ 4 →
          13 ≤ (FranklHeightSix.ground F).card →
            (∀ (a : α), {A ∈ F | A.card = 3 ∧ a ∈ A}.card ≤ 2) →
              ∃ X₁ ∈ {A ∈ F | x ∈ A ∧ y ∉ A},
                ∃ Y₁ ∈ {A ∈ F | x ∉ A ∧ y ∈ A},
                  ∃ X₂ ∈ {A ∈ F | x ∈ A ∧ y ∉ A},
                    ∃ Y₂ ∈ {A ∈ F | x ∉ A ∧ y ∈ A},
                      X₁ ∪ Y₁ ≠ X₂ ∪ Y₂ ∧
                        3 ≤ (FranklHeightSix.ground F \ (X₁ ∪ Y₁)).card ∧
                          3 ≤ (FranklHeightSix.ground F \ (X₂ ∪ Y₂)).card
def FranklHeightSix.TwoLargeCrossRest : ℕ → Prop :=
fun k =>
  ∀ (F : Finset (Finset ℕ)),
    FranklHeightSix.IsMinimum 6 F →
      ∀ (x y : ℕ),
        FranklHeightSix.CriticalPair F x y k →
          ∀ X₁ ∈ {A ∈ F | x ∈ A ∧ y ∉ A},
            ∀ Y₁ ∈ {A ∈ F | x ∉ A ∧ y ∈ A},
              ∀ X₂ ∈ {A ∈ F | x ∈ A ∧ y ∉ A},
                ∀ Y₂ ∈ {A ∈ F | x ∉ A ∧ y ∈ A},
                  X₁ ∪ Y₁ ≠ X₂ ∪ Y₂ →
                    3 ≤ (FranklHeightSix.ground F \ (X₁ ∪ Y₁)).card →
                      3 ≤ (FranklHeightSix.ground F \ (X₂ ∪ Y₂)).card →
                        {A ∈ F | x ∈ A ∧ y ∈ A}.card ≤ (FranklHeightSix.ground F).card
```

The definitions `AtMostOneExtra` and `TwoLargeCrossRest` are propositions, so they have no
`#print axioms` line. The displayed types confirm the exact hypotheses and the exact remaining gap.

### 21.6 `leanchecker` replay

This uses the setup of §8, one run per module, against the fresh output of §21.3. No run printed
any output. The script ended with `LEANCHECKER_STATUS=0`.

| Module (`MathProofs.FranklHeightSix.…`) | Exit | Wall time (s) | Max RSS (MiB) |
|---|---:|---:|---:|
| `Basic` | 0 | 1.1 | 1445 |
| `Height` | 0 | 1.1 | 1454 |
| `Deletion` | 0 | 1.0 | 1447 |
| `Small` | 0 | 1.1 | 1447 |
| `Minimality` | 0 | 1.1 | 1449 |
| `LargeClosure` | 0 | 1.0 | 1449 |
| `Staircase` | 0 | 1.2 | 1453 |
| `CrossBound` | 0 | 1.1 | 1463 |
| `LowWeight` | 0 | 1.1 | 1474 |
| `Floor` | 0 | 1.1 | 1561 |
| `Trim` | 0 | 1.1 | 1553 |
| `Vaughan` | 0 | 1.1 | 1555 |
| `Band.Basic` | 0 | 1.2 | 1556 |
| `Band.ExceptionalPair` | 0 | 1.2 | 1556 |
| `Band.OneOne.Scalar` | 0 | 1.7 | 1467 |
| `Band.OneOne` | 0 | 2.5 | 2846 |
| `Band.TwoZero.Scalar` | 0 | 1.3 | 1474 |
| `Band.TwoZero` | 0 | 1.8 | 2404 |
| `FourthBand.Scalar` | 0 | 1.3 | 1464 |
| `FifthBand.Scalar` | 0 | 1.2 | 1468 |
| `Band.Exceptional` | 0 | 1.3 | 1559 |
| `Band.Regular` | 0 | 1.5 | 1560 |
| `ThirdBand.Scalar` | 0 | 1.2 | 1463 |
| `ThirdBand` | 0 | 1.6 | 2207 |
| `FourthBand` | 0 | 1.7 | 2464 |
| `FifthBand` | 0 | 1.7 | 2359 |
| `SixthBand.Scalar` | 0 | 1.2 | 1469 |
| `SixthBand` | 0 | 1.8 | 2362 |
| `LastBands` | 0 | 1.4 | 1573 |
| `Main` | 0 | 1.1 | 1570 |

### 21.7 CI

`lean/Mathproofs.lean` imports `MathProofs.FranklHeightSix` (line 58), and the umbrella reaches all
30 modules: the axiom metaprogram imports only the umbrella and enumerates exactly those modules.
Every CI run is "Lean Action CI".

| Head | Run (push) | Run (pull_request) | Result |
|---|---|---|---|
| `79302c637` (paper and PDF) | 48737300809 | 48737306214 | success, success |

The PR was still open and a draft when these runs started. It was not merged, taken out of draft
or commented on.

### 21.8 Paper

**Title.** *Minimum height-six Frankl counterexamples: four size bands and a reduction of the last
two* (draft, 10 December 2026), unchanged. Its source, PDF, README and the root `CONTENTS.md` entry
all describe the same result and the same gap.

**What changed.** A new §12 proves the case `(2, 0)` with at most one large cross union: the
reduction to that case, local caps, trimmed averaging with caps, existence of a large cross union,
the shared `LargeCross` facts, traces, nested extra members, the projection quota, the integer
facts (Z1)–(Z6), their symbolic refutation for every `n ≥ 13`, and the two-large-union theorem.
Section 13 adds `TwoLargeCrossRest`, its equivalence with `AtMostOneExtra`, and
`headline_of_twoLargeCrossRest`. The abstract, Table 1, §1, §14, §15 and §16 describe the smaller
gap. The scope document and README make the same claims. No passage claims the PR's headline.

**Mathematical review.** The resumed lane read §12–§13 against `LastBands.lean`, `TwoZero.lean`,
`TwoZero/Scalar.lean`, `Trim.lean`, `ExceptionalPair.lean`, `FifthBand.lean`, `SixthBand.lean` and
`Main.lean`, and against the dossier passages of §21.1. It checked the structural steps and all
(Z1)–(Z6) fields. The exact Python audit `paper_arith.py` verified the quota and atomic elimination
identities, every displayed polynomial identity, the positivity claims for `13 ≤ n < 2000`, the
`b ≥ 4` quota expressions for `13 ≤ n < 600` and `4 ≤ b < 60`, the `d` slope and the nonnegativity
of the multipliers. It exited 0 with every check true. A second certificate script checked the
same case inequalities through `n = 1500` and its large-`n` guards, with no failure. The new proof
uses no finite arithmetic check.

**Name check.** `namecheck.py` extracted 245 distinct `\lean{…}` names and compared them with the
1,157 constants of the fresh dump, allowing a namespace prefix: 227 match, 14 are not declarations
(the axiom names, commands, scanned tokens and commit names), and four have no match as expected.
Those four are `proper_fiber_cap`, a theorem in the dossier's `s4/DeficitTwo.lean`, and the scalar
parameters `W`, `Wt` and `Wb`.

**Build.** Tectonic 0.17.0, offline with its cached bundle, using the command of §15 and
`SOURCE_DATE_EPOCH=1796860800`. Two fresh output directories produced byte-identical PDFs; both
builds and `cmp` exited 0. The log has 0 overfull boxes and 0 undefined references. The only four
underfull lines are the same four as in §20.8. `qpdf --check` exited 0, and a JSON check found no
annotation rectangle outside its page.

**PDF.** 28 pages, US letter, PDF 1.5, 241,420 bytes, not encrypted. `pdffonts` lists 22 fonts, all
embedded. The source is ASCII only. All 28 pages were rendered at 80 dpi and inspected: the new
§12–§16 pages and the status table were viewed directly, and the other pages were checked in
contact sheets. There is no clipping, overlap, missing glyph or blank page.

**Digests (sha256).**

```text
521f21ba7b665f09e0324efcf5dfa9be4f7d096bbef112cc3b2a3c6cbd884931  paper.pdf
89d19191b5ee074f2303dc4811def90d438329b86556de8da3e07f2e2563fe3f  paper.tex
d1d6e79e16b6a0128b22d92f7b430f4e5cbf84ef2a1b505e971edc4a346c4814  README.md
```

### 21.9 Files (sha256)

The Lean files below are byte-identical at `7d0f26461` and `79302c637`.

```text
e2bd34d0475a44836848ead34a494b678425fd60206387e5088f8710cd91b95c  lean/MathProofs/FranklHeightSix.lean
889c1f83ba7025164ec845ed2fa3903de63b053a168a887c098512f41bfc1e8b  lean/MathProofs/FranklHeightSix/Band/Basic.lean
5bd5c6cb3175bdeead1a0fbeff57fe001f660b87bd224f955c36dbac48fe1870  lean/MathProofs/FranklHeightSix/Band/Exceptional.lean
20608cb03e868fb40f7df98f57d1c8a3b27513d5a9ed1f8e72964c022e3118a5  lean/MathProofs/FranklHeightSix/Band/ExceptionalPair.lean
c0e823e58a8891c58490ede9deeb562f5c84f7ab594003681f6c48a30db86433  lean/MathProofs/FranklHeightSix/Band/OneOne.lean
95d1234075de440fc568591b9eb6fc3320cf52c8c150ee635beec709f9615f6d  lean/MathProofs/FranklHeightSix/Band/OneOne/Scalar.lean
d31b41f83f4f4d3f0f19e996d19a2817da60a8d685e9b70203a715168d8a70fa  lean/MathProofs/FranklHeightSix/Band/Regular.lean
15db69ab666f98452df938f473c87c60681e1981031061202f636abf6c864feb  lean/MathProofs/FranklHeightSix/Band/TwoZero.lean
64013667470e563a41c21c98bc0a730911198f4bdb7b3e1bfb80a445aeae5e2c  lean/MathProofs/FranklHeightSix/Band/TwoZero/Scalar.lean
d82e76f5dae47337757c6e42fc33e79c5647bfce4acd9e458190d5c3179db0be  lean/MathProofs/FranklHeightSix/Basic.lean
780179a09aa32eabdfd7599a50025618c89bbdd875b3dc62802f06551c228001  lean/MathProofs/FranklHeightSix/CrossBound.lean
6c84dfdd648cbd832eb64f0fd0e6bb071fd5aa85ecc920722eb7754ba222cd8b  lean/MathProofs/FranklHeightSix/Deletion.lean
77d51b423c21156d2c91fc00c70863f2bf75ddaf0f12f3773778c210241c135e  lean/MathProofs/FranklHeightSix/FifthBand.lean
7e8c64dbeb3f68a4ea53ea171907eb33a405f5adcf579def4d0aa4bfd563db78  lean/MathProofs/FranklHeightSix/FifthBand/Scalar.lean
36a7728bdc411103dd10d548fc79314b9866f9dac04cbf8c4e4b6e51afb80208  lean/MathProofs/FranklHeightSix/Floor.lean
07eb21b2087a922376b3ef488f9e4b82fc01f6e491e6e21d9a8a902370cec560  lean/MathProofs/FranklHeightSix/FourthBand.lean
7d3c3d762c7a6b4da43ca93675168b3ecde2c8356488abf9b23b70c8272a8933  lean/MathProofs/FranklHeightSix/FourthBand/Scalar.lean
51934f694a93c32ed0a116f536efe955b9a5a44709280edf0fe3704ad4d626c4  lean/MathProofs/FranklHeightSix/Height.lean
55c00fbe8b7292b2e7f5a58e5bc7f3f83ae5bc240aee56905217426fea4a51f8  lean/MathProofs/FranklHeightSix/LargeClosure.lean
88a251d47630ea2400ece00a5b44c2dd88756ed6e321aaf60c5f3a9bd32f1f9f  lean/MathProofs/FranklHeightSix/LastBands.lean
c2dc761e497524414a18a2362c75ae1fac6f1fbbd6853d069b3f94ed3aa6bb92  lean/MathProofs/FranklHeightSix/LowWeight.lean
00f5e97982e65e02cc615f813bac4f52657647f670cdbb18a4c891bccf9802ad  lean/MathProofs/FranklHeightSix/Main.lean
94361b458c59c4fa5477aa7327d6f77c40925d9225e4e4fc6f79a357b1e8e920  lean/MathProofs/FranklHeightSix/Minimality.lean
80aa97191842dc3e6db2041e5240256c8dedb6bb40d5eb77c3db5306600b4936  lean/MathProofs/FranklHeightSix/SixthBand.lean
befee4b855cb6c91dcdf319a4688c44232a552ddaa9285fa3a5a9d86544bc085  lean/MathProofs/FranklHeightSix/SixthBand/Scalar.lean
123e2f2071c97c9a8521321b5b03f69034c334a30eebf71e4866ec8cb8afc0de  lean/MathProofs/FranklHeightSix/Small.lean
d851747fd9442ebba612e7dc23ae9b58000640e5efd160888f464e1befb2a6f1  lean/MathProofs/FranklHeightSix/Staircase.lean
93ffa5e08d217ee0d47c6e8a5cd924bb1728641e5f18b9b24b68d8d35bbfa733  lean/MathProofs/FranklHeightSix/ThirdBand.lean
21a5255031df1ff7a9a8f9823191427e594971eeca2731bb486d9106154d1a29  lean/MathProofs/FranklHeightSix/ThirdBand/Scalar.lean
e5e0e3779c6432bc49ba932cc429b79f3de5f24e8a571b3b4f5c26c515b41393  lean/MathProofs/FranklHeightSix/Trim.lean
c112f70792f372c26dcbc115a9fc987d784432c37741ae9c00001cb349612bf8  lean/MathProofs/FranklHeightSix/Vaughan.lean
03e505d1f3377cd7c0d0930449ed77571a40a4b6b518d11cf46f32336fdf364b  lean/docs/frankl-height-six-near-floor.md
```

### 21.10 Bar

| Bar item | Result |
|---|---|
| `Headline` proved modulo only the PR-carried named hypotheses | **Not met.** It is proved from the PR-carried `HeightFive`, `FranklTwelve` and `VaughanThree`, plus `TwoLargeCrossRest 3` and `TwoLargeCrossRest 4`, which remain the exact gap. `AtMostOneExtra 3` and `AtMostOneExtra 4` of §20 are reduced to these two more restricted hypotheses. |
| `BandRest 3` and `BandRest 4` discharged | **Not met.** Their `(1, 1)` cases were discharged in §20. Of their `(2, 0)` cases, this tranche discharges every configuration with at most one large cross union. The configurations with two remain. |
| Fresh build | 31 of 31 files exit 0, with warnings as errors and no messages (§21.3) |
| No `sorry`, `admit` or `native_decide` | None (§21.4) |
| `#print axioms`: standard only | Yes. 1,029 theorems and 128 other constants use only `propext`, `Classical.choice` and `Quot.sound`; all 80 printed theorem audits agree (§21.5). |
| `leanchecker` replay | 30 of 30 modules exit 0 (§21.6) |
| Paper PDF present, claiming exactly what Lean proves | Yes. `paper.pdf`, 28 pages, built twice identically from `paper.tex`; names and mathematical claims checked (§21.8). |
| CI | Success on the paper commit, push and pull request (§21.7) |


## 22. Tranche 5: nested gaps of at least five (math-formalize5-138)

**Verdict: PARTIAL (headline).** `FranklHeightSix.Headline` (`|F| ≥ 4n + 10`) is still not
proved. This tranche excludes nested gaps of at least five between the two extra members of a
`TwoZero` pair, without weighted pairing or finite checks. With standard axioms only, Lean now
also proves:
- **If `E' ⊂ E` and the smaller member `E'` is realized as a large cross union, then
  `|E \ E'| ≤ 4`** (`TwoZero.nested_gap_five_absurd`).
- **Every `TwoZero` pair is incomparable or has nested gap at most four**
  (`TwoZero.nestedGapSmall`, with the side condition `TwoZero.NestedGapSmall`).
- **`HeightFive → FranklTwelve → VaughanThree → ResidualLargeCrossRest 3 →
  ResidualLargeCrossRest 4 → Headline`** (`headline_of_residualLargeCrossRest`).
- **`TwoLargeCrossRest k ↔ ResidualLargeCrossRest k`** for `k = 3, 4`, given `FranklTwelve` and
  `VaughanThree` (`twoLargeCrossRest_iff_residualLargeCrossRest`). The forward implication needs
  only `FranklTwelve` (`residualLargeCrossRest_of_twoLargeCrossRest`).

**Exact remaining gap: `ResidualLargeCrossRest 3` and `ResidualLargeCrossRest 4`.** These are the
incomparable and small-gap configurations of the fifth and sixth bands. The dossier argues them in
`INCOMPARABLE.md`, `ASYMPTOTIC.md`, `FINITE-METHOD.md`, `NESTED-BOTH.md`,
`S5-INCOMPARABLE.md` and `S5-NESTED-AND-ONE.md`, with exact censuses; those arguments are not
formalized here. Audit gap G1 is in the nested small-gap configuration and remains open. The three
published inputs remain hypotheses, and the headline itself remains unproved.

The verified Lean head is **`eebc15f6d`**. The paper commit **`78fc7442e`** has a byte-identical
Lean tree (`git diff --quiet eebc15f6d 78fc7442e -- lean/MathProofs/FranklHeightSix lean/MathProofs/FranklHeightSix.lean` exits 0). The verified Lean commit adds
`Band/NestedGap.lean`, `Band/NestedGap/Scalar.lean` and the residual reduction, and updates the
umbrella and scope documentation.

### 22.1 Dossier transcription and statement identity

The dossier was unchanged from the audited PR source:
`git diff --quiet 3b516ac15 78fc7442e -- research/dossiers/frankl-height-six-near-floor` exits 0.
The resumed lane read `INCOMPARABLE.md`, `ASYMPTOTIC.md`, `FINITE-METHOD.md`, `NESTED-BOTH.md`,
`S5-INCOMPARABLE.md` and `S5-NESTED-AND-ONE.md` against the remaining configurations.

For the nested gap `Q = E \ E'`, every active row `A` (one not contained in `E'`) makes `E' ∪ A`
either the other extra member `E` or a staircase member. In the first case it contains every gap
point; in the second it misses at most two, by the cross-complement bound. Each gap point has
three-cell frequency at most `r + 3` (`BandPair.point` and `stair_subset_both`). Double counting
therefore gives `(K - 2)(A + B + C) ≤ K(r + 3)` for `K = |Q|`.

The nested chain `E' ⊂ E ⊂ C_a ⊂ U` gives height two below `E'`, hence `d ≤ 1` and
`u + v + l ≤ n` (`heightLE_of_nested`, `card_D00_nested_le_one`, `sides_of_nested`). Since the
`00` cell has `n + 1` rows and each original single cell has `r = n + k - 1` rows, the active count
is at least `2r + 1 + l - d ≥ 2r + 3`. This contradicts `K ≥ 5` for every `n ≥ 13` and `k = 3, 4`
(`nested_gap_arith`). The dossier instead retains at least `⌈K/2⌉ ≥ 3` weighted points by removing
the lower coordinates of attached pairs. The Lean proof uses all `K` points and no weighted pairing,
no Vaughan weight bound in this step and no finite check.

The type-dump comparison against the verified tranche-4 dump found **1,157 identical old constants,
39 new constants and no removed or changed constants**. In particular all previous endpoints and
hypothesis definitions are unchanged, including `Headline`, `HeightFive`, `FranklTwelve`,
`VaughanThree`, `BandRest`, `AtMostOneExtra` and `TwoLargeCrossRest`.

### 22.2 Commands and exit codes

Here `$SP` is `/tmp/math-verify-138-kimi/t5`, `$TOOLS` is the earlier `scratchpad/tools`, and `$OUT`
is `$SP/build`, which did not exist before the fresh build.

| Check | Command | Exit |
|---|---|---|
| Export | `git archive eebc15f6d lean/MathProofs/FranklHeightSix lean/MathProofs/FranklHeightSix.lean \| tar -x -C $SP/tree` | 0 |
| Fresh build | `python3 -I $TOOLS/fresh_build.py $SP/tree/lean $OUT` | 0 for each of 33 files; final status 0 |
| Axioms | `$TOOLS/run_lean.sh $OUT $SP/Axioms.lean` | 0 |
| `leanchecker` | `python3 -I $TOOLS/leanchecker_all.py $SP/tree/lean $OUT` | 0 for each of 32 modules; final status 0 |
| Type dump | `DUMP_OUT=$SP/dump.tsv $TOOLS/run_lean.sh $OUT $TOOLS/Dump.lean` | 0 (1,196 constants) |
| Statement comparison | Python comparison of `$SP/dump.tsv` with the tranche-4 dump | 0 differences among old constants |
| Forbidden tokens | the scan of §18.4 on the exported tree | 1 (no match) |
| Dossier | `git diff --quiet 3b516ac15 78fc7442e -- research/dossiers/frankl-height-six-near-floor` | 0 |
| Lean tree | `git diff --quiet eebc15f6d 78fc7442e -- lean/MathProofs/FranklHeightSix lean/MathProofs/FranklHeightSix.lean` | 0 |
| Paper names | `python3 -I $TOOLS/namecheck.py paper.tex $SP/dump.tsv` | 0 |
| Paper | the Tectonic command of §15, twice into `$SP/paper1` and `$SP/paper2`, then `cmp` | 0, 0, 0 |
| PDF structure | `qpdf --check $SP/paper1/paper.pdf` | 0 |
| PDF rendering | `pdftoppm -png -r 80 $SP/paper1/paper.pdf $SP/pages-final2/p` | 0 (29 pages) |
| CI | `gh run watch <run> --exit-status`, for each run of §22.7 | 0, 0, 0, 0 |

All Lean steps used the shared lock `/home/derekblair/projects/math/math-proofs/.git/lean-build.lock`.
There was more than 100 GB free throughout. The build used pinned Lean 4.35.0 and the read-only
Mathlib `56a00585` oleans, as in §5.

### 22.3 Fresh build

The source was the commit export of §22.2. Every module was compiled into the empty `$OUT`, one at
a time in import order, with `lean -DwarningAsError=true` and `MemoryMax=16G`. No module printed
any message. The script ended with `FRESH_BUILD_STATUS=0`.

| Module (`lean/MathProofs/…`) | Lines | Exit | Wall time (s) | Max RSS (MiB) |
|---|---:|---:|---:|---:|
| `FranklHeightSix/Band/TwoZero/Scalar.lean` | 203 | 0 | 4.4 | 1846 |
| `FranklHeightSix/Band/NestedGap/Scalar.lean` | 39 | 0 | 1.2 | 1760 |
| `FranklHeightSix/Basic.lean` | 160 | 0 | 0.6 | 1734 |
| `FranklHeightSix/Height.lean` | 231 | 0 | 0.6 | 1752 |
| `FranklHeightSix/Deletion.lean` | 100 | 0 | 0.6 | 1722 |
| `FranklHeightSix/Small.lean` | 158 | 0 | 0.6 | 1733 |
| `FranklHeightSix/Minimality.lean` | 234 | 0 | 0.7 | 1760 |
| `FranklHeightSix/LargeClosure.lean` | 171 | 0 | 0.7 | 1737 |
| `FranklHeightSix/Staircase.lean` | 231 | 0 | 0.8 | 1758 |
| `FranklHeightSix/CrossBound.lean` | 232 | 0 | 0.7 | 1757 |
| `FranklHeightSix/LowWeight.lean` | 141 | 0 | 0.7 | 1760 |
| `FranklHeightSix/Floor.lean` | 167 | 0 | 0.9 | 1877 |
| `FranklHeightSix/Trim.lean` | 167 | 0 | 0.8 | 1868 |
| `FranklHeightSix/Vaughan.lean` | 63 | 0 | 0.7 | 1844 |
| `FranklHeightSix/Band/Basic.lean` | 300 | 0 | 1.0 | 1875 |
| `FranklHeightSix/Band/ExceptionalPair.lean` | 810 | 0 | 1.6 | 1933 |
| `FranklHeightSix/Band/TwoZero.lean` | 413 | 0 | 1.4 | 1910 |
| `FranklHeightSix/Band/NestedGap.lean` | 379 | 0 | 1.0 | 1901 |
| `FranklHeightSix/Band/OneOne/Scalar.lean` | 275 | 0 | 2.2 | 1896 |
| `FranklHeightSix/Band/OneOne.lean` | 418 | 0 | 1.7 | 1949 |
| `FranklHeightSix/FourthBand/Scalar.lean` | 182 | 0 | 2.6 | 1836 |
| `FranklHeightSix/FifthBand/Scalar.lean` | 128 | 0 | 2.5 | 1803 |
| `FranklHeightSix/Band/Exceptional.lean` | 299 | 0 | 1.2 | 1904 |
| `FranklHeightSix/Band/Regular.lean` | 255 | 0 | 1.2 | 1924 |
| `FranklHeightSix/ThirdBand/Scalar.lean` | 100 | 0 | 1.2 | 1804 |
| `FranklHeightSix/ThirdBand.lean` | 62 | 0 | 0.8 | 1873 |
| `FranklHeightSix/FourthBand.lean` | 61 | 0 | 0.8 | 1874 |
| `FranklHeightSix/FifthBand.lean` | 98 | 0 | 0.9 | 1885 |
| `FranklHeightSix/SixthBand/Scalar.lean` | 119 | 0 | 5.1 | 1806 |
| `FranklHeightSix/SixthBand.lean` | 121 | 0 | 1.0 | 1912 |
| `FranklHeightSix/LastBands.lean` | 133 | 0 | 1.1 | 1905 |
| `FranklHeightSix/Main.lean` | 361 | 0 | 0.7 | 1880 |
| `FranklHeightSix.lean` (umbrella) | 76 | 0 | 0.5 | 1836 |
| **Total** | **6,887** | | | |

### 22.4 Forbidden tokens and layout

The scan of §18.4 on the exported tree finds no `sorry`, `admit`, `native_decide`, `axiom`,
`implemented_by`, `extern`, `unsafe`, `maxHeartbeats`, `skipKernelTC` or `decide +kernel`; the scan
exits 1 (no match). The only `decide` is still the plain finite one at `LowWeight.lean:69`. The only
`set_option` lines are the nine local `set_option hygiene false in` declarations in
`Band/ExceptionalPair.lean`. No line is longer than 100 characters, no line has trailing whitespace
and no file has a tab.

### 22.5 Axioms

The metaprogram enumerated every constant of the 32 modules, including compiler-generated
auxiliaries, and collected its axioms. It then ran `#print axioms` on 92 main theorems. Every one
lists exactly the standard three. The program exited 0 and began:

```text
modules: 32; theorems: 1066; other constants: 130
axioms used (union, sorted): [Classical.choice, Quot.sound, propext]
constants with a non-standard axiom: 0 []
```

The 80 earlier theorem audits are as in §21.5. The 12 new theorem audits are:

```text
'FranklHeightSix.TwoZero.nested_gap_five_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.nestedGapSmall' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.union_eq_nested' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.heightLE_of_nested' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.sides_of_nested' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.card_D00_nested_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.nested_gap_arith' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_residualLargeCrossRest' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.twoLargeCrossRest_iff_residualLargeCrossRest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FranklHeightSix.residualLargeCrossRest_of_twoLargeCrossRest' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.twoLargeCrossRest_of_residualLargeCrossRest' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.atMostOneExtra_of_residualLargeCrossRest' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The new headline type and the exact residual hypothesis printed as:

```text
FranklHeightSix.headline_of_residualLargeCrossRest : FranklHeightSix.HeightFive →
  FranklHeightSix.FranklTwelve →
    FranklHeightSix.VaughanThree →
      FranklHeightSix.ResidualLargeCrossRest 3 → FranklHeightSix.ResidualLargeCrossRest 4 → FranklHeightSix.Headline
def FranklHeightSix.ResidualLargeCrossRest : ℕ → Prop :=
fun k =>
  ∀ (F : Finset (Finset ℕ)),
    FranklHeightSix.IsMinimum 6 F →
      ∀ (x y : ℕ),
        FranklHeightSix.CriticalPair F x y k →
          ∀ (E E' : Finset ℕ),
            FranklHeightSix.TwoZero F x y E E' k →
              FranklHeightSix.TwoZero.NestedGapSmall E E' →
                {A ∈ F | x ∈ A ∧ y ∈ A}.card ≤ (FranklHeightSix.ground F).card
```

`ResidualLargeCrossRest` is a definition of a proposition, so it has no `#print axioms` line.

### 22.6 `leanchecker` replay

This uses the setup of §8, one run per module, against the fresh output of §22.3. No run printed
any output. The script ended with `LEANCHECKER_STATUS=0`.

| Module (`MathProofs.FranklHeightSix.…`) | Exit | Wall time (s) | Max RSS (MiB) |
|---|---:|---:|---:|
| `Band.TwoZero.Scalar` | 0 | 1.3 | 1474 |
| `Band.NestedGap.Scalar` | 0 | 1.1 | 1463 |
| `Basic` | 0 | 1.0 | 1446 |
| `Height` | 0 | 1.1 | 1455 |
| `Deletion` | 0 | 1.0 | 1448 |
| `Small` | 0 | 1.1 | 1448 |
| `Minimality` | 0 | 1.1 | 1449 |
| `LargeClosure` | 0 | 1.0 | 1449 |
| `Staircase` | 0 | 1.2 | 1453 |
| `CrossBound` | 0 | 1.1 | 1463 |
| `LowWeight` | 0 | 1.1 | 1474 |
| `Floor` | 0 | 1.1 | 1561 |
| `Trim` | 0 | 1.1 | 1554 |
| `Vaughan` | 0 | 1.1 | 1556 |
| `Band.Basic` | 0 | 1.2 | 1557 |
| `Band.ExceptionalPair` | 0 | 1.2 | 1556 |
| `Band.TwoZero` | 0 | 1.8 | 2405 |
| `Band.NestedGap` | 0 | 1.5 | 2087 |
| `Band.OneOne.Scalar` | 0 | 1.7 | 1467 |
| `Band.OneOne` | 0 | 2.5 | 3087 |
| `FourthBand.Scalar` | 0 | 1.3 | 1464 |
| `FifthBand.Scalar` | 0 | 1.2 | 1468 |
| `Band.Exceptional` | 0 | 1.3 | 1559 |
| `Band.Regular` | 0 | 1.5 | 1560 |
| `ThirdBand.Scalar` | 0 | 1.2 | 1463 |
| `ThirdBand` | 0 | 1.6 | 2218 |
| `FourthBand` | 0 | 1.7 | 2466 |
| `FifthBand` | 0 | 1.7 | 2364 |
| `SixthBand.Scalar` | 0 | 1.2 | 1469 |
| `SixthBand` | 0 | 1.8 | 2359 |
| `LastBands` | 0 | 1.4 | 1574 |
| `Main` | 0 | 1.1 | 1571 |

### 22.7 CI

`lean/Mathproofs.lean` imports `MathProofs.FranklHeightSix` (line 58), and the umbrella reaches all
32 modules: the axiom metaprogram imports only the umbrella and enumerates exactly those modules.
Every CI run is "Lean Action CI".

| Head | Run (push) | Run (pull_request) | Result |
|---|---|---|---|
| `eebc15f6d` (verified Lean) | 48748165363 | 48748173881 | success, success |
| `78fc7442e` (paper and PDF) | 48748636380 | 48748643079 | success, success |

The PR was still open and a draft when these runs started. It was not merged, taken out of draft
or commented on.

### 22.8 Paper

**Title.** *Minimum height-six Frankl counterexamples: four size bands and a reduction of the last
two* (draft, 10 December 2026), unchanged. Its source, PDF, README and root `CONTENTS.md` entry
all describe the same result and gap.

**What changed.** Section 12 adds the nested gap theorem: active rows miss at most two gap points,
three-cell frequency is at most `r + 3`, the nested height chain gives `d ≤ 1` and
`u + v + l ≤ n`, and direct double counting excludes gaps of at least five. Section 13 adds
`ResidualLargeCrossRest`, its equivalence with `TwoLargeCrossRest`, and
`headline_of_residualLargeCrossRest`. The abstract, status discussion, verification record and
scope describe the smaller gap. The final headline is still stated but not proved.

**Mathematical review.** The resumed lane checked the proof against `NestedGap.lean`,
`NestedGap/Scalar.lean`, `Main.lean` and the dossier. The scalar lemma was first compiled
independently. The active-row count satisfies `A + B + C ≥ 2r + 1 + l - d ≥ 2r + 3`; for `K = j+5`
the competing polynomial difference is `(j+1)r + 3j - 6 > 0` for `r ≥ 15`. The paper and Lean use
the same argument and no finite check.

**Name check.** `namecheck.py` extracted 256 distinct `\lean{…}` names and compared them with the
1,196 constants of the fresh dump, allowing a namespace prefix: 238 match, 14 are not declarations
(the axiom names, commands, scanned tokens and commit names), and four have no match as expected.
Those four are `proper_fiber_cap`, a theorem in the dossier's `s4/DeficitTwo.lean`, and the scalar
parameters `W`, `Wt` and `Wb`.

**Build.** Tectonic 0.17.0, offline with its cached bundle, using the command of §15 and
`SOURCE_DATE_EPOCH=1796860800`. Two fresh builds produced byte-identical PDFs; both builds and
`cmp` exited 0. The final log has 0 overfull boxes and 0 undefined references. The only four
underfull lines are the same four as in §21.8. `qpdf --check` exited 0, and a JSON check found no
annotation rectangle outside its page.

**PDF.** 29 pages, US letter, PDF 1.5, 249,103 bytes, not encrypted. `pdffonts` lists 22 fonts, all
embedded. The source is ASCII only. All 29 pages were rendered at 80 dpi and inspected, including
both status pages and the new proof and reduction sections. There is no clipping, overlap, missing
glyph or blank page.

**Digests (sha256).**

```text
f23599b569a1424c07da9985fdfb47cca3c57082f763c2c8b3da78215b24971e  paper.pdf
481c36556eb4be132b530b208323c5a38763115848b76c9823acc9cafec79ccf  paper.tex
32ef415c4c78280e3d3853c711c9cf700c3e74f7b69b966d3f40fe4b984b6f43  README.md
```

### 22.9 Files (sha256)

The Lean proof sources are byte-identical at `eebc15f6d` and `78fc7442e`. New or changed Lean
and scope files are:

```text
52cab2abd7d4adbddfd143ad4de4f0a587ad90e7d10c0debb43006c97561ceca  lean/MathProofs/FranklHeightSix/Band/NestedGap.lean
15bee8675519de50b5d6542c217e8646e3fac1293ce7d17d5fa942b1e29d3cea  lean/MathProofs/FranklHeightSix/Band/NestedGap/Scalar.lean
bffb0d91e8c651ce54e57743a0d9690ec2488328f3176b417ecc45ecd4c06642  lean/MathProofs/FranklHeightSix/Band/TwoZero.lean
86ffb57903965173630ea633ab89f784b5017dee8360b6a191d784506ce88cc1  lean/MathProofs/FranklHeightSix/Main.lean
bbc3a7205687671dde32724c323a9e4126e4526385aff04f1626546cff48ea09  lean/MathProofs/FranklHeightSix.lean
4c3fcd09839cd6e8c8638cc951a05e5fe2859308bfa4880b40441a5c2a9738db  lean/docs/frankl-height-six-near-floor.md
26effa191b9074f363e4a07e6df2efe938b87b2e9b73efaf965155bd6c03b2ac  CONTENTS.md
```

The other Lean files retain their §21.9 digests.

### 22.10 Bar

| Bar item | Result |
|---|---|
| `Headline` proved modulo only the PR-carried named hypotheses | **Not met.** It is proved from `HeightFive`, `FranklTwelve` and `VaughanThree`, plus `ResidualLargeCrossRest 3` and `ResidualLargeCrossRest 4`, which remain the exact gap. |
| `TwoLargeCrossRest 3` and `TwoLargeCrossRest 4` discharged | **Not met.** Nested gaps of at least five are discharged. The remaining configurations are incomparable or nested with gap at most four. Given `FranklTwelve` and `VaughanThree`, the residual and previous gaps are equivalent. |
| Fresh build | 33 of 33 files exit 0, with warnings as errors and no messages (§22.3) |
| No `sorry`, `admit` or `native_decide` | None (§22.4) |
| `#print axioms`: standard only | Yes. 1,066 theorems and 130 other constants use only `propext`, `Classical.choice` and `Quot.sound`; all 92 printed theorem audits agree (§22.5). |
| `leanchecker` replay | 32 of 32 modules exit 0 (§22.6) |
| Paper PDF present, claiming exactly what Lean proves | Yes. `paper.pdf`, 29 pages, built twice identically from `paper.tex`; names and mathematical claims checked (§22.8). |
| CI | Success on the verified Lean and paper commits, push and pull request (§22.7) |


## 23. Tranche 6: incomparable pairs with two three-point complements (math-formalize6-138)

**Verdict: PARTIAL (headline).** `FranklHeightSix.Headline` (`|F| ≥ 4n + 10`) is still not
proved. This tranche excludes the incomparable `TwoZero` configurations in which both exceptional
members have three-point complements, without a finite check. With standard axioms only, Lean now
also proves:
- **Two incomparable exceptional members cannot both have three-point complements**
  (`TwoZero.incomparable_three_absurd`). Rectangle packing and the three-case pair estimate give
  `W ≤ 3R + 6` (`TwoZero.weight_le_three`), against Vaughan's weight bound.
- **Every `TwoZero` pair satisfies `SmallCrossFree`** (`TwoZero.smallCrossFree`): it is
  incomparable with at least one complement of size different from three, or nested with gap at
  most four.
- **`HeightFive → FranklTwelve → VaughanThree → SmallResidualLargeCrossRest 3 →
  SmallResidualLargeCrossRest 4 → Headline`** (`headline_of_smallResidualLargeCrossRest`).
- **`ResidualLargeCrossRest k ↔ SmallResidualLargeCrossRest k`** for `k = 3, 4`, given
  `FranklTwelve` and `VaughanThree` (`residualLargeCrossRest_iff_smallResidualLargeCrossRest`).
  The forward implication needs neither published input.

**Exact remaining gap: `SmallResidualLargeCrossRest 3` and `SmallResidualLargeCrossRest 4`.**
These are the incomparable configurations other than both complements of size three, and the
nested configurations with gap at most four, in the fifth and sixth bands. The other incomparable
branches and the small nested gaps remain unformalized dossier arguments with exact censuses.
Audit gap G1 is in the nested small-gap configuration and remains open. The three published inputs
remain hypotheses, and the headline itself remains unproved.

The verified Lean head is **`be86b671e`**. The paper commit **`bf15aee6c`** has a byte-identical
Lean tree (`git diff --quiet be86b671e bf15aee6c -- lean/MathProofs/FranklHeightSix
lean/MathProofs/FranklHeightSix.lean` exits 0). The verified Lean commit adds
`Band/Incomparable.lean` and the strengthened residual reduction, and updates the umbrella and
scope documentation.

### 23.1 Dossier transcription and statement identity

The dossier was unchanged from the audited PR source:
`git diff --quiet 3b516ac15 bf15aee6c -- research/dossiers/frankl-height-six-near-floor` exits 0.
The size-three branch was checked against `s4/INCOMPARABLE.md`, especially its rectangle packing
and the bound at lines 37--42, and `s5/S5-INCOMPARABLE.md`, especially lines 19--26 and 63--64.

Write `B = U \ E`, `C = U \ E'`, and suppose `|B| = |C| = 3`. If both corresponding rectangle side
families met, a shared cross pair would realize both exceptional members. Hence one pair of sides
is disjoint and the two rectangle products satisfy `P_B + P_C ≤ R²`
(`TwoZero.packing_incomparable`). For each cross pair, the missing-point count is at most three
inside either exceptional rectangle, the two rectangle cases are exclusive, and every other pair
misses at most two points. Summing these three cases directly gives
`S + 2P_B + 2P_C ≤ 2R² + 3P_B + 3P_C` (`TwoZero.pair_sum_le_incomparable`). Uncapped averaging
has offset sum at most `|B| + |C| = 6`, so `RW ≤ S + 6R` (`TwoZero.avg_uncapped`). Packing then
gives `RW ≤ 3R² + 6R`, hence `W ≤ 3R + 6`.

Vaughan's bound and `m = |T00| ≥ 4` give `12(n + 1) + m ≤ 3W + 12`, so `3W ≥ 12n + 4`. This
contradicts `W ≤ 3R + 6` for `R = n + 1` and `R = n + 2` whenever `n ≥ 13`. Nested pairs cannot
have equal-size complements under a strict inclusion, so `TwoZero.smallCrossFree` combines the
nested and incomparable exclusions.

The type-dump comparison against the verified tranche-5 dump found **1,196 identical old constants,
33 new constants and no removed or changed constants**. In particular all previous endpoints and
hypothesis definitions are unchanged, including `Headline`, `HeightFive`, `FranklTwelve`,
`VaughanThree`, `TwoLargeCrossRest` and `ResidualLargeCrossRest`.

### 23.2 Commands and exit codes

Here `$SP` is `/tmp/math-verify-138-kimi/t6cert`, `$TOOLS` is the earlier `scratchpad/tools`, and
`$OUT` is `$SP/build`, which did not exist before the fresh build.

| Check | Command | Exit |
|---|---|---|
| Export | `git archive be86b671e lean/MathProofs/FranklHeightSix lean/MathProofs/FranklHeightSix.lean \| tar -x -C $SP/tree` | 0 |
| Fresh build | `python3 -I $TOOLS/fresh_build.py $SP/tree/lean $OUT` | 0 for each of 34 files; final status 0 |
| Axioms | `$TOOLS/run_lean.sh $OUT $SP/Axioms.lean` | 0 |
| `leanchecker` | `python3 -I $TOOLS/leanchecker_all.py $SP/tree/lean $OUT` | 0 for each of 33 modules; final status 0 |
| Type dump | `DUMP_OUT=$SP/dump.tsv $TOOLS/run_lean.sh $OUT $TOOLS/Dump.lean` | 0 (1,229 constants) |
| Statement comparison | `python3 -I $TOOLS/compare_dumps.py /tmp/math-verify-138-kimi/t5/dump.tsv $SP/dump.tsv` | 0 differences among old constants |
| Forbidden tokens | dedicated content search with the §18.4 regular expression on the exported tree | no matches |
| Layout | Python check of line lengths, trailing whitespace and tabs on the exported tree | 0 |
| Dossier | `git diff --quiet 3b516ac15 bf15aee6c -- research/dossiers/frankl-height-six-near-floor` | 0 |
| Lean tree | `git diff --quiet be86b671e bf15aee6c -- lean/MathProofs/FranklHeightSix lean/MathProofs/FranklHeightSix.lean` | 0 |
| Paper names | `python3 -I $TOOLS/namecheck.py paper.tex $SP/dump.tsv` | 0 |
| Paper | the Tectonic command of §15, twice into `$SP/paper-final-a` and `$SP/paper-final-b`, then `cmp` | 0, 0, 0 |
| PDF structure | `qpdf --check $SP/paper-final-a/paper.pdf` | 0 |
| PDF rendering | `pdftoppm -png -r 80 $SP/paper-final-a/paper.pdf $SP/pages-final/p` | 0 (30 pages) |
| PDF annotations | JSON bounds check over all annotation rectangles | 0 (398 rectangles, none outside a page) |
| CI | `gh run view <run> --json status,conclusion`, for each run of §23.7 | success (checked by the resumed lane, §24.1) |

All Lean steps used the shared lock `/home/derekblair/projects/math/math-proofs/.git/lean-build.lock`.
There was more than 100 GB free throughout. The build used pinned Lean 4.35.0 and the read-only
Mathlib `56a00585` oleans, as in §5.

### 23.3 Fresh build

The source was the commit export of §23.2. Every module was compiled into the empty `$OUT`, one at
a time in import order, with `lean -DwarningAsError=true` and `MemoryMax=16G`. No module printed
any message. The script ended with `FRESH_BUILD_STATUS=0`.

| Module (`lean/MathProofs/…`) | Lines | Exit | Wall time (s) | Max RSS (MiB) |
|---|---:|---:|---:|---:|
| `FranklHeightSix/Band/TwoZero/Scalar.lean` | 203 | 0 | 4.6 | 1852 |
| `FranklHeightSix/Band/NestedGap/Scalar.lean` | 39 | 0 | 1.2 | 1758 |
| `FranklHeightSix/Basic.lean` | 160 | 0 | 0.6 | 1732 |
| `FranklHeightSix/Height.lean` | 231 | 0 | 0.7 | 1755 |
| `FranklHeightSix/Deletion.lean` | 100 | 0 | 0.6 | 1729 |
| `FranklHeightSix/Small.lean` | 158 | 0 | 0.7 | 1742 |
| `FranklHeightSix/Minimality.lean` | 234 | 0 | 0.7 | 1762 |
| `FranklHeightSix/LargeClosure.lean` | 171 | 0 | 0.7 | 1739 |
| `FranklHeightSix/Staircase.lean` | 231 | 0 | 0.9 | 1759 |
| `FranklHeightSix/CrossBound.lean` | 232 | 0 | 0.7 | 1763 |
| `FranklHeightSix/LowWeight.lean` | 141 | 0 | 0.7 | 1760 |
| `FranklHeightSix/Floor.lean` | 167 | 0 | 0.9 | 1882 |
| `FranklHeightSix/Trim.lean` | 167 | 0 | 0.8 | 1870 |
| `FranklHeightSix/Vaughan.lean` | 63 | 0 | 0.7 | 1845 |
| `FranklHeightSix/Band/Basic.lean` | 300 | 0 | 0.9 | 1875 |
| `FranklHeightSix/Band/ExceptionalPair.lean` | 810 | 0 | 1.6 | 1932 |
| `FranklHeightSix/Band/TwoZero.lean` | 413 | 0 | 1.4 | 1912 |
| `FranklHeightSix/Band/NestedGap.lean` | 379 | 0 | 0.9 | 1899 |
| `FranklHeightSix/Band/OneOne/Scalar.lean` | 275 | 0 | 2.2 | 1888 |
| `FranklHeightSix/Band/OneOne.lean` | 418 | 0 | 1.7 | 1950 |
| `FranklHeightSix/Band/Incomparable.lean` | 292 | 0 | 1.6 | 1899 |
| `FranklHeightSix/FourthBand/Scalar.lean` | 182 | 0 | 2.7 | 1835 |
| `FranklHeightSix/FifthBand/Scalar.lean` | 128 | 0 | 2.5 | 1810 |
| `FranklHeightSix/Band/Exceptional.lean` | 299 | 0 | 1.2 | 1902 |
| `FranklHeightSix/Band/Regular.lean` | 255 | 0 | 1.2 | 1921 |
| `FranklHeightSix/ThirdBand/Scalar.lean` | 100 | 0 | 1.2 | 1800 |
| `FranklHeightSix/ThirdBand.lean` | 62 | 0 | 0.8 | 1871 |
| `FranklHeightSix/FourthBand.lean` | 61 | 0 | 0.8 | 1873 |
| `FranklHeightSix/FifthBand.lean` | 98 | 0 | 0.9 | 1883 |
| `FranklHeightSix/SixthBand/Scalar.lean` | 119 | 0 | 5.2 | 1811 |
| `FranklHeightSix/SixthBand.lean` | 121 | 0 | 1.0 | 1902 |
| `FranklHeightSix/LastBands.lean` | 133 | 0 | 1.1 | 1911 |
| `FranklHeightSix/Main.lean` | 417 | 0 | 0.7 | 1879 |
| `FranklHeightSix.lean` (umbrella) | 81 | 0 | 0.5 | 1839 |
| **Total** | **7,240** | | | |

### 23.4 Forbidden tokens and layout

The scan of §18.4 on the exported tree finds no `sorry`, `admit`, `native_decide`, `axiom`,
`implemented_by`, `extern`, `unsafe`, `maxHeartbeats`, `skipKernelTC` or `decide +kernel`. The only
`decide` is still the plain finite one at `LowWeight.lean:69`. The only `set_option` lines are the
nine local `set_option hygiene false in` declarations in `Band/ExceptionalPair.lean`. No line is
longer than 100 characters, no line has trailing whitespace and no file has a tab.

### 23.5 Axioms

The metaprogram enumerated every constant of the 33 modules, including compiler-generated
auxiliaries, and collected its axioms. It then ran `#print axioms` on 106 main theorems. Every one
lists exactly the standard three. The program exited 0 and began:

```text
modules: 33; theorems: 1097; other constants: 132
axioms used (union, sorted): [Classical.choice, Quot.sound, propext]
constants with a non-standard axiom: 0 []
```

The 92 earlier theorem audits are as in §22.5. The 14 new theorem audits are:

```text
'FranklHeightSix.TwoZero.union_eq_incomparable' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.packing_incomparable' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.sum_product_indicator' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.sum_product_indicator_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.pair_sum_le_incomparable' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.avg_uncapped' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.weight_le_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.incomparable_three_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.smallCrossFree' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.smallResidualLargeCrossRest_of_residualLargeCrossRest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FranklHeightSix.residualLargeCrossRest_of_smallResidualLargeCrossRest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FranklHeightSix.residualLargeCrossRest_iff_smallResidualLargeCrossRest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FranklHeightSix.twoLargeCrossRest_of_smallResidualLargeCrossRest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'FranklHeightSix.headline_of_smallResidualLargeCrossRest' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The new headline type and the exact residual hypotheses printed as:

```text
FranklHeightSix.headline_of_smallResidualLargeCrossRest : FranklHeightSix.HeightFive →
  FranklHeightSix.FranklTwelve →
    FranklHeightSix.VaughanThree →
      FranklHeightSix.SmallResidualLargeCrossRest 3 →
        FranklHeightSix.SmallResidualLargeCrossRest 4 → FranklHeightSix.Headline
def FranklHeightSix.SmallResidualLargeCrossRest : ℕ → Prop :=
fun k =>
  ∀ (F : Finset (Finset ℕ)),
    FranklHeightSix.IsMinimum 6 F →
      ∀ (x y : ℕ),
        FranklHeightSix.CriticalPair F x y k →
          ∀ (E E' : Finset ℕ),
            FranklHeightSix.TwoZero F x y E E' k →
              FranklHeightSix.SmallCrossFree F E E' → {A ∈ F | x ∈ A ∧ y ∈ A}.card ≤ (FranklHeightSix.ground F).card
def FranklHeightSix.SmallCrossFree.{u_1} : {α : Type u_1} →
  [DecidableEq α] → Finset (Finset α) → Finset α → Finset α → Prop :=
fun {α} [DecidableEq α] F E E' =>
  FranklHeightSix.TwoZero.NestedGapSmall E E' ∧
    ((FranklHeightSix.ground F \ E).card = 3 → (FranklHeightSix.ground F \ E').card ≠ 3)
```

`SmallResidualLargeCrossRest` and `SmallCrossFree` are definitions of propositions, so they have no
`#print axioms` line.

### 23.6 `leanchecker` replay

This uses the setup of §8, one run per module, against the fresh output of §23.3. No run printed
any output. The script ended with `LEANCHECKER_STATUS=0`.

| Module (`MathProofs.FranklHeightSix.…`) | Exit | Wall time (s) | Max RSS (MiB) |
|---|---:|---:|---:|
| `Band.TwoZero.Scalar` | 0 | 1.3 | 1474 |
| `Band.NestedGap.Scalar` | 0 | 1.1 | 1463 |
| `Basic` | 0 | 1.0 | 1446 |
| `Height` | 0 | 1.1 | 1455 |
| `Deletion` | 0 | 1.0 | 1448 |
| `Small` | 0 | 1.1 | 1448 |
| `Minimality` | 0 | 1.1 | 1449 |
| `LargeClosure` | 0 | 1.0 | 1450 |
| `Staircase` | 0 | 1.2 | 1453 |
| `CrossBound` | 0 | 1.1 | 1463 |
| `LowWeight` | 0 | 1.1 | 1474 |
| `Floor` | 0 | 1.1 | 1562 |
| `Trim` | 0 | 1.1 | 1554 |
| `Vaughan` | 0 | 1.1 | 1556 |
| `Band.Basic` | 0 | 1.2 | 1557 |
| `Band.ExceptionalPair` | 0 | 1.2 | 1556 |
| `Band.TwoZero` | 0 | 1.8 | 2410 |
| `Band.NestedGap` | 0 | 1.5 | 2080 |
| `Band.OneOne.Scalar` | 0 | 1.7 | 1468 |
| `Band.OneOne` | 0 | 2.5 | 3117 |
| `Band.Incomparable` | 0 | 1.2 | 1566 |
| `FourthBand.Scalar` | 0 | 1.3 | 1464 |
| `FifthBand.Scalar` | 0 | 1.3 | 1469 |
| `Band.Exceptional` | 0 | 1.3 | 1559 |
| `Band.Regular` | 0 | 1.5 | 1560 |
| `ThirdBand.Scalar` | 0 | 1.2 | 1463 |
| `ThirdBand` | 0 | 1.6 | 2202 |
| `FourthBand` | 0 | 1.7 | 2341 |
| `FifthBand` | 0 | 1.7 | 2508 |
| `SixthBand.Scalar` | 0 | 1.2 | 1470 |
| `SixthBand` | 0 | 1.8 | 2611 |
| `LastBands` | 0 | 1.4 | 1574 |
| `Main` | 0 | 1.1 | 1571 |

### 23.7 CI

`lean/Mathproofs.lean` imports `MathProofs.FranklHeightSix` (line 58), and the umbrella reaches all
33 modules: the axiom metaprogram imports only the umbrella and enumerates exactly those modules.
Every CI run is "Lean Action CI". The Lean and paper commits were pushed together, so the checks
have head `bf15aee6c`; its Lean tree is byte-identical to the certified `be86b671e` export.

| Head | Run (push) | Run (pull_request) | Run (WIP push) | Result |
|---|---|---|---|---|
| `bf15aee6c` (paper, Lean tree `be86b671e`) | 48770712057 (20m04s) | 48770720251 (24m22s) | 48770712293 (26m20s) | success, success, success |

The prior lane stopped before these runs completed. The resumed lane confirmed all three with
`gh run view` (`completed`, `success`, head `bf15aee6c`) on 2026-12-11. The PR was still open and
a draft. It was not merged, taken out of draft or commented on.

### 23.8 Paper

**Title.** *Minimum height-six Frankl counterexamples: four size bands and a reduction of the last
two* (draft, 10 December 2026), unchanged. Its source, PDF, README and root `CONTENTS.md` entry
all describe the same result and gap.

**What changed.** Section 12 adds the incomparable size-three theorem: rectangle packing, the
three-case pair estimate, uncapped averaging and `W ≤ 3R + 6`, followed by Vaughan's contradictory
lower bound. Section 13 adds `SmallResidualLargeCrossRest`, its equivalence with the previous
residual hypothesis, and `headline_of_smallResidualLargeCrossRest`. The abstract, scope,
verification record and catalog describe the smaller gap. The final headline is still stated but
not proved.

**Mathematical review.** The proof was checked against `Incomparable.lean`, `Main.lean` and the two
dossier incomparable notes. The direct pair estimate avoids a weaker two-way split: the three
categories give exactly `2R² + |B|P_B + |C|P_C`. The two cancellation offsets count points in the
complement blocks and sum to at most six. Packing gives `P_B + P_C ≤ R²`, and `R > 0` permits
cancellation. For `R = n + 1, n + 2`, Vaughan's `3W ≥ 12n + 4` contradicts `W ≤ 3R + 6` for
`n ≥ 13`.

**Name check.** `namecheck.py` extracted 268 distinct `\lean{…}` names and compared them with the
1,229 constants of the fresh dump, allowing a namespace prefix: 250 match, 14 are not declarations
(the axiom names, commands, scanned tokens and commit names), and four have no match as expected.
Those four are `proper_fiber_cap`, a theorem in the dossier's `s4/DeficitTwo.lean`, and the scalar
parameters `W`, `Wt` and `Wb`.

**Build.** Tectonic 0.17.0, offline with its cached bundle, using the command of §15 and
`SOURCE_DATE_EPOCH=1796860800`. Two fresh builds produced byte-identical PDFs; both builds and
`cmp` exited 0. The final log has no overfull boxes, no oversized floats and no undefined
references. Its remaining messages are underfull boxes and the four existing hyperref token
warnings. `qpdf --check` exited 0, and a JSON check found all 398 annotation rectangles inside
their pages.

**PDF.** 30 pages, US letter, PDF 1.5, 254,906 bytes, not encrypted. `pdffonts` lists 22 fonts, all
embedded. The source is ASCII only. All 30 pages were rendered at 80 dpi and inspected, including
the status pages, the new proof and reduction pages, and the scope page. There is no clipping,
overlap, missing glyph or blank page.

**Digests (sha256).**

```text
e378b1eb259f6271866b2ad51966b6c0e2197dd5956d6fef07730bbd83be0908  paper.pdf
e89fcb9d503931fdf73202b09a71308633238d5171b833467be25000206fd963  paper.tex
2393af6953e0a290032c190d1514318e1992e400bc50f1d82bdf03e69a29857a  README.md
```

### 23.9 Files (sha256)

The Lean proof sources are byte-identical at `be86b671e` and `bf15aee6c`. New or changed Lean and
scope files are:

```text
5a3b8aae19b6be0fbf8e24e3b2fb98332955dda7c7bbea4edd9c3e82a449aa48  lean/MathProofs/FranklHeightSix/Band/Incomparable.lean
74a09fb082a08b3bef0cc721be88791abed4877bb4c731e3ce58c2ca6b240f0a  lean/MathProofs/FranklHeightSix/Main.lean
9af88aa0141eeee7d2af3a6a0665cbc39f7b0cd928edab5b669f3d79c9011f37  lean/MathProofs/FranklHeightSix.lean
806cd5c947bb77e29a69e68bdb9a1bcb79d7680c2ccfc11570c29c634e58e143  lean/docs/frankl-height-six-near-floor.md
75301d19cd3fe10c887ce2ac1339eabcbf25c84bbf7d029b0d46ed9675b36bdb  CONTENTS.md
```

The other Lean files retain their §22.9 digests.

### 23.10 Bar

| Bar item | Result |
|---|---|
| `Headline` proved modulo only the PR-carried named hypotheses | **Not met.** It is proved from `HeightFive`, `FranklTwelve` and `VaughanThree`, plus `SmallResidualLargeCrossRest 3` and `SmallResidualLargeCrossRest 4`, which remain the exact gap. |
| `ResidualLargeCrossRest 3` and `ResidualLargeCrossRest 4` discharged | **Not met.** Incomparable pairs with two three-point complements are discharged. The remaining configurations are the other incomparable pairs and nested gaps of at most four. Given `FranklTwelve` and `VaughanThree`, the strengthened and previous residual gaps are equivalent. |
| Fresh build | 34 of 34 files exit 0, with warnings as errors and no messages (§23.3) |
| No `sorry`, `admit` or `native_decide` | None (§23.4) |
| `#print axioms`: standard only | Yes. 1,097 theorems and 132 other constants use only `propext`, `Classical.choice` and `Quot.sound`; all 106 printed theorem audits agree (§23.5). |
| `leanchecker` replay | 33 of 33 modules exit 0 (§23.6) |
| Paper PDF present, claiming exactly what Lean proves | Yes. `paper.pdf`, 30 pages, built twice identically from `paper.tex`; names and mathematical claims checked (§23.8). |
| CI | Success on push, pull request and WIP push at `bf15aee6c` (§23.7) |


## 24. Tranche 6, continued: attached exclusions and the `n ≥ 1024` headline (math-formalize6-138)

**Verdict: PARTIAL (headline).** `FranklHeightSix.Headline` (`|F| ≥ 4n + 10` for all `n`) is still not
proved. It is now proved for every `n ≥ 1024` from `VaughanThree` alone (`headline_of_large`); neither
`HeightFive` nor `FranklTwelve` is needed there, since `n ≥ 1024` gives `n ≥ 8` and `n ≥ 13`. With
standard axioms only, Lean now also proves, for bands `k = 3, 4` on `n ≥ 13` points with at most two
three-element members through each point:

- **Every nested pair `E' ⊂ E` whose smaller complement `U \ E` is attached is impossible**
  (`TwoZero.nested_attached_absurd`), for all `n ≥ 13` and gap `1 ≤ q ≤ 4`, without a finite check.
  This discharges audit gap G1 (§11), which no longer lies in the remaining gap.
- **A nested pair with atomic `U \ E` has `n < 512`** (`TwoZero.nested_atomic_large_absurd`); hence
  every nested pair has atomic smaller complement and `n < 512` (`TwoZero.nested_bounded`).
- **Incomparable pairs:** no attached complement has size five or more
  (`incomparable_attached_five_absurd`), both cannot be attached (`incomparable_both_attached_absurd`),
  an attached one cannot pair with a three-point complement (`incomparable_attached_three_absurd`);
  one attached and one atomic forces `n < 64` (`incomparable_one_attached_large_absurd`), and two
  atomic complements force `n < 1024` (`incomparable_both_atomic_large_absurd`).
- **Every `TwoZero` pair satisfies `BoundedCrossFree` and has `n < 1024`** (`TwoZero.boundedCrossFree`,
  `TwoZero.card_lt_1024`); no critical pair of the fifth or sixth band exists for `n ≥ 1024`
  (`CriticalPair.card_lt_1024`).
- **`HeightFive → FranklTwelve → VaughanThree → BoundedResidualLargeCrossRest 3 →
  BoundedResidualLargeCrossRest 4 → Headline`** (`headline_of_boundedResidualLargeCrossRest`), and
  `BoundedResidualLargeCrossRest k ↔ SmallResidualLargeCrossRest k ↔ ResidualLargeCrossRest k` for
  `k = 3, 4`, given `FranklTwelve` and `VaughanThree`
  (`smallResidualLargeCrossRest_iff_boundedResidualLargeCrossRest`,
  `residualLargeCrossRest_iff_boundedResidualLargeCrossRest`).

**Exact remaining gap: `BoundedResidualLargeCrossRest 3` and `BoundedResidualLargeCrossRest 4`.**
They are purely bounded (`n < 1024`) and consist of three families, in each band:
1. nested pairs with gap `1 ≤ q ≤ 4`, atomic smaller complement, `13 ≤ n ≤ 511`;
2. incomparable pairs with one attached complement of size `3` or `4`, one atomic complement of size
   `≥ 4`, `13 ≤ n ≤ 63`;
3. incomparable pairs with two atomic complements, not both of size `3`, `13 ≤ n ≤ 1023`.

These are exactly the ranges of the dossier's six exact C++ censuses (`s4/nested_both_final.cpp`,
`s4/one_attached.cpp`, `s4/both_atomic.cpp` and their `s5/` counterparts), which are not formalized
here. The three published inputs remain hypotheses for the full headline.

The verified Lean head is **`73f6860a3`**. The paper commit **`14d99d879`** has a byte-identical Lean
tree (`git diff --quiet 73f6860a3 14d99d879 -- lean` exits 0). The verified Lean commit adds
`Band/TwoZero/Geometry.lean`, `Band/NestedSmall/Scalar.lean`, `Band/NestedSmall.lean`,
`Band/Incomparable/Scalar.lean`, `Band/Incomparable/Attached.lean`, `Band/Incomparable/BothAtomic.lean`
and `Band/BoundedResidual.lean`, extends `Main.lean`, and updates the umbrella and scope document.

### 24.1 Review of section 23

The resumed lane found §23 (the incomparable size-three exclusion, written by the lane that stopped)
uncommitted. It was reviewed against `Band/Incomparable.lean`, `Main.lean` and the two dossier
incomparable notes and kept: the mathematics, the module table, the axiom output and the digests
are correct. Only its CI entries were stale ("pending"); all three runs at `bf15aee6c` completed with
`success` (§23.7, now updated). Its statement that G1 "remains open" is superseded by §24.2.

### 24.2 Dossier transcription and statement identity

The dossier is unchanged from the audited PR source:
`git diff --quiet 3b516ac15 14d99d879 -- research/dossiers/frankl-height-six-near-floor` exits 0.
The new proofs were transcribed from these passages of `s4/INCOMPARABLE.md`, `s4/NESTED-BOTH.md`,
`s4/ASYMPTOTIC.md` and `s5/S5-INCOMPARABLE.md`:

| Lean result | Dossier passage | Departure |
|---|---|---|
| `nested_attached_absurd` | `s4/NESTED-BOTH.md` "Geometric setup", lines 55–57 (G1) | The dossier's roster bound `U + V ≤ n - b` for an attached block is not used. The chain `E ⊂ C_a ⊂ C_z ⊂ U` gives `d_B ≤ 1` directly, and the varying supports of the two rectangle sides of `E` meet only inside `Q = E \ E'`, so `U + V + b ≤ n + q` (`sides_of_attached_nested`). This is weaker than even the audit's corrected `n - b - q + 2`, and it suffices: `b ≥ 5` fails the unweighted `κ = 2` three-cell incidence on `B`, and `b ∈ {3, 4}` fails nested pair averaging against Vaughan's bound, for all `n ≥ 13` and `1 ≤ q ≤ 4`. The dossier needed its census for `13 ≤ n ≤ 511` here. |
| `nested_atomic_large_absurd` | `s4/NESTED-BOTH.md` "Analytic cutoffs for k ≤ 4 and n ≥ 512"; `s5/S5-NESTED-AND-ONE.md` "Both actual large nested, gap k ≤ 4" | Same chain: `W_out(B) ≤ 3R + 4` gives `d ≤ R/12 - 2`; all-or-nothing `Q`-traces (`q_trace_empty_or_full_left/right`); the `Q`-sensitive projection bound `U ≤ (r - U) 2^{g₁}`, `V ≤ (r - V) 2^{g₂}` with `g₁ + g₂ ≤ |E' ∩ G|` for non-`Q`-full active rows and one extra marker bit for `Q`-full ones (`proj_nested`); the `Q`-full count `2F_full + U + V ≤ 2r + u + v` (`card_qfull_le`). Subcases `b ≥ 5` (local two-cell caps give `3U, 3V > 2r`), `b = 3` (`q ≤ 3`: total mass; `q = 4`: `3U, 3V > 2r`), `b = 4` (`3(U + V) > 4r`, total projection quota at most two, `W_out(L)`). The dossier's weighted attachment is not needed since attached `B` is already excluded. `D = n + 1` replaces the dossier's separate `R` (s = 4) and `D` (s = 5). |
| `incomparable_attached_five_absurd`, `incomparable_both_attached_absurd`, `incomparable_attached_three_absurd` | `s4/INCOMPARABLE.md` "Both attached excluded"; `s5/S5-INCOMPARABLE.md` "Both attached: analytic" | An attached block of size `≥ 5` is excluded by unweighted `κ = 2` incidence for all `n`, replacing the dossier's two subcases (`b, c ≤ 4` with different constants per band, and `b ≥ 5` forcing `n ≥ 18`). Both attached with `b, c ∈ {3, 4}` and attached paired with size `3` (then `b = 4`, `m ≥ 5` by `five_le_card_ground`) contradict one weight bound for all `n ≥ 13` in both bands. |
| `incomparable_one_attached_large_absurd` | `s4/ASYMPTOTIC.md` "Exactly one attached" and "Stronger sum quota threshold when exactly one is attached"; `s5/S5-INCOMPARABLE.md` "Exactly one attached: large n" | Same chain and the same threshold `n ≥ 64`: `2 W_out(C) ≤ 5R + 8`; for `c ≥ 5` atomic incidence gives `15(u_C + v_C) > 22r`, for `c = 4` total mass gives `15 P_C > 8r²`; projection on `E'` with total quota at most three (`quota_sum_le_three_arith`) then forces four `E'`-points per active row, against `W_out(C)`. The dossier's `b ≥ 5` part (`n ≥ 100`) is not needed, since such `b` is excluded outright; `c = 3` is excluded for all `n`. |
| `incomparable_both_atomic_large_absurd` | `s4/ASYMPTOTIC.md` "Both atomic" and "Stronger direct join threshold for both atomic: n ≥ 1024"; `s5/S5-INCOMPARABLE.md` "Both atomic: large n" | Same chain and thresholds: `S_B + S_C ≤ 3R` and incidence give `6(d_B + d_C) ≥ n - 11k + 2`; the top of `D00(E)` meets `C`; `I(d_B + d_C - 3) ≤ 2R` and `(d_B - I)(d_C - I) ≤ n + 1` (`joint_top_bound`) give `d_C ≤ 29`; `78(c - 1) ≥ n`, then `3 d_B ≥ n`; the direct join (`direct_join_lower`) and the atomic two-cell cap give the contradiction. The dossier's shared-top and join-product lemmas are proved in general form (`card_omissions_subset_le`, `joint_top_bound`). |

The type-dump comparison against the verified tranche-5 dump (`eebc15f6d`) found **1,196 identical old
constants, 449 new constants and no removed or changed constants**; against the §23 dump
(`be86b671e`), 1,229 identical and 416 new. All previous endpoints and hypothesis definitions are
unchanged, including `Headline`, `HeightFive`, `FranklTwelve`, `VaughanThree`, `BandRest`,
`AtMostOneExtra`, `TwoLargeCrossRest`, `ResidualLargeCrossRest` and `SmallResidualLargeCrossRest`.

### 24.3 Commands and exit codes

Here `$SP` is the resumed lane's scratch directory (under the session's `TMPDIR`), `$TOOLS` is the
same earlier `scratchpad/tools` as §21–§23, and `$OUT` is `$SP/build`, which did not exist before
the fresh build.

| Check | Command | Exit |
|---|---|---|
| Export | `git archive 73f6860a3 lean/MathProofs/FranklHeightSix lean/MathProofs/FranklHeightSix.lean \| tar -x -C $SP/tree` | 0 |
| Fresh build | `python3 -I $TOOLS/fresh_build.py $SP/tree/lean $OUT` | 0 for each of 41 files; final status 0 |
| Axioms | `$TOOLS/run_lean.sh $OUT $SP/Axioms.lean` (§23's file plus 37 new lines) | 0 |
| `leanchecker` | `python3 -I $TOOLS/leanchecker_all.py $SP/tree/lean $OUT`, twice | 0 for each of 40 modules; final status 0, both times |
| Type dump | `DUMP_OUT=$SP/dump.tsv $TOOLS/run_lean.sh $OUT $TOOLS/Dump.lean` | 0 (1,645 constants) |
| Statement comparison | `python3 -I $TOOLS/compare_dumps.py` against the tranche-5 dump and the §23 dump | 0 differences among old constants, both times |
| Forbidden tokens | the scan of §18.4 on the exported tree | 1 (no match) |
| Layout | Python check of line lengths, trailing whitespace and tabs on the exported tree | 0 (41 files, 10,148 lines) |
| Dossier | `git diff --quiet 3b516ac15 14d99d879 -- research/dossiers/frankl-height-six-near-floor` | 0 |
| Lean tree | `git diff --quiet 73f6860a3 14d99d879 -- lean` | 0 |
| Paper names | `python3 -I $TOOLS/namecheck.py paper.tex $SP/dump.tsv` | 0 |
| Paper | the Tectonic command of §15, twice into `$SP/paper-a` and `$SP/paper-b`, then `cmp` | 0, 0, 0 |
| PDF structure | `qpdf --check $SP/paper-a/paper.pdf` | 0 |
| PDF annotations | JSON bounds check over all annotation rectangles | 0 (446 rectangles, none outside a page) |
| PDF rendering | `pdftoppm -png -r 80 paper.pdf $SP/pages/p` | 0 (34 pages) |
| CI | `gh run watch <run> --exit-status` for each run of §24.8 | 0, 0, 0 |

All Lean steps used the shared lock `/home/derekblair/projects/math/math-proofs/.git/lean-build.lock`.
There was more than 1.5 TB free throughout. The build used the pinned Lean 4.35.0 (the
`lean --version` of the toolchain path reports `4.35.0`, commit `eb6cafb7290e`) and the read-only
Mathlib `56a00585` oleans, as in §5. No install, removal or configuration change was made.

### 24.4 Fresh build

The source was the commit export of §24.3. Every module was compiled into the empty `$OUT`, one at
a time in import order, with `lean -DwarningAsError=true` and `MemoryMax=16G`. No module printed
any message. The script ended with `FRESH_BUILD_STATUS=0`.

| Module (`lean/MathProofs/…`) | Lines | Exit | Wall time (s) | Max RSS (MiB) |
|---|---:|---:|---:|---:|
| `FranklHeightSix/Band/TwoZero/Scalar.lean` | 203 | 0 | 5.1 | 1847 |
| `FranklHeightSix/Band/NestedGap/Scalar.lean` | 39 | 0 | 1.3 | 1763 |
| `FranklHeightSix/Basic.lean` | 160 | 0 | 0.6 | 1733 |
| `FranklHeightSix/Height.lean` | 231 | 0 | 0.7 | 1754 |
| `FranklHeightSix/Deletion.lean` | 100 | 0 | 0.6 | 1724 |
| `FranklHeightSix/Small.lean` | 158 | 0 | 0.7 | 1737 |
| `FranklHeightSix/Minimality.lean` | 234 | 0 | 0.7 | 1763 |
| `FranklHeightSix/LargeClosure.lean` | 171 | 0 | 0.7 | 1737 |
| `FranklHeightSix/Staircase.lean` | 231 | 0 | 0.9 | 1761 |
| `FranklHeightSix/CrossBound.lean` | 232 | 0 | 0.7 | 1756 |
| `FranklHeightSix/LowWeight.lean` | 141 | 0 | 0.8 | 1761 |
| `FranklHeightSix/Floor.lean` | 167 | 0 | 0.9 | 1879 |
| `FranklHeightSix/Trim.lean` | 167 | 0 | 0.8 | 1868 |
| `FranklHeightSix/Vaughan.lean` | 63 | 0 | 0.7 | 1845 |
| `FranklHeightSix/Band/Basic.lean` | 300 | 0 | 1.0 | 1875 |
| `FranklHeightSix/Band/ExceptionalPair.lean` | 810 | 0 | 1.6 | 1931 |
| `FranklHeightSix/Band/TwoZero.lean` | 413 | 0 | 1.4 | 1918 |
| `FranklHeightSix/Band/NestedGap.lean` | 379 | 0 | 1.0 | 1899 |
| `FranklHeightSix/Band/OneOne/Scalar.lean` | 275 | 0 | 2.4 | 1897 |
| `FranklHeightSix/Band/OneOne.lean` | 418 | 0 | 1.8 | 1940 |
| `FranklHeightSix/Band/Incomparable.lean` | 292 | 0 | 1.7 | 1897 |
| `FranklHeightSix/Band/Incomparable/Scalar.lean` | 245 | 0 | 7.4 | 1955 |
| `FranklHeightSix/Band/TwoZero/Geometry.lean` | 443 | 0 | 2.7 | 1940 |
| `FranklHeightSix/Band/Incomparable/Attached.lean` | 447 | 0 | 7.2 | 1988 |
| `FranklHeightSix/Band/Incomparable/BothAtomic.lean` | 596 | 0 | 2.6 | 2012 |
| `FranklHeightSix/Band/NestedSmall/Scalar.lean` | 144 | 0 | 7.9 | 1895 |
| `FranklHeightSix/Band/NestedSmall.lean` | 783 | 0 | 6.2 | 2084 |
| `FranklHeightSix/FourthBand/Scalar.lean` | 182 | 0 | 2.9 | 1838 |
| `FranklHeightSix/FifthBand/Scalar.lean` | 128 | 0 | 2.7 | 1807 |
| `FranklHeightSix/Band/Exceptional.lean` | 299 | 0 | 1.2 | 1904 |
| `FranklHeightSix/Band/Regular.lean` | 255 | 0 | 1.3 | 1922 |
| `FranklHeightSix/ThirdBand/Scalar.lean` | 100 | 0 | 1.3 | 1797 |
| `FranklHeightSix/ThirdBand.lean` | 62 | 0 | 0.8 | 1870 |
| `FranklHeightSix/FourthBand.lean` | 61 | 0 | 0.9 | 1874 |
| `FranklHeightSix/FifthBand.lean` | 98 | 0 | 0.9 | 1884 |
| `FranklHeightSix/SixthBand/Scalar.lean` | 119 | 0 | 5.5 | 1818 |
| `FranklHeightSix/SixthBand.lean` | 121 | 0 | 1.0 | 1901 |
| `FranklHeightSix/LastBands.lean` | 133 | 0 | 1.1 | 1898 |
| `FranklHeightSix/Band/BoundedResidual.lean` | 125 | 0 | 0.6 | 1879 |
| `FranklHeightSix/Main.lean` | 522 | 0 | 0.8 | 1903 |
| `FranklHeightSix.lean` (umbrella) | 101 | 0 | 0.5 | 1848 |
| **Total** | **10,148** | | | |

### 24.5 Forbidden tokens and layout

The scan of §18.4 on the exported tree finds no `sorry`, `admit`, `native_decide`, `axiom`,
`implemented_by`, `extern`, `unsafe`, `maxHeartbeats`, `skipKernelTC` or `decide +kernel`. The
`decide` tokens are the plain finite one at `LowWeight.lean:69` and a term-level
`decide (E \ E' ⊆ X)` used as a Boolean tag in an injection at `NestedSmall.lean:394`; neither is a
kernel decision procedure. The only `set_option` lines are still the nine local
`set_option hygiene false in` declarations in `Band/ExceptionalPair.lean`. No line is longer than 100
characters, no line has trailing whitespace and no file has a tab.

### 24.6 Axioms

The metaprogram enumerated every constant of the 40 modules, including compiler-generated
auxiliaries, and collected its axioms. It then ran `#print axioms` on the 106 earlier theorem audits
and on 37 new ones. Every one lists exactly the standard three. The program exited 0 and began:

```text
modules: 40; theorems: 1509; other constants: 136
axioms used (union, sorted): [Classical.choice, Quot.sound, propext]
constants with a non-standard axiom: 0 []
```

The 106 earlier theorem audits are as in §22.5 and §23.5. The 37 new theorem audits are:

```text
'FranklHeightSix.TwoZero.realized_both' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.heightLE_of_attached' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.card_D00_le_one_of_attached' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.sides_of_attached_nested' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.pair_sum_le_nested' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.nested_weight_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.nested_attached_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.proj_nested' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.card_qfull_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.nested_atomic_large_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.nested_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.sides_of_attached_incomparable' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.proj_incomparable' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.incomparable_attached_five_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.incomparable_both_attached_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.incomparable_attached_three_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.incomparable_one_attached_large_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.sum_packing_incomparable' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.wout_bc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.wout_b_le_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.joint_top_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.direct_join_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.incomparable_both_atomic_large_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.boundedCrossFree' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.card_lt_1024' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.CriticalPair.card_lt_1024' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.boundedResidualLargeCrossRest_of_smallResidualLargeCrossRest' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.smallResidualLargeCrossRest_of_boundedResidualLargeCrossRest' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.smallResidualLargeCrossRest_iff_boundedResidualLargeCrossRest' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.residualLargeCrossRest_of_boundedResidualLargeCrossRest' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.residualLargeCrossRest_iff_boundedResidualLargeCrossRest' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.twoLargeCrossRest_of_boundedResidualLargeCrossRest' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_boundedResidualLargeCrossRest' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_large' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The new headline types and the new definitions printed as:

```text
FranklHeightSix.headline_of_boundedResidualLargeCrossRest : FranklHeightSix.HeightFive →
  FranklHeightSix.FranklTwelve →
    FranklHeightSix.VaughanThree →
      FranklHeightSix.BoundedResidualLargeCrossRest 3 →
        FranklHeightSix.BoundedResidualLargeCrossRest 4 → FranklHeightSix.Headline
FranklHeightSix.headline_of_large : FranklHeightSix.VaughanThree →
  ∀ {F : Finset (Finset ℕ)},
    FranklHeightSix.IsMinimum 6 F →
      1024 ≤ (FranklHeightSix.ground F).card → 4 * (FranklHeightSix.ground F).card + 10 ≤ F.card
def FranklHeightSix.BoundedResidualLargeCrossRest : ℕ → Prop :=
fun k =>
  ∀ (F : Finset (Finset ℕ)),
    FranklHeightSix.IsMinimum 6 F →
      ∀ (x y : ℕ),
        FranklHeightSix.CriticalPair F x y k →
          ∀ (E E' : Finset ℕ),
            FranklHeightSix.TwoZero F x y E E' k →
              FranklHeightSix.BoundedCrossFree F E E' → {A ∈ F | x ∈ A ∧ y ∈ A}.card ≤ (FranklHeightSix.ground F).card
def FranklHeightSix.BoundedCrossFree.{u_1} : {α : Type u_1} →
  [DecidableEq α] → Finset (Finset α) → Finset α → Finset α → Prop :=
fun {α} [DecidableEq α] F E E' =>
  FranklHeightSix.SmallCrossFree F E E' ∧
    (E' ⊆ E → FranklHeightSix.AtomicBlock F E ∧ (FranklHeightSix.ground F).card < 512) ∧
      (E ⊆ E' → FranklHeightSix.AtomicBlock F E' ∧ (FranklHeightSix.ground F).card < 512) ∧
        (¬E' ⊆ E ∧ ¬E ⊆ E' →
          (FranklHeightSix.AtomicBlock F E ∨ FranklHeightSix.AtomicBlock F E') ∧
            (¬FranklHeightSix.AtomicBlock F E →
                (FranklHeightSix.ground F \ E).card ≤ 4 ∧
                  4 ≤ (FranklHeightSix.ground F \ E').card ∧ (FranklHeightSix.ground F).card < 64) ∧
              (¬FranklHeightSix.AtomicBlock F E' →
                (FranklHeightSix.ground F \ E').card ≤ 4 ∧
                  4 ≤ (FranklHeightSix.ground F \ E).card ∧ (FranklHeightSix.ground F).card < 64) ∧
                (FranklHeightSix.ground F).card < 1024)
def FranklHeightSix.AtomicBlock.{u_1} : {α : Type u_1} → [DecidableEq α] → Finset (Finset α) → Finset α → Prop :=
fun {α} [DecidableEq α] F E =>
  ∀ a ∈ FranklHeightSix.ground F \ E, (FranklHeightSix.ground F \ FranklHeightSix.avoidTop F a).card ≤ 1
```

`BoundedResidualLargeCrossRest`, `BoundedCrossFree` and `AtomicBlock` are definitions of
propositions, so they have no `#print axioms` line.

### 24.7 `leanchecker` replay

This uses the setup of §8, one run per module, against the fresh output of §24.4. The script was run
twice. No run printed any output, and both ended with `LEANCHECKER_STATUS=0`.

| Module (`MathProofs.FranklHeightSix.…`) | Exit | Wall time (s) | Max RSS (MiB), run 1 | Max RSS (MiB), run 2 |
|---|---:|---:|---:|---:|
| `Band.TwoZero.Scalar` | 0 | 1.4 / 1.3 | 1475 | 1476 |
| `Band.NestedGap.Scalar` | 0 | 1.1 / 1.2 | 1462 | 1462 |
| `Basic` | 0 | 1.1 / 1.1 | 1445 | 1446 |
| `Height` | 0 | 1.1 / 1.1 | 1454 | 1455 |
| `Deletion` | 0 | 1.1 / 1.1 | 1447 | 1448 |
| `Small` | 0 | 1.1 / 1.1 | 1448 | 1449 |
| `Minimality` | 0 | 1.1 / 1.1 | 1449 | 1450 |
| `LargeClosure` | 0 | 1.1 / 1.1 | 1449 | 1450 |
| `Staircase` | 0 | 1.2 / 1.2 | 1453 | 1453 |
| `CrossBound` | 0 | 1.2 / 1.2 | 1462 | 1463 |
| `LowWeight` | 0 | 1.2 / 1.2 | 1473 | 1474 |
| `Floor` | 0 | 1.2 / 1.2 | 1559 | 1560 |
| `Trim` | 0 | 1.1 / 1.1 | 1553 | 1555 |
| `Vaughan` | 0 | 1.1 / 1.1 | 1555 | 1555 |
| `Band.Basic` | 0 | 1.3 / 1.2 | 1555 | 1556 |
| `Band.ExceptionalPair` | 0 | 1.3 / 1.2 | 1554 | 1557 |
| `Band.TwoZero` | 0 | 2.4 / 2.4 | 3226 | 3752 |
| `Band.NestedGap` | 0 | 1.6 / 1.5 | 2208 | 2076 |
| `Band.OneOne.Scalar` | 0 | 1.8 / 1.8 | 1469 | 1469 |
| `Band.OneOne` | 0 | 2.6 / 2.7 | 3098 | 3147 |
| `Band.Incomparable` | 0 | 3.5 / 3.2 | 5140 | 6817 |
| `Band.Incomparable.Scalar` | 0 | 2.0 / 2.0 | 1473 | 1475 |
| `Band.TwoZero.Geometry` | 0 | 1.3 / 1.3 | 1569 | 1569 |
| `Band.Incomparable.Attached` | 0 | 1.6 / 1.6 | 1578 | 1579 |
| `Band.Incomparable.BothAtomic` | 0 | 1.6 / 1.5 | 1583 | 1584 |
| `Band.NestedSmall.Scalar` | 0 | 1.6 / 1.6 | 1479 | 1479 |
| `Band.NestedSmall` | 0 | 2.9 / 2.9 | 2812 | 2894 |
| `FourthBand.Scalar` | 0 | 1.4 / 1.4 | 1465 | 1465 |
| `FifthBand.Scalar` | 0 | 1.3 / 1.3 | 1470 | 1470 |
| `Band.Exceptional` | 0 | 1.4 / 1.4 | 1559 | 1559 |
| `Band.Regular` | 0 | 1.6 / 1.6 | 1562 | 1562 |
| `ThirdBand.Scalar` | 0 | 1.2 / 1.2 | 1464 | 1464 |
| `ThirdBand` | 0 | 1.7 / 1.7 | 2201 | 2166 |
| `FourthBand` | 0 | 1.8 / 1.8 | 2449 | 2331 |
| `FifthBand` | 0 | 1.8 / 1.8 | 2365 | 2325 |
| `SixthBand.Scalar` | 0 | 1.3 / 1.3 | 1470 | 1470 |
| `SixthBand` | 0 | 1.9 / 1.9 | 2345 | 2563 |
| `LastBands` | 0 | 1.5 / 1.5 | 1574 | 1575 |
| `Band.BoundedResidual` | 0 | 1.1 / 1.1 | 1580 | 1581 |
| `Main` | 0 | 1.2 / 1.2 | 1583 | 1584 |

**A meter discrepancy, recorded rather than smoothed over.** The replay of `Band.Incomparable`, a
module whose source, imports and oleans are unchanged since §23.6, took 1.2 s and 1,566 MiB there and
2.8–3.5 s and 5.1–7.2 GiB here (four further direct runs: 7,181; 5,920; 5,664; 5,519 MiB);
`Band.TwoZero` likewise went from 1.8 s / 2,410 MiB to 2.3–2.4 s / 3.2–3.8 GiB, while its dependent
`Band.NestedGap` and every other unchanged module reproduced §23.6 within a few percent. The cause was
not found. What was checked: the toolchain is the same pinned 4.35.0 (same binary digests
`bf8d54e4…` for `lean`, `12c38901…` for `leanchecker`); the script prefixes `PATH` with that
toolchain, without which `leanchecker` resolves `Init.olean` from the machine's default 4.36.0 and
fails with "incompatible header" (reproduced, exit 1); the build log for this module reproduces §23.3
(1.7 s / 1,897 MiB). So the exit codes and the absence of output are the evidence, in two full runs
and six direct runs, all under the 16G cap; the peak-residence figures of §23.6 for these two modules
should not be relied on, and neither should the new ones be read as a property of the sources.

### 24.8 CI

`lean/Mathproofs.lean` imports `MathProofs.FranklHeightSix` (line 58), and the umbrella reaches all 40
modules: the axiom metaprogram imports only the umbrella and enumerates exactly those modules.
Every CI run is "Lean Action CI" (`leanprover/lean-action@v1` on `lean/`). WIP commits were pushed
to `lane/math-verify-138-wip-20261210` as work proceeded; the Lean and paper commits were then
pushed to that branch and to the PR head `brian/frankl-height-six-near-floor`.

| Head | Branch | Run (push) | Run (pull_request) | Result |
|---|---|---|---|---|
| `fad7870ca` (nested attached and large-`n` atomic, WIP) | WIP | 48796512676 (24m23s) | — | success |
| `e90de7131` (incomparable attached, WIP) | WIP | 48797537148 (19m44s) | — | success |
| `73f6860a3` (verified Lean head) | WIP | 48798917334 (25m43s) | — | success |
| `14d99d879` (paper, Lean tree `73f6860a3`) | WIP | 48800723943 (3m11s) | — | success |
| `14d99d879` (paper) | PR head | 48800728613 (31m13s) | 48800741951 (32m04s) | success, success |

Each of the three runs of §24.3 was followed with `gh run watch <run> --exit-status`, exit 0. After
the pushes the PR was open, a draft, `MERGEABLE` and `CLEAN`, with head `14d99d879`. It was not
merged, taken out of draft or commented on.

### 24.9 Paper

**Title.** *Minimum height-six Frankl counterexamples: four size bands and a reduction of the last
two* (draft, 10 December 2026), unchanged. Its source, PDF, README and root `CONTENTS.md` entry all
describe the same result and gap, and the Lean commit `73f6860a3`.

**What changed.** Section 12 adds, after the size-three exclusion: the attached/atomic vocabulary
(`AtomicBlock`, the height-two chain, traces and incidence); Theorem 12.16 (nested pairs: attached
excluded, atomic gives `n < 512`); Theorem 12.17 (incomparable pairs: four attached statements and
`n < 64` for one attached); Theorem 12.18 (both atomic gives `n < 1024`); Corollary 12.19
(`BoundedCrossFree`, `n < 1024`). Section 13 adds the bounded hypothesis, Proposition 13.10 (the
equivalence with the previous residual hypotheses), Theorem 13.11 (the headline from the bounded
hypotheses) and Theorem 13.12 (the headline for `n ≥ 1024` from `VaughanThree` alone). The
abstract, status table, scope, "what is not machine-checked" list, the
audit paragraph (G1 now discharged) and the verification record describe the smaller gap. The
status table was tightened to a smaller font and column padding after a first build produced a float
44 pt too large for the page; the final log has no oversized float.

**Mathematical review.** Each written proof was checked against the corresponding Lean module and
the dossier passage of §24.2. In Theorem 12.16 the bound `U + V + b ≤ n + q` is derived from the
rectangle unions being `E` or `E'`; the two arithmetic exclusions are stated for all `n ≥ 13`, both
bands and all gaps `1 ≤ q ≤ 4`. In Theorem 12.18 the two constants of the dossier are kept (`d_C ≤ 29`
for its "conservative 40", `78`, `79`, `110`). In Theorem 13.12 the floor, third and fourth bands are
re-derived from `n ≥ 8` without `HeightFive`, as `headline_of_large` does in Lean.

**Name check.** `namecheck.py` extracted 345 distinct `\lean{…}` names and compared them with the
1,645 constants of the fresh dump, allowing a namespace prefix: 327 match, 14 are not declarations
(the axiom names, commands, scanned tokens and commit names), and four have no match as expected.
Those four are `proper_fiber_cap`, a theorem in the dossier's `s4/DeficitTwo.lean`, and the scalar
parameters `W`, `Wt` and `Wb`.

**Build.** Tectonic 0.17.0, offline with its cached bundle, using the command of §15 and
`SOURCE_DATE_EPOCH=1796860800`. Two fresh builds produced byte-identical PDFs; both builds and
`cmp` exited 0. The final log has no overfull boxes, no oversized floats and no undefined
references. Its remaining messages are the four existing hyperref token warnings. `qpdf --check`
exited 0, and a JSON check found all 446 annotation rectangles inside their pages.

**PDF.** 34 pages, US letter, PDF 1.5, 278,614 bytes, not encrypted. `pdffonts` lists 22 fonts, all
embedded. The source is ASCII only. All 34 pages were rendered at 80 dpi; the title page, the status
table, the new results and the reduction pages were inspected. There is no clipping, overlap, missing
glyph or blank page.

**Digests (sha256).**

```text
aa1fa14a1903b3049d50b2ec200b19bccf3027b493762a90a086a582c6ba2d4f  paper.pdf
c1f6a355d8ddd6fc751eeeb5b841a167da2412d1cef410bcbf33e6226d7bc571  paper.tex
aee045e5d2863ed2226da8e65f574dee54d8de57cc1186ef1c6e49b1e7f63646  README.md
```

### 24.10 Files (sha256)

The Lean proof sources are byte-identical at `73f6860a3` and `14d99d879`. New or changed Lean and
scope files are:

```text
3352075f50f69627f84ee430b9b247a0e7c442e589a8c66d1a6ef148d047bf4e  lean/MathProofs/FranklHeightSix/Band/TwoZero/Geometry.lean
5985b7c12308e436c988874412a2182f71cab070b244e861f326bdf49a8b2a99  lean/MathProofs/FranklHeightSix/Band/NestedSmall/Scalar.lean
f692b2d1c5fc5555443f01166a2634ef92d1d1a59b8cf6b6d3ca4c3761eebf19  lean/MathProofs/FranklHeightSix/Band/NestedSmall.lean
caa29c130da0d36f1e86694da409db72ad90ae8b46683ff7a9232deab888238e  lean/MathProofs/FranklHeightSix/Band/Incomparable/Scalar.lean
6779dec6a7a406661deb8ff5eac68790cca00d5b77a3cb789bf3f443b87921d0  lean/MathProofs/FranklHeightSix/Band/Incomparable/Attached.lean
9f8c87bf3c77ae404ac785bee3a92184949208280b88b52b86ac60d5db1096c4  lean/MathProofs/FranklHeightSix/Band/Incomparable/BothAtomic.lean
7f8c55b718b379e2dcdf8998ea87a6426920b4ca136f16a5654114d003be67ba  lean/MathProofs/FranklHeightSix/Band/BoundedResidual.lean
1e449de14925cef25229478659be8158e683abba1d43ec1f4f799a4da9bac522  lean/MathProofs/FranklHeightSix/Main.lean
152d2dbf6e511faeabbf06f67ab1e72db5ae7f14511646eba2ce4b499a71bd32  lean/MathProofs/FranklHeightSix.lean
03c4ec03ad68dd445caa65f9eeb38f13da97ee4a297872d77194bb5513a2fb49  lean/docs/frankl-height-six-near-floor.md
8b411bb8a7ebbfe9e8b50184724bcd96041329f12e20be901b24af7498ebb0b3  CONTENTS.md
```

The other 32 Lean files retain their §22.9 and §23.9 digests.

### 24.11 Bar

| Bar item | Result |
|---|---|
| `Headline` proved modulo only the PR-carried named hypotheses | **Not met.** It is proved from `HeightFive`, `FranklTwelve` and `VaughanThree`, plus `BoundedResidualLargeCrossRest 3` and `BoundedResidualLargeCrossRest 4`, the purely bounded (`n < 1024`) exact gap. For `n ≥ 1024` it is proved from `VaughanThree` alone (`headline_of_large`). |
| `ResidualLargeCrossRest 3` and `ResidualLargeCrossRest 4` discharged | **Not met.** Every attached nested pair is excluded (audit gap G1 discharged), every attached incomparable pair except one-attached-with-atomic-`c ≥ 4` is excluded, and all three infinite tails (`n ≥ 64`, `n ≥ 512`, `n ≥ 1024`) are excluded. Given `FranklTwelve` and `VaughanThree` the bounded gap is equivalent to the previous ones. |
| Prior hypotheses never weakened | Yes. `Headline`, `HeightFive`, `FranklTwelve`, `VaughanThree` and every earlier hypothesis definition are byte-identical in type and body (1,196 and 1,229 old constants unchanged in the two comparisons); the new hypothesis `BoundedResidualLargeCrossRest` is strictly stronger than `SmallResidualLargeCrossRest`. |
| Fresh build | 41 of 41 files exit 0, with warnings as errors and no messages (§24.4) |
| No `sorry`, `admit` or `native_decide` | None (§24.5) |
| `#print axioms`: standard only | Yes. 1,509 theorems and 136 other constants use only `propext`, `Classical.choice` and `Quot.sound`; all 143 printed theorem audits agree (§24.6). |
| `leanchecker` replay | 40 of 40 modules exit 0, twice (§24.7) |
| Paper PDF present, claiming exactly what Lean proves | Yes. `paper.pdf`, 34 pages, built twice identically from `paper.tex`; names and mathematical claims checked (§24.9). |
| `CONTENTS.md` entry | Yes, updated to the bounded gap and the `n ≥ 1024` headline. |
| Disk floor | More than 1.5 TB free throughout; builds one at a time under the shared lock. |
| No merge, no un-draft, no PR comment | None. |
| CI | Success on all six runs of §24.8. |

## 25. Tranche 7: complete nested and one-attached exclusions (math-formalize7-138)

**Verdict: PARTIAL (headline).** `FranklHeightSix.Headline` (`|F| ≥ 4n + 10` for all `n`) is still not
proved. It is proved for every `n ≥ 1024` from `VaughanThree` alone (`headline_of_large`), as in §24.
With standard axioms only, Lean now also proves, for bands `k = 3, 4` on `n ≥ 13` points with at most
two three-element members through each point:

- **No nested pair exists.** `TwoZero.nested_absurd`: a `TwoZero` pair with `E' ⊆ E` or `E ⊆ E'` is
  impossible. An attached smaller complement was already excluded (§24,
  `TwoZero.nested_attached_absurd`); an atomic one is now excluded for all `n ≥ 13`
  (`TwoZero.nested_atomic_absurd`, new), with no finite check. This replaces the dossier's two nested
  censuses (`s4/nested_both_final.cpp`, `s5/nested_both_lambda1_joint.cpp`, ranges `13 ≤ n ≤ 511`).
- **No incomparable pair with an attached complement exists.** Besides §24's exclusions (size at
  least five, both attached, paired with size three), one attached complement (`b ∈ {3, 4}`) with one
  atomic complement (`c ≥ 4`) is now impossible for all `n ≥ 13`
  (`TwoZero.incomparable_one_attached_absurd`, new), with no finite check. This replaces the dossier's
  two one-attached censuses (`s4/one_attached.cpp`, `s5/one_attached.cpp`, ranges `13 ≤ n ≤ 63`).
- **`BoundedCrossFree` is restated, strictly smaller.** It now says exactly: the two members are
  incomparable, both complements are atomic (`AtomicBlock`), and `n < 1024`. Every `TwoZero` pair
  satisfies it (`TwoZero.boundedCrossFree`), so every `TwoZero` pair has `n < 1024`
  (`TwoZero.card_lt_1024`, `CriticalPair.card_lt_1024`, statements unchanged from §24).
- `HeightFive → FranklTwelve → VaughanThree → BoundedResidualLargeCrossRest 3 →
  BoundedResidualLargeCrossRest 4 → Headline` (`headline_of_boundedResidualLargeCrossRest`), and
  the equivalences of §24 between `BoundedResidualLargeCrossRest`, `SmallResidualLargeCrossRest` and
  `ResidualLargeCrossRest`, are unchanged; the new `BoundedCrossFree` implies the old one, so the
  hypothesis `BoundedResidualLargeCrossRest k` now ranges over a strictly smaller set of pairs.

**Exact remaining gap: `BoundedResidualLargeCrossRest 3` and `BoundedResidualLargeCrossRest 4`.**
They are purely bounded (`n < 1024`) and consist of one family, in each band:
incomparable pairs with two atomic complements, not both of size `3`, and `13 ≤ n ≤ 1023`.

These are the ranges of the dossier's two both-atomic C++ censuses (`s4/both_atomic.cpp`,
`s5/both_atomic.cpp`), which are not formalized. The three published inputs remain hypotheses for the
full headline. No prior hypothesis or endpoint was weakened or changed: the only old declaration whose
body changed is the definition `BoundedCrossFree`, and it became stronger (§25.6).

The verified Lean head is **`ba36279f5`**. The paper commit **`f2d3830a7`** has a byte-identical `lean`
tree (`git diff --quiet ba36279f5 f2d3830a7 -- lean` exits 0). Both are on the WIP branch
`lane/math-verify-138-wip-20261210` and on the PR head branch `brian/frankl-height-six-near-floor`.
The Lean commits add `Band/TwoZero/Symmetry.lean`, `Band/Incomparable/OneAttachedScalar.lean`,
`Band/Incomparable/OneAttached.lean`, `Band/NestedSmall/CompleteScalar.lean` and
`Band/NestedSmall/Complete.lean`, restate `Band/BoundedResidual.lean`, and update `Main.lean`, the
umbrella, two module headers and the scope document.


### 25.1 Route, and what changed since section 24

Target 2 of the brief allowed either kernel-checked census certificates or an analytic exclusion. The
lane first explored the three residual families as integer constraint systems (scripts preserved in
the workshop scratch, `~/projects/math/scratch/math-formalize7-138-exploration/`, with a README; they
are exploratory, not formalized and not cited). Families 1 (nested atomic) and 2 (one-attached) turned
out to be refutable for every `n ≥ 13` from inequalities that are all Lean lemmas once three ideas are
added, so the analytic route was chosen for them:

* keep both rectangle products on the left of the `W_out` ceiling, instead of bounding `W_out` by a
  linear function of `R` (`TwoZero.wout_incomparable_tight`, `TwoZero.wout_B_nested_le`);
* use `max((d − 1)², 3d)`, not `(d − 1)²` alone, next to a per-row quota on the active rows
  (`TwoZero.wout_ge_max_sq_three`, `TwoZero.wout_ge_both_active`, `TwoZero.wout_B_nested_ge`);
* bound each active row from below by a five-level projection quota `projQ`
  (`TwoZero.projQ_le_inter_incomparable`), so that quota three gives `W_out ≥ 3(n + 1)` and quota at
  most two leaves finitely many quota pairs with a lower bound on the rectangle product.

These shared lemmas are in the new `Band/TwoZero/Symmetry.lean` together with `TwoZero.swap_xy`
(symmetry in `x` and `y`, used to choose which atomic block plays `C`), `TwoZero.shared_y_bound` and
`TwoZero.exclusive_avoid_quota_le` (proved for the remaining family; not yet used by an endpoint).

Family 3 (both-atomic) was not discharged. Its constraint system has no exact survivor for
`13 ≤ n ≤ 65` in the exploration, but the analytic cutoffs found leave small-`n` residuals in every
chain tried (`n ≥ 82` for `b, c ≥ 5` by the §24 chain, `n ≥ 37` for `b = c = 4`, and so on), so a
formalization would need several new sub-arguments. It is left as the next increment.

The §24 tail theorems `TwoZero.nested_atomic_large_absurd` (`n < 512`),
`TwoZero.nested_bounded` and `TwoZero.incomparable_one_attached_large_absurd` (`n < 64`) are kept:
they are true, their modules are imported by the new proofs, and the paper now presents them as
remarks after the complete exclusions.

Two corrections were made during certification and are recorded here. (i) The first Lean commit of the
harvest, `cb1a7453b`, carried a trailing space on one generated line of
`Band/NestedSmall/CompleteScalar.lean` (line 665), found by the layout scan of the exported tree; it
was removed in `ba36279f5` (whitespace only: the constant dump is byte-identical at both commits).
(ii) Reviewing the new scope note against `TwoZero.wout_incomparable_tight` before writing the paper
found that the note named the wrong product in the tight ceiling (the coefficient `|E' \ E|` multiplies
`P_B`, the other block's product); the note was corrected in `ba36279f5`. A first fresh build of the
tranche ran from the worktree at `cb1a7453b` and passed; all evidence below is from `git archive`
exports, as in §24.

### 25.2 Families, statement identity and relation to the dossier

The dossier is unchanged from the audited PR source:
`git diff --quiet 3b516ac15 f2d3830a7 -- research/dossiers/frankl-height-six-near-floor` exits 0.
The new proofs are not transcriptions: the dossier disposes of these two families by census, and its
analytic passages stop at the thresholds formalized in §24. The Lean theorems take exactly the
hypotheses that define the census families.

| Lean result | Family | Dossier passage | Departure |
|---|---|---|---|
| `incomparable_one_attached_absurd` | incomparable, `B` attached (`¬ AtomicBlock F E`), `C` atomic (`AtomicBlock F E'`) | `s4/INCOMPARABLE.md`, `s4/FINITE-METHOD.md` and `s4/one_attached.cpp` for `13 ≤ n ≤ 63`; `s4/ASYMPTOTIC.md` "Exactly one attached" for `n ≥ 64`; `s5/S5-INCOMPARABLE.md` | New argument for all `n ≥ 13`. From §24's exclusions `b ∈ {3, 4}` and `c ≥ 4`. Ceiling `R W_out(C) + 2(P_B + P_C) ≤ b P_B + 2R² + bR`; lower bound `W_out(C) ≥ max((d_C − 1)², 3 d_C) + (n + 1 − d_C)(q₁ + q₂)` with `q₁ ≤ q₂` by `swap_xy`. Quota `q₁ + q₂ ≥ 3` is refuted by `one_attached_g3_arith`. Quota at most two leaves `(0,0), (0,1), (0,2), (1,1)`: for `c ≥ 5` atomic three-cell incidence, the two-cell cap and `atomic_two_mono` refute them (`one_attached_c5_01`, `one_attached_c5_02`, `one_attached_c5_arith`); for `c = 4` total mass and Vaughan do (`one_attached_c4_arith`). The uniform ceiling `4 R W_out(C) + 8 P_C ≤ 8R² + 2(n − 4)² + 16R` (`one_attached_wout_upper`) is what uses the `2 P_C` term. The `(0,1)` case needs integrality at `n ∈ {13, 14, 15}` (the real-polynomial form starts at `n = 16`). |
| `nested_atomic_absurd`, `nested_absurd` | nested `E' ⊂ E`, `B = U \ E` atomic | `s4/NESTED-BOTH.md` "Variable supports and finite checks" and `nested_both_final.cpp` for `13 ≤ n ≤ 511`; `s5/S5-NESTED-AND-ONE.md` | New argument for all `n ≥ 13`, built on §24's `Q`-trace lemmas. Every member of `D00(E)` has empty or full `Q`-trace (`q_trace_empty_or_full_00`), which gives the three-cell bound at a gap point `F_full + (d − 1) + U + V ≤ r + 2 + u + v` (`card_qfull_le_three_cell`). With quotas `g_U, g_V` on the rectangle sides of `E` (`g_V ≤ g_U` by `swap_xy`): `W_out(B) ≥ max((d − 1)², 3d) + (n + 1 − d − F_full)(g_U + g_V + q − 2) + F_full(g_U + g_V − 2 + q)` (`wout_B_nested_ge`) against `R W_out(B) + 2UV ≤ q uv + 2R² + qR` (`wout_B_nested_le`). Pure arithmetic (`nested_atomic_dispatch`): quota three on both kinds of rows is refuted by `nested_min_act_three_arith`; otherwise `b = 3`, `b = 4` by total mass (`nested_b3_small_arith`, `nested_b4_small_arith`) and `b ≥ 5` in the twelve cases `(q, g_U, g_V)` with both quotas at most two (`nested_b5_00` … `nested_b5_wb2`), each a polynomial inequality valid for all `n ≥ 13`. |

The hypotheses `3 ≤ k ≤ 4`, `13 ≤ n` and sparse triples are those of every earlier `(2, 0)` result.
The gap bound `1 ≤ q ≤ 4` is not a hypothesis of `nested_atomic_absurd`: every nested `TwoZero` pair
has it by `TwoZero.nestedGapSmall` (§22), applied inside the proof.


### 25.3 Commands and exit codes

Here `$CERT` is the lane's certification directory (under the session `TMPDIR`), `$TOOLS` is the
`scratchpad/tools` directory of §21–§24, and `$OUT` is `$CERT/build`, which did not exist before the
fresh build.

| Check | Command | Exit |
|---|---|---|
| Export | `git archive ba36279f5 lean/MathProofs/FranklHeightSix lean/MathProofs/FranklHeightSix.lean \| tar -x -C $CERT/tree` | 0 |
| Fresh build | `python3 -I $TOOLS/fresh_build.py $CERT/tree/lean $OUT` | 0 for each of 46 files; final status 0 |
| Axioms | `$TOOLS/run_lean.sh $OUT $CERT/Axioms.lean` (§24's file plus 8 new lines) | 0 |
| `leanchecker` | `python3 -I $TOOLS/leanchecker_all.py $CERT/tree/lean $OUT`, twice | 0 for each of 45 modules; final status 0, both times |
| Type dump | `DUMP_OUT=$CERT/dump.tsv $TOOLS/run_lean.sh $OUT $TOOLS/Dump.lean` | 0 (2,209 constants) |
| Statement comparison | `python3 -I $TOOLS/compare_dumps.py` against the §24 dump (`t6final/dump.tsv`) | 0 differences among old declarations except `BoundedCrossFree` and its auxiliaries |
| Dump stability | `cmp` of the dumps at `cb1a7453b` and `ba36279f5` | 0 (byte-identical) |
| Forbidden tokens | the scan of §18.4 on the exported tree | 1 (no match) |
| Layout | Python check of line lengths, trailing whitespace and tabs on the exported tree | 0 (46 files, 12,254 lines) |
| Dossier | `git diff --quiet 3b516ac15 f2d3830a7 -- research/dossiers/frankl-height-six-near-floor` | 0 |
| Lean tree | `git diff --quiet ba36279f5 f2d3830a7 -- lean` | 0 |
| Paper names | `python3 -I $TOOLS/namecheck.py paper.tex $CERT/dump.tsv` | 0 |
| Paper | the Tectonic command of §15, twice into `$CERT/paper-a` and `$CERT/paper-b`, then `cmp` | 0, 0, 0 |
| PDF structure | `qpdf --check $CERT/paper-a/paper.pdf` | 0 |
| PDF annotations | JSON bounds check over all annotation rectangles | 0 (454 rectangles, none outside a page) |
| PDF rendering | `pdftoppm -png -r 80 paper.pdf $CERT/pages/p` | 0 (36 pages) |

All Lean steps used the shared lock `/home/derekblair/projects/math/math-proofs/.git/lean-build.lock`
(the 296 lane held it for parts of the session; every step waited). There was more than 1.5 TB free
throughout. The build used the pinned Lean 4.35.0 (`lean --version`: `4.35.0`, commit `eb6cafb7290e`)
and the read-only Mathlib `56a00585` oleans, as in §5. No install, removal or configuration change was
made.

### 25.4 Fresh build

The source was the commit export of §25.3. Every module was compiled into the empty `$OUT`, one at a
time in import order, with `lean -DwarningAsError=true` and `MemoryMax=16G`. No module printed any
message. The script ended with `FRESH_BUILD_STATUS=0`.

| Module (`lean/MathProofs/…`) | Lines | Exit | Wall time (s) | Max RSS (MiB) |
|---|---:|---:|---:|---:|

| `Band/Incomparable/Scalar.lean` | 245 | 0 | 7.4 | 1968 |
| `Band/Incomparable/OneAttachedScalar.lean` | 333 | 0 | 10.7 | 2460 |
| `Band/TwoZero/Scalar.lean` | 203 | 0 | 5.5 | 1845 |
| `Band/NestedGap/Scalar.lean` | 39 | 0 | 1.4 | 1761 |
| `Basic.lean` | 160 | 0 | 0.7 | 1735 |
| `Height.lean` | 231 | 0 | 0.8 | 1758 |
| `Deletion.lean` | 100 | 0 | 0.7 | 1723 |
| `Small.lean` | 158 | 0 | 0.7 | 1740 |
| `Minimality.lean` | 234 | 0 | 0.8 | 1769 |
| `LargeClosure.lean` | 171 | 0 | 0.8 | 1740 |
| `Staircase.lean` | 231 | 0 | 1.0 | 1772 |
| `CrossBound.lean` | 232 | 0 | 0.8 | 1763 |
| `LowWeight.lean` | 141 | 0 | 0.9 | 1767 |
| `Floor.lean` | 167 | 0 | 1.0 | 1879 |
| `Trim.lean` | 167 | 0 | 0.9 | 1869 |
| `Vaughan.lean` | 63 | 0 | 0.7 | 1847 |
| `Band/Basic.lean` | 300 | 0 | 1.1 | 1880 |
| `Band/ExceptionalPair.lean` | 810 | 0 | 1.9 | 1927 |
| `Band/TwoZero.lean` | 413 | 0 | 1.5 | 1920 |
| `Band/NestedGap.lean` | 379 | 0 | 1.1 | 1906 |
| `Band/OneOne/Scalar.lean` | 275 | 0 | 2.5 | 1889 |
| `Band/OneOne.lean` | 418 | 0 | 2.0 | 1951 |
| `Band/Incomparable.lean` | 292 | 0 | 1.8 | 1912 |
| `Band/TwoZero/Geometry.lean` | 443 | 0 | 2.8 | 1940 |
| `Band/Incomparable/Attached.lean` | 450 | 0 | 7.4 | 1995 |
| `Band/Incomparable/BothAtomic.lean` | 596 | 0 | 2.6 | 2014 |
| `Band/TwoZero/Symmetry.lean` | 419 | 0 | 1.6 | 1975 |
| `Band/Incomparable/OneAttached.lean` | 142 | 0 | 2.7 | 1957 |
| `Band/NestedSmall/Scalar.lean` | 144 | 0 | 8.3 | 1892 |
| `Band/NestedSmall.lean` | 786 | 0 | 7.1 | 2107 |
| `Band/NestedSmall/CompleteScalar.lean` | 827 | 0 | 20.0 | 3451 |
| `Band/NestedSmall/Complete.lean` | 405 | 0 | 3.3 | 2001 |
| `FourthBand/Scalar.lean` | 182 | 0 | 3.6 | 1843 |
| `FifthBand/Scalar.lean` | 128 | 0 | 3.5 | 1808 |
| `Band/Exceptional.lean` | 299 | 0 | 1.5 | 1910 |
| `Band/Regular.lean` | 255 | 0 | 1.6 | 1941 |
| `ThirdBand/Scalar.lean` | 100 | 0 | 1.6 | 1804 |
| `ThirdBand.lean` | 62 | 0 | 1.0 | 1882 |
| `FourthBand.lean` | 61 | 0 | 1.0 | 1876 |
| `FifthBand.lean` | 98 | 0 | 1.1 | 1894 |
| `SixthBand/Scalar.lean` | 119 | 0 | 6.4 | 1805 |
| `SixthBand.lean` | 121 | 0 | 1.2 | 1901 |
| `LastBands.lean` | 133 | 0 | 1.3 | 1922 |
| `Band/BoundedResidual.lean` | 91 | 0 | 0.7 | 1887 |
| `Main.lean` | 518 | 0 | 0.9 | 1921 |
| `FranklHeightSix.lean (umbrella)` | 113 | 0 | 0.6 | 1865 |

| **Total** | **12,254** | | | |

The slowest and largest module is the new `Band/NestedSmall/CompleteScalar.lean` (20.0 s, 3,451 MiB);
every other module took at most 10.7 s and 2,460 MiB.


### 25.5 Forbidden tokens and layout

The scan of §18.4 on the exported tree finds no `sorry`, `admit`, `native_decide`, `axiom`,
`implemented_by`, `extern`, `unsafe`, `maxHeartbeats`, `skipKernelTC` or `decide +kernel`. The
`decide` tokens are the plain finite one at `LowWeight.lean:69` and the term-level
`decide (E \ E' ⊆ X)` used as a Boolean tag in an injection, now at `NestedSmall.lean:397` (it moved
by three lines of module documentation); neither is a kernel decision procedure. The new modules use
`omega`, `linarith` and `nlinarith only [...]` over explicit hypotheses, and no `decide`. The only
`set_option` lines are still the nine local `set_option hygiene false in` declarations in
`Band/ExceptionalPair.lean`. No line is longer than 100 characters, no line has trailing whitespace
and no file has a tab (after the fix recorded in §25.1).

### 25.6 Axioms

`Axioms.lean` of §24 with eight added `#print axioms` lines, run against the fresh build. Output:

```
modules: 45; theorems: 2070; other constants: 139
axioms used (union, sorted): [Classical.choice, Quot.sound, propext]
constants with a non-standard axiom: 0 []
'FranklHeightSix.TwoZero.nested_atomic_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.nested_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.incomparable_one_attached_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.boundedCrossFree' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.card_lt_1024' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.CriticalPair.card_lt_1024' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_boundedResidualLargeCrossRest' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_large' depends on axioms: [propext, Classical.choice, Quot.sound]
```

In total 2,070 theorems and 139 other constants (compiler-generated auxiliaries included) in 45
modules use exactly `propext`, `Classical.choice` and `Quot.sound`; no constant uses another axiom.
All 148 `#print axioms` lines (the 140 of §24 and these 8) print the same three.

The type-dump comparison against the §24 dump found **1,636 identical old constants**; of the other
nine, one is the definition `BoundedCrossFree`, whose body changed from a five-clause residual
predicate to

```
SmallCrossFree F E E' ∧ ¬ E' ⊆ E ∧ ¬ E ⊆ E' ∧ AtomicBlock F E ∧ AtomicBlock F E' ∧ (ground F).card < 1024
```

(strictly stronger than the old one: the old nested clauses follow from `¬ E' ⊆ E` and `¬ E ⊆ E'`, and
its incomparable clauses from the two `AtomicBlock` conjuncts and `n < 1024`), and eight are
compiler-generated auxiliaries of `BoundedCrossFree.card_lt_1024` and `TwoZero.boundedCrossFree`, whose
proofs changed with it. There are 571 new constants (56 declarations and their auxiliaries). No
theorem statement changed; `Headline`, `HeightFive`, `FranklTwelve`, `VaughanThree`, `BandRest`,
`AtMostOneExtra`, `TwoLargeCrossRest`, `ResidualLargeCrossRest`, `SmallResidualLargeCrossRest`,
`BoundedResidualLargeCrossRest`, `TwoZero.card_lt_1024`, `CriticalPair.card_lt_1024`,
`headline_of_boundedResidualLargeCrossRest` and `headline_of_large` are byte-for-byte the types of
§24.

### 25.7 `leanchecker` replay

`leanchecker` from the pinned 4.35.0 toolchain replayed every module of the fresh build in the kernel,
twice. All 45 modules exited 0 with empty output, both times (`LEANCHECKER_STATUS=0`). First run:

| Module (`MathProofs.FranklHeightSix.…`) | Exit | Wall time (s) | Max RSS (MiB) |
|---|---:|---:|---:|

| `Band.Incomparable.Scalar` | 0 | 2.2 | 1473 |
| `Band.Incomparable.OneAttachedScalar` | 0 | 4.6 | 1502 |
| `Band.TwoZero.Scalar` | 0 | 1.5 | 1474 |
| `Band.NestedGap.Scalar` | 0 | 1.3 | 1462 |
| `Basic` | 0 | 1.2 | 1444 |
| `Height` | 0 | 1.2 | 1453 |
| `Deletion` | 0 | 1.2 | 1448 |
| `Small` | 0 | 1.2 | 1449 |
| `Minimality` | 0 | 1.2 | 1450 |
| `LargeClosure` | 0 | 1.2 | 1450 |
| `Staircase` | 0 | 1.3 | 1455 |
| `CrossBound` | 0 | 1.3 | 1462 |
| `LowWeight` | 0 | 1.3 | 1473 |
| `Floor` | 0 | 1.3 | 1561 |
| `Trim` | 0 | 1.3 | 1553 |
| `Vaughan` | 0 | 1.3 | 1555 |
| `Band.Basic` | 0 | 1.4 | 1556 |
| `Band.ExceptionalPair` | 0 | 1.4 | 1555 |
| `Band.TwoZero` | 0 | 3.3 | 4889 |
| `Band.NestedGap` | 0 | 1.9 | 2095 |
| `Band.OneOne.Scalar` | 0 | 2.0 | 1468 |
| `Band.OneOne` | 0 | 3.1 | 3099 |
| `Band.Incomparable` | 0 | 6.5 | 10494 |
| `Band.TwoZero.Geometry` | 0 | 1.5 | 1569 |
| `Band.Incomparable.Attached` | 0 | 1.7 | 1578 |
| `Band.Incomparable.BothAtomic` | 0 | 1.8 | 1583 |
| `Band.TwoZero.Symmetry` | 0 | 1.6 | 1586 |
| `Band.Incomparable.OneAttached` | 0 | 1.6 | 1589 |
| `Band.NestedSmall.Scalar` | 0 | 1.8 | 1478 |
| `Band.NestedSmall` | 0 | 10.6 | 7819 |
| `Band.NestedSmall.CompleteScalar` | 0 | 8.9 | 1514 |
| `Band.NestedSmall.Complete` | 0 | 1.7 | 1605 |
| `FourthBand.Scalar` | 0 | 1.5 | 1465 |
| `FifthBand.Scalar` | 0 | 1.5 | 1470 |
| `Band.Exceptional` | 0 | 1.6 | 1558 |
| `Band.Regular` | 0 | 1.8 | 1561 |
| `ThirdBand.Scalar` | 0 | 1.4 | 1464 |
| `ThirdBand` | 0 | 1.9 | 2337 |
| `FourthBand` | 0 | 2.1 | 2364 |
| `FifthBand` | 0 | 2.1 | 2447 |
| `SixthBand.Scalar` | 0 | 1.5 | 1470 |
| `SixthBand` | 0 | 2.2 | 2346 |
| `LastBands` | 0 | 1.7 | 1573 |
| `Band.BoundedResidual` | 0 | 1.3 | 1592 |
| `Main` | 0 | 1.4 | 1598 |

The second run has the same exit codes and output; only timings and resident sizes differ (at most
10.4 s, at most 11,047 MiB).

**Meter note (continued from §24.7).** The resident sizes reported for three modules whose sources and
imports did not change in this tranche are again far above their §23 values: `Band.Incomparable` 10,494
and 11,047 MiB (§24: 5–7 GiB; §23: about 1.5 GiB), `Band.NestedSmall` 7,819 and 7,739 MiB,
`Band.TwoZero` 4,889 and 5,539 MiB. `Band.Incomparable`, `Band.NestedSmall` and `Band.TwoZero` import
none of the new modules, so these replays check the same environments as in §24 and the growth is not
explained by the sources. The cause is still unknown. The replays stayed inside the 16G cap, exited 0
with empty output in both full runs, and the `lean` build of the same modules reports 1.9–2.1 GiB
(§25.4).


### 25.8 CI

All runs are the workflow `Lean Action CI` (`.github/workflows/lean_action_ci.yml`, unchanged); each
was watched with `gh run watch <run> --exit-status`, which exited 0. Times are UTC.

| Run | Branch | Event | Head | Result | Created–completed |
|---|---|---|---|---|---|
| 48876307861 | `lane/math-verify-138-wip-20261210` | push | `9fd9c8348` | success | 2026-12-11 21:09:45–21:30:09 |
| 48917435137 | `lane/math-verify-138-wip-20261210` | push | `b147bb705` | success | 2026-12-12 02:09:40–02:28:37 |
| 48920589043 | `lane/math-verify-138-wip-20261210` | push | `cb1a7453b` | success | 2026-12-12 02:40:25–02:44:20 |
| 48922336774 | `brian/frankl-height-six-near-floor` (PR head) | push | `f2d3830a7` | success | 2026-12-12 02:58:16–03:20:22 |
| 48922340616 | `brian/frankl-height-six-near-floor` (PR head) | pull_request | `f2d3830a7` | success | 2026-12-12 02:58:18–03:32:07 |
| 48922334246 | `lane/math-verify-138-wip-20261210` | push | `f2d3830a7` | success | 2026-12-12 02:58:14–03:01:10 |

The verified Lean head `ba36279f5` was pushed together with the paper commit; the three runs at
`f2d3830a7` built a `lean` tree byte-identical to it (§25.3). The runs that the receipt commit itself
triggers at the final head are recorded in the tranche's `DONE` file, not here.

After the push, PR #138 is open, draft, `MERGEABLE` and `CLEAN` at head `f2d3830a7`. It was not merged,
not un-drafted and not commented on. Master had not moved: `origin/master` is `07cd3e281` and is an
ancestor of the head, so nothing was merged.

### 25.9 Paper

**Title.** *Minimum height-six Frankl counterexamples: four size bands and a reduction of the last
two* (draft, 10 December 2026), unchanged. Its source, PDF, README and root `CONTENTS.md` entry all
describe the same result and gap, and the Lean commit `ba36279f5`.

**What changed.** Section 12: Theorem 12.16 now states that no nested pair exists (attached or
atomic smaller complement); its proof keeps the attached half and gives the new argument for the
atomic half, and Remark 12.17 records the earlier tail bound `n < 512`
(`TwoZero.nested_atomic_large_absurd`). Theorem 12.18, item 4, is now "one complement block attached
and the other atomic is impossible", with the new proof; Remark 12.19 records the earlier `n < 64`
bound (`TwoZero.incomparable_one_attached_large_absurd`). Theorem 12.20 (both atomic gives
`n < 1024`) is unchanged. Corollary 12.21 restates `BoundedCrossFree` (incomparable, two atomic
complements, `n < 1024`) with a three-line proof. Section 13's description of the sixth hypothesis
is updated accordingly. The abstract, the status table, the introduction, the
"what is not machine-checked" list, Section 15 (which now says that four of the six censuses are
replaced by proofs) and the scope section describe the smaller gap; the verification record carries
the new counts. Two remarks were inserted, so the former Remark 12.16 is now Remark 12.22; the
README's pointers were updated.

**Mathematical review.** Each new written proof was checked against its Lean module and the
statements quoted in §25.2: the ceilings (`R W_out(C) + 2(P_B + P_C) ≤ b P_B + 2R² + bR`,
`R W_out(B) + 2UV ≤ q uv + 2R² + qR`), the lower bounds with `max((d − 1)², 3d)` and the quotas, the
incidence bounds and the case lists are those of `OneAttached.lean`, `Complete.lean` and the two
scalar modules. All exclusions are stated for `n ≥ 13`, both bands and, where applicable, all gaps
`1 ≤ q ≤ 4`. The two earlier tail proofs were moved into remarks without change.

**Name check.** `namecheck.py` extracted 372 distinct `\lean{…}` names and compared them with the
2,209 constants of the fresh dump, allowing a namespace prefix: 354 match, 14 are not declarations
(the axiom names, commands, scanned tokens and commit names), and four have no match, as in §24
(`proper_fiber_cap`, a theorem in the dossier's `s4/DeficitTwo.lean`, and the scalar parameters `W`,
`Wt`, `Wb`). A draft named `nested_atomic_dispatch` with a wrong namespace; the check caught it and
the final source has the right name.

**Build.** Tectonic 0.17.0, offline with its cached bundle, using the command of §15 and
`SOURCE_DATE_EPOCH=1796860800`. Two fresh builds produced byte-identical PDFs; both builds and
`cmp` exited 0. The final log has no overfull boxes, no oversized floats and no undefined
references. It has 16 underfull lines (15 in §24), all in paragraphs set around long monospace Lean
names; the one new line is in the head of Theorem 12.16, whose list of Lean names changed. The four
hyperref token warnings are those of §15. `qpdf --check` exited 0, and a JSON check found all 454
annotation rectangles inside their pages.

**PDF.** 36 pages, US letter, PDF 1.5, 288,772 bytes, not encrypted. `pdffonts` lists 22 fonts, all
embedded. The source is ASCII only. All 36 pages were rendered at 80 dpi. The title page, the status
table, the introduction, the pages of Theorems 12.16–12.20 and Remarks 12.17, 12.19 and 12.22, the
reduction pages, the verification record and the last two pages were inspected; eleven of these
pages were inspected again from the final build (the commit reference changed after the first
inspection, on pages 2 and 33 only). There is no clipping, overlap, missing glyph or blank page.

**Digests (sha256).**

```
9ae125fd3dfa9b66bc88554cd3f052c27c2153c2e8026dc9d26ced13384bd442  paper.pdf
ae7226487d7c7c5df9225be3617d38cf30791bdaeeaaf23ce55e4003c2abb4a7  paper.tex
b808fd4b4151569d5591f66952f654327d006b1bf255864765db56f6244d8d54  README.md
6c078c1e65c76aca7c510e14769ac7c61cebdb91f7adb235e98552a4893d6357  CONTENTS.md (root)
```

### 25.10 Files (sha256)

The Lean proof sources are byte-identical at `ba36279f5` and `f2d3830a7`. New or changed Lean and
scope files, against `73f6860a3`:

```
607484fd1491576f728c63a11a0f5a863846832eef99976fd99b783f8f2d5088  lean/MathProofs/FranklHeightSix.lean
bf3fd05d6660a3a80ad92c903f20955037c344c428cab3c07f851720c70e00a5  lean/MathProofs/FranklHeightSix/Band/BoundedResidual.lean
e67aeee0a89181d75b61e72d084be316d708ce21aabd3e8879f049cc222ddafa  lean/MathProofs/FranklHeightSix/Band/Incomparable/Attached.lean
99df8ccd30b87f106c7fe451e9b8d3724184d0f2c47bf811eaab96b6632c0e4e  lean/MathProofs/FranklHeightSix/Band/Incomparable/OneAttached.lean
73794e74a24a75e2b89f06c83252199d6b596c2ca59308284d9c90e8d2e4b7b5  lean/MathProofs/FranklHeightSix/Band/Incomparable/OneAttachedScalar.lean
7a5dd83d2ce65ba9bbd0439714f465e5f286caa3a994b80c0ec72b2b887253c1  lean/MathProofs/FranklHeightSix/Band/NestedSmall.lean
b25279f6bacabae866040489ac210af7fbe0c0a0de2a0cd426862aff6073cf5a  lean/MathProofs/FranklHeightSix/Band/NestedSmall/Complete.lean
9a4b5ad4f664a944efe200735b752e5720baa36b6dcd32fd9182ff4969ee47e1  lean/MathProofs/FranklHeightSix/Band/NestedSmall/CompleteScalar.lean
2016a75670a60c19d56d9c0e314efdf7c55d16523bb9baf6fbf4a27feaf7c4a6  lean/MathProofs/FranklHeightSix/Band/TwoZero/Symmetry.lean
db4f24e1fdcdd71ad34dbf8d387aeda26e735cd6c2b3ccadc7084d2b3144e7dc  lean/MathProofs/FranklHeightSix/Main.lean
96408894746f0a8241873f978016e3b2584bb5772705d9c6003255b38c7aa3f5  lean/docs/frankl-height-six-near-floor.md
```

The paper files are listed in §25.9. The other 36 Lean files of the development are unchanged from
§24.

### 25.11 Bar

The bar of §18.10 is not met: `Headline` is not proved unconditionally, and `BoundedResidualLargeCrossRest
3` and `4` remain hypotheses for `13 ≤ n ≤ 1023`. The verdict is **PARTIAL**, as in §18–§24, with the
gap strictly smaller than in §24:

| | §24 | §25 |
|---|---|---|
| nested, attached `B` | impossible for all `n ≥ 13` | unchanged |
| nested, atomic `B` | `n < 512` | impossible for all `n ≥ 13` |
| incomparable, one attached and one atomic | `n < 64` | impossible for all `n ≥ 13` |
| incomparable, both atomic | `n < 1024` | `n < 1024` (unchanged) |
| families left to the dossier's censuses | three (six census programs) | one (two census programs) |
| `BoundedCrossFree` | nested or incomparable residual | incomparable, two atomic complements |

What the full headline still needs: `HeightFive`, `FranklTwelve`, `VaughanThree` (published inputs,
unchanged) and the exclusion of incomparable pairs with two atomic complements for `13 ≤ n ≤ 1023`.
The next increment suggested by the exploration is a single-sided argument on the atomic side for
`min(b, c) ≤ 4` and the §24 chain with `atomic_agg_mono` at `m = 4` for `b, c ≥ 5`, with a separate
argument for small `n`; see the README of the exploration directory. No census was replayed in this
tranche (the dossier is unchanged and its replays are recorded in §10).

## 26. Tranche 8: complete both-atomic exclusion and discharge of all residual case hypotheses (math-formalize8r-138)

**Verdict: PARTIAL (external published inputs & PDF rebuild pending).** All six size bands, audit gap G1,
and all six C++ census families of PR #138 are now completely machine-checked in Lean 4 with standard
axioms only (`propext`, `Classical.choice`, `Quot.sound`). Specifically, Lean now proves:

- **No incomparable both-atomic `TwoZero` pair exists for any `n ≥ 13`.**
  `TwoZero.incomparable_both_atomic_absurd` rules out incomparable pairs with both complements atomic in
  bands `k = 3, 4` for every `n ≥ 13` (given sparse triples). This replaces the final two of the
  dossier's six C++ censuses (`s4/both_atomic.cpp`, `s5/both_atomic.cpp`, ranges `13 ≤ n ≤ 1023`).
- **No `TwoZero` pair and no critical pair of the fifth or sixth band exists for any `n ≥ 13`.**
  `TwoZero.absurd` and `CriticalPair.absurd` combine `TwoZero.nested_absurd` (§25),
  `TwoZero.incomparable_one_attached_absurd` (§25), and `TwoZero.incomparable_both_atomic_absurd` (§26).
- **All residual PR case hypotheses are discharged from `FranklTwelve` and `VaughanThree`.**
  `boundedResidualLargeCrossRest_of_published`, `bandRest_of_published` (`k = 3, 4`), and
  `lastTwoBandsExcluded_of_published` prove `BoundedResidualLargeCrossRest 3, 4`, `BandRest 3, 4`,
  and `LastTwoBandsExcluded` from `FranklTwelve` and `VaughanThree` alone.
- **Full headline from `FranklTwelve` and `VaughanThree` alone (`HeightFive` no longer needed).**
  `FranklHeightSix.headline_of_thirteen` proves `|F| ≥ 4n + 10` for every minimum height-six
  counterexample on `n ≥ 13` points from `VaughanThree` alone (strengthening `headline_of_large` for
  `n ≥ 1024`). Adding `FranklTwelve` (which supplies `n ≥ 13 ≥ 8`, making `HeightFive` unnecessary)
  proves the full `FranklHeightSix.Headline` (`headline_of_franklTwelve_vaughanThree`;
  `headline_of_published` retains `HeightFive` as an unused argument matching the PR's three cited
  inputs).

**Exact remaining gap (strictly smaller than §25):**

1. **External published theorems only:** `FranklTwelve` (Vučković–Živković, `n ≤ 12`, used only for
   `n ≥ 13`) and `VaughanThree` (Vaughan 2004 / Pulaj 2019, three 3-sets with a common element, used
   only for `card_triples_le_two`). Neither is proved or imported in this repository, so `Headline` is
   not proved unconditionally. `HeightFive` is no longer needed for `Headline` (it remains a hypothesis
   only of the earlier band-by-band theorems preserved verbatim). All PR-specific case hypotheses and all
   six C++ censuses are completely discharged.
2. **Preprint PDF rebuild pending:** `paper.tex`, `README.md`, and root `CONTENTS.md` are updated to
   match verified Lean head `193b392d0`, verified 100% ASCII with all 390 Lean declaration names matched
   against the fresh constant dump; `paper.pdf` remains the historical 36-page §25 PDF because `dominic`
   has no LaTeX or Tectonic installation (only plain `texlive-base`/`texlive-binaries` without
   `pdflatex`/`article.cls`/`amsmath` or `tectonic`) and standing rules forbid fresh software installs
   without explicit permission.

The verified Lean head is **`193b392d0`** (`193b392d0608bbc6400a9f3add9fe06d6e77aa32`), built on top of
the synced tranche-8 WIP preservation commit `ac56c7a85`. The paper/docs commit **`10c6bf1f9`**
(`10c6bf1f96b95cff7477b8a1d795ee75037ff8ae`) has a byte-identical `lean/` tree
(`git diff --quiet 193b392d0 10c6bf1f9 -- lean` exits 0). Both are on the WIP branch
`lane/math-verify-138-wip-20261210` and on the PR head branch `brian/frankl-height-six-near-floor`.

### 26.1 Route, and what changed since section 25

Between §25 (`ba36279f5`) and this tranche, commit `ac56c7a85` (synced to both branches at the start of
this resume) extracted `TwoZero.sides_disjoint_incomparable` in `Band/Incomparable/BothAtomic.lean` and
adjusted `Band/Incomparable.lean`. Starting from `ac56c7a85`, this tranche discharges the sole remaining
census family — incomparable `TwoZero` pairs with both complements atomic (`AtomicBlock F E` and
`AtomicBlock F E'`), WLOG `b ≤ c`, `h = |B ∩ C| ≤ 1`, and X-sides disjoint `u_B + u_C ≤ R` (via
`TwoZero.sides_disjoint_incomparable` and `TwoZero.swap_xy`) — by combining four purely analytic scalar
exclusions with a compact pure kernel-`rfl` certificate on the remaining bounded cells:

1. **Single-sided `c ≥ 5`, `b - h ≤ 4` (`Band/Incomparable/BothAtomicSmallBScalar.lean`):**
   Using `P_B + R u_C ≤ R²` inside `TwoZero.wout_incomparable_tight` eliminates `P_B` to give
   `R W_out(C) + 2 u_C v_C + (b - h - 2) R u_C ≤ (b - h)(R² + R)`. Together with
   `TwoZero.wout_ge_max_sq_three`, the five-level projection quota `projQ`, atomic two-/three-cell
   incidence on `C`, and `sq_pred_tangent`, this refutes `b - h ≤ 3, c ≥ 5` for every `n ≥ 13`
   (`both_atomic_b3_c5_arith`) and `b - h = 4, c ≥ 5` for every `n ≥ 18` (`both_atomic_b4_c5_arith`).
2. **Small pairs `(b, c) ∈ {(3, 4), (4, 4)}` (`Band/Incomparable/BothAtomicPairFourScalar.lean`):**
   Combining Vaughan's total-mass bound `3W ≥ 12n + 5` (`cell00_triple_weight` + `five_le_card_ground`)
   with `TwoZero.incomparable_weight_le`, both tight ceilings, atomic incidence, and `projQ` refutes
   `(3, 4)` (`both_atomic_b3_c4_arith`) and `(4, 4)` (`both_atomic_b4_c4_arith`) for every `n ≥ 13`.
3. **Analytic tail `b, c ≥ 5`, `n ≥ 66` (`Band/Incomparable/BothAtomicLargeBScalar.lean`):**
   Assuming WLOG `d_C ≤ d_B`, `u_B + u_C ≤ R` and `atomic_two_mono` at `m = 4` give
   `2n + 18 ≤ 4(d_B + d_C) + 6k` (`both_atomic_ge5_dsum_arith`), forcing `⋃ D00(E) ⊄ E'`
   (`both_atomic_ge5_top_meets_arith`). Then `TwoZero.joint_top_bound` forces `I ≤ 4`, `d_C ≤ 7`,
   `TwoZero.direct_join_lower` forces `O ≤ 5`, `(d_B - 1)² ≤ c(R + 1)` forces `c ≥ 9`, and
   `atomic_two_mono` at `m = 8` contradicts `d_B ≤ r - u_C + 2 + O` (`both_atomic_ge5_large_arith`).
4. **Pure kernel-`rfl` bounded certificate (`Band/Incomparable/BothAtomicCert.lean`):**
   Weighting the two tight ceilings by `b' = b - h - 2` and `c' = c - h - 2` (`2 ≤ b' ≤ c'`) eliminates
   `P_B` (`both_atomic_comb_ceiling`):
   `R(b' W_out(B) + c' W_out(C)) + 2(c' - b') P_C ≤ (b' c' + 2 c') R² + (2 b' c' + 2 b' + 2 c') R`.
   A pure Boolean checker (`allRange`, `isqrt7`, `suffixDead`, `checkPairCases`, `checkPair`,
   `checkCell`, `checkC`, `checkB`, `checkN`, `checkB4`) is proved sound against `BothAtomicCert.Witness`
   (`checkCell_sound`, `checkB_sound`) and evaluated by twelve pure kernel-`rfl` theorems
   (`cert_b4_13_17` and `cert_ge5_13_16` through `cert_ge5_58_65`, each depending only on `propext`)
   under default heartbeats, discharging `b = 4, h = 0, c ≥ 5` on `13 ≤ n ≤ 17` (`absurd_b4_13_17`) and
   `b, c ≥ 5, b - h ≥ 4` on `13 ≤ n ≤ 65` (`absurd_ge5_13_65`).
5. **Assembly (`Band/Incomparable/BothAtomicComplete.lean`, `Band/BoundedResidual.lean`, `Main.lean`):**
   `TwoZero.incomparable_both_atomic_absurd` combines all four regimes (plus `incomparable_three_absurd`
   for `(3, 3)`), giving `TwoZero.absurd`, `CriticalPair.absurd`,
   `boundedResidualLargeCrossRest_of_published`, `bandRest_of_published`,
   `lastTwoBandsExcluded_of_published`, `headline_of_thirteen`, `headline_of_franklTwelve_vaughanThree`,
   and `headline_of_published`. Every earlier definition and theorem (including `BoundedCrossFree`,
   `card_lt_1024`, `incomparable_both_atomic_large_absurd`, and `headline_of_large`) is preserved
   byte-for-byte unchanged.

### 26.2 Statement identity and dossier invariance

The dossier is unchanged from the audited PR source:
`git diff --quiet 3b516ac15 HEAD -- research/dossiers/frankl-height-six-near-floor` exits 0.
No prior theorem, definition, or hypothesis was weakened or modified:

- **Against parent commit `ac56c7a85`:** the elaborated constant dump comparison found **2,210 of 2,210
  old constants 100% byte-for-byte identical** in kind, module, elaborated type, and definition body
  (`changed: []`, `removed: []`), plus **1,143 new constants** (total 3,353).
- **Against §25 verified Lean head `ba36279f5`:** **2,207 of 2,209 old constants are byte-for-byte
  identical** (`removed: []`, 1,144 added); the only 2 differences are compiler-generated proof
  auxiliaries `sum_packing_incomparable._proof_1_1` and `sum_packing_incomparable._proof_1_2` from
  `ac56c7a85`'s extraction of `sides_disjoint_incomparable` (`sum_packing_incomparable` itself is
  byte-identical).

### 26.3 Commands and exit codes

Here `$CERT` is `/root/projects/math/scratch/verify-138-cache/cert-t8` (on `/dev/sdb`, ≥549 GiB free;
`/` maintained 120 GiB free throughout, above the 100 GiB floor), `$TC` is the pinned Lean 4.35.0
toolchain (`eb6cafb7290e`), and `$OUT` is `$CERT/build`, created empty before the fresh build.

| Check | Command | Exit |
|---|---|---|
| Export (`193b392d0`) | `git archive 193b392d0 lean/MathProofs/FranklHeightSix lean/MathProofs/FranklHeightSix.lean \| tar -x -C $CERT/tree` | 0 |
| Export (`ac56c7a85`) | `git archive ac56c7a85 lean/MathProofs/FranklHeightSix lean/MathProofs/FranklHeightSix.lean \| tar -x -C $CERT/base_tree` | 0 |
| Export (`ba36279f5`) | `git archive ba36279f5 lean/MathProofs/FranklHeightSix lean/MathProofs/FranklHeightSix.lean \| tar -x -C $CERT/t7_tree` | 0 |
| Fresh build (`193b392d0`) | `lean -DwarningAsError=true -R $CERT/tree/lean -o ...` per file in import order (`run_cert.py`) | 0 for all 51 files; `FRESH_BUILD_STATUS=0` |
| Axioms | `LEAN_PATH="$OUT:..." $TC/bin/lean $CERT/Axioms.lean` | 0 (3,159 theorems, 194 other constants; 0 non-standard) |
| Type dump (`193b392d0`) | `DUMP_OUT=$CERT/dump_193b392d0.tsv $TC/bin/lean $CERT/Dump.lean` | 0 (3,353 constants) |
| `leanchecker` replay (×2) | `$TC/bin/leanchecker MathProofs.FranklHeightSix.<M>` on all 50 modules, twice | 0 for all 50 modules, both runs (`LEANCHECKER_STATUS=0`) |
| Dump comparison vs `ac56c7a85` | Fresh build + dump of `ac56c7a85` (2,210 constants) vs `193b392d0` | 0 changed, 0 removed, 2,210 identical, 1,143 added |
| Dump comparison vs `ba36279f5` | Fresh build + dump of `ba36279f5` (2,209 constants) vs `193b392d0` | 2,207 identical, 0 removed, 2 `_proof_1_*` auxes from `ac56c7a85` |
| Forbidden tokens | §18.4 `grep -rnE` on exported `193b392d0` tree | 1 (no match) |
| Layout | Python scan of line lengths (≤100), tabs, and trailing whitespace | 0 (51 files, 15,997 lines, 0 violations) |
| Dossier invariance | `git diff --quiet 3b516ac15 HEAD -- research/dossiers/frankl-height-six-near-floor` | 0 |
| Lean tree invariance | `git diff --quiet 193b392d0 10c6bf1f9 -- lean` | 0 |
| Paper checks | ASCII check, brace balance, label/ref check, `\lean{...}` name check vs `dump_193b392d0.tsv` | 0 (0 non-ASCII, 0 missing refs, 390/390 declarations matched) |
| CI | `gh run watch <run> --exit-status` on all runs in §26.8 | 0 |

The build used the pinned Lean 4.35.0 (`lean --version`: `4.35.0`, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`)
and the read-only Mathlib `56a00585` oleans. No software was installed, removed, or reconfigured.

### 26.4 Fresh build

Every module of the `193b392d0` archive export was compiled into empty `$OUT`, one module at a time in
import order, with `lean -DwarningAsError=true`. No module printed any output or warning. The run ended
with `FRESH_BUILD_STATUS(193b392d0)=0`.

| Module (`lean/MathProofs/FranklHeightSix/…`) | Lines | Exit | Wall time (s) | Max RSS (MiB) |
|---|---:|---:|---:|---:|
| `Band/Incomparable/Scalar.lean` | 245 | 0 | 9.7 | 1941 |
| `Band/Incomparable/OneAttachedScalar.lean` | 333 | 0 | 13.5 | 2490 |
| `Band/Incomparable/BothAtomicLargeBScalar.lean` | 122 | 0 | 2.4 | 1793 |
| `Band/TwoZero/Scalar.lean` | 203 | 0 | 7.1 | 1822 |
| `Band/NestedGap/Scalar.lean` | 39 | 0 | 2.2 | 1732 |
| `Basic.lean` | 160 | 0 | 1.3 | 1700 |
| `Height.lean` | 231 | 0 | 1.3 | 1732 |
| `Deletion.lean` | 100 | 0 | 1.3 | 1696 |
| `Small.lean` | 158 | 0 | 1.4 | 1708 |
| `Minimality.lean` | 234 | 0 | 1.4 | 1724 |
| `LargeClosure.lean` | 171 | 0 | 1.5 | 1712 |
| `Staircase.lean` | 231 | 0 | 1.6 | 1750 |
| `CrossBound.lean` | 232 | 0 | 1.4 | 1736 |
| `LowWeight.lean` | 141 | 0 | 1.5 | 1739 |
| `Floor.lean` | 167 | 0 | 1.7 | 1846 |
| `Trim.lean` | 167 | 0 | 1.6 | 1838 |
| `Vaughan.lean` | 63 | 0 | 1.4 | 1820 |
| `Band/Basic.lean` | 300 | 0 | 1.8 | 1843 |
| `Band/ExceptionalPair.lean` | 810 | 0 | 2.6 | 1904 |
| `Band/TwoZero.lean` | 413 | 0 | 2.4 | 1892 |
| `Band/NestedGap.lean` | 379 | 0 | 1.8 | 1873 |
| `Band/OneOne/Scalar.lean` | 275 | 0 | 3.6 | 1858 |
| `Band/OneOne.lean` | 418 | 0 | 3.0 | 1929 |
| `Band/Incomparable.lean` | 300 | 0 | 2.7 | 1882 |
| `Band/TwoZero/Geometry.lean` | 443 | 0 | 4.0 | 1907 |
| `Band/Incomparable/Attached.lean` | 450 | 0 | 10.1 | 1975 |
| `Band/Incomparable/BothAtomic.lean` | 579 | 0 | 3.8 | 1985 |
| `Band/TwoZero/Symmetry.lean` | 419 | 0 | 2.4 | 1961 |
| `Band/Incomparable/BothAtomicCert.lean` | 1106 | 0 | 82.5 | 5116 |
| `Band/Incomparable/BothAtomicSmallBScalar.lean` | 663 | 0 | 22.0 | 2739 |
| `Band/Incomparable/BothAtomicPairFourScalar.lean` | 812 | 0 | 13.4 | 2669 |
| `Band/Incomparable/BothAtomicComplete.lean` | 958 | 0 | 8.5 | 2378 |
| `Band/Incomparable/OneAttached.lean` | 142 | 0 | 3.9 | 1938 |
| `Band/NestedSmall/Scalar.lean` | 144 | 0 | 10.3 | 1876 |
| `Band/NestedSmall.lean` | 786 | 0 | 7.9 | 2099 |
| `Band/NestedSmall/CompleteScalar.lean` | 827 | 0 | 24.2 | 3429 |
| `Band/NestedSmall/Complete.lean` | 405 | 0 | 4.4 | 1976 |
| `Band/Regular.lean` | 255 | 0 | 2.2 | 1924 |
| `Band/Exceptional.lean` | 299 | 0 | 2.1 | 1883 |
| `ThirdBand/Scalar.lean` | 100 | 0 | 2.2 | 1769 |
| `ThirdBand.lean` | 62 | 0 | 1.6 | 1844 |
| `FourthBand/Scalar.lean` | 182 | 0 | 4.2 | 1815 |
| `FourthBand.lean` | 61 | 0 | 1.7 | 1850 |
| `FifthBand/Scalar.lean` | 128 | 0 | 3.9 | 1785 |
| `FifthBand.lean` | 98 | 0 | 1.7 | 1868 |
| `SixthBand/Scalar.lean` | 119 | 0 | 7.7 | 1787 |
| `SixthBand.lean` | 121 | 0 | 1.9 | 1889 |
| `LastBands.lean` | 133 | 0 | 1.9 | 1914 |
| `Band/BoundedResidual.lean` | 111 | 0 | 1.4 | 1896 |
| `Main.lean` | 585 | 0 | 1.6 | 1947 |
| `FranklHeightSix.lean (umbrella)` | 117 | 0 | 1.1 | 1871 |
| **Total** | **15,997** | | | |

The slowest and largest module is `Band/Incomparable/BothAtomicCert.lean` (82.5 s, 5,116 MiB), which
evaluates the twelve kernel-`rfl` certificates; every other module compiled in at most 24.2 s and
3,429 MiB.

### 26.5 Forbidden tokens and layout

The §18.4 scan on the exported `193b392d0` tree finds no `sorry`, `admit`, `native_decide`, `axiom`,
`implemented_by`, `@[extern`, `unsafe`, `maxHeartbeats`, `skipKernelTC`, or `decide +kernel`; `grep`
exits 1 (no match). The term-level `decide (...)` occurrences are the existing plain finite one at
`LowWeight.lean:69`, the existing Boolean tag `decide (E \ E' ⊆ X)` at `NestedSmall.lean:397`, and
standard term-level `Bool` coercions `decide (a ≤ b)` inside soundness proofs in
`Band/Incomparable/BothAtomicCert.lean` (none is tactic `decide` or `decide +kernel`; all 12
certificate theorems are proved by pure `rfl` and depend only on `propext`). The only `set_option`
lines in the entire tree remain the nine local `set_option hygiene false in` declarations in
`Band/ExceptionalPair.lean`. Across all 51 files (15,997 lines), 0 lines exceed 100 characters, 0 lines
have trailing whitespace, and 0 files contain tabs.

### 26.6 Axioms (verbatim, from the fresh build)

`Axioms.lean` imported `MathProofs.FranklHeightSix` against the fresh `$OUT`, enumerated every constant
across all 50 modules, and ran `#print axioms` and type checks on all main and new theorems. Output
(verbatim):

```text
modules: 50; theorems: 3159; other constants: 194
axioms used (union, sorted): [Classical.choice, Quot.sound, propext]
constants with a non-standard axiom: 0 []
'FranklHeightSix.tian_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.floor_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.third_band_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.fourth_band_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.fifth_band_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_bandRests' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_bandRest' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_atMostOneExtra' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_twoLargeCrossRest' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_residualLargeCrossRest' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_smallResidualLargeCrossRest' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_boundedResidualLargeCrossRest' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_large' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.both_atomic_b3_c5_arith' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.both_atomic_b4_c5_arith' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.both_atomic_b3_c4_arith' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.both_atomic_b4_c4_arith' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.both_atomic_comb_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.both_atomic_ge5_dsum_arith' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.both_atomic_ge5_top_meets_arith' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.both_atomic_ge5_large_arith' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.BothAtomicCert.cert_b4_13_17' depends on axioms: [propext]
'FranklHeightSix.BothAtomicCert.cert_ge5_13_16' depends on axioms: [propext]
'FranklHeightSix.BothAtomicCert.cert_ge5_17_20' depends on axioms: [propext]
'FranklHeightSix.BothAtomicCert.cert_ge5_21_24' depends on axioms: [propext]
'FranklHeightSix.BothAtomicCert.cert_ge5_25_28' depends on axioms: [propext]
'FranklHeightSix.BothAtomicCert.cert_ge5_29_32' depends on axioms: [propext]
'FranklHeightSix.BothAtomicCert.cert_ge5_33_36' depends on axioms: [propext]
'FranklHeightSix.BothAtomicCert.cert_ge5_37_40' depends on axioms: [propext]
'FranklHeightSix.BothAtomicCert.cert_ge5_41_44' depends on axioms: [propext]
'FranklHeightSix.BothAtomicCert.cert_ge5_45_50' depends on axioms: [propext]
'FranklHeightSix.BothAtomicCert.cert_ge5_51_57' depends on axioms: [propext]
'FranklHeightSix.BothAtomicCert.cert_ge5_58_65' depends on axioms: [propext]
'FranklHeightSix.BothAtomicCert.Witness.absurd_b4_13_17' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.BothAtomicCert.Witness.absurd_ge5_13_65' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.incomparable_both_atomic_absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwoZero.absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.CriticalPair.absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.boundedResidualLargeCrossRest_of_published' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.bandRest_of_published' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.lastTwoBandsExcluded_of_published' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_thirteen' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_franklTwelve_vaughanThree' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_published' depends on axioms: [propext, Classical.choice, Quot.sound]
@FranklHeightSix.TwoZero.incomparable_both_atomic_absurd : ∀ {α : Type u_1} [inst : DecidableEq α]
  {F : Finset (Finset α)} {x y : α} {E E' : Finset α} {k : ℕ},
  FranklHeightSix.TwoZero F x y E E' k →
    FranklHeightSix.IsMinimum 6 F →
      3 ≤ k →
        k ≤ 4 →
          13 ≤ (FranklHeightSix.ground F).card →
            (∀ (a : α), {A ∈ F | A.card = 3 ∧ a ∈ A}.card ≤ 2) →
              ¬E' ⊆ E ∧ ¬E ⊆ E' → FranklHeightSix.AtomicBlock F E → FranklHeightSix.AtomicBlock F E' → False
@FranklHeightSix.TwoZero.absurd : ∀ {α : Type u_1} [inst : DecidableEq α] {F : Finset (Finset α)} {x y : α}
  {E E' : Finset α} {k : ℕ},
  FranklHeightSix.TwoZero F x y E E' k →
    FranklHeightSix.IsMinimum 6 F →
      3 ≤ k → k ≤ 4 → 13 ≤ (FranklHeightSix.ground F).card → (∀ (a : α), {A ∈ F | A.card = 3 ∧ a ∈ A}.card ≤ 2) → False
@FranklHeightSix.CriticalPair.absurd : ∀ {α : Type u_1} [inst : DecidableEq α] {F : Finset (Finset α)} {x y : α}
  {k : ℕ},
  FranklHeightSix.CriticalPair F x y k →
    FranklHeightSix.IsMinimum 6 F →
      3 ≤ k → k ≤ 4 → (∀ (a : α), {A ∈ F | A.card = 3 ∧ a ∈ A}.card ≤ 2) → 13 ≤ (FranklHeightSix.ground F).card → False
FranklHeightSix.boundedResidualLargeCrossRest_of_published (VZ : FranklHeightSix.FranklTwelve)
  (VT : FranklHeightSix.VaughanThree) {k : ℕ} (hk3 : 3 ≤ k) (hk4 : k ≤ 4) :
  FranklHeightSix.BoundedResidualLargeCrossRest k
FranklHeightSix.bandRest_of_published (VZ : FranklHeightSix.FranklTwelve) (VT : FranklHeightSix.VaughanThree) {k : ℕ}
  (hk3 : 3 ≤ k) (hk4 : k ≤ 4) : FranklHeightSix.BandRest k
FranklHeightSix.lastTwoBandsExcluded_of_published (VZ : FranklHeightSix.FranklTwelve)
  (VT : FranklHeightSix.VaughanThree) : FranklHeightSix.LastTwoBandsExcluded
FranklHeightSix.headline_of_thirteen (VT : FranklHeightSix.VaughanThree) {F : Finset (Finset ℕ)}
  (hF : FranklHeightSix.IsMinimum 6 F) (h13 : 13 ≤ (FranklHeightSix.ground F).card) :
  4 * (FranklHeightSix.ground F).card + 10 ≤ F.card
FranklHeightSix.headline_of_franklTwelve_vaughanThree (VZ : FranklHeightSix.FranklTwelve)
  (VT : FranklHeightSix.VaughanThree) : FranklHeightSix.Headline
FranklHeightSix.headline_of_published (_H5 : FranklHeightSix.HeightFive) (VZ : FranklHeightSix.FranklTwelve)
  (VT : FranklHeightSix.VaughanThree) : FranklHeightSix.Headline
def FranklHeightSix.Headline : Prop :=
∀ (F : Finset (Finset ℕ)), FranklHeightSix.IsMinimum 6 F → 4 * (FranklHeightSix.ground F).card + 10 ≤ F.card
def FranklHeightSix.FranklTwelve : Prop :=
∀ (G : Finset (Finset ℕ)),
  FranklHeightSix.UnionClosed G →
    (∃ A ∈ G, A.Nonempty) → (FranklHeightSix.ground G).card ≤ 12 → ∃ x, G.card ≤ 2 * FranklHeightSix.freq G x
def FranklHeightSix.VaughanThree : Prop :=
∀ (G : Finset (Finset ℕ)),
  FranklHeightSix.UnionClosed G →
    ∀ (a : ℕ),
      ∀ A ∈ G,
        ∀ B ∈ G,
          ∀ C ∈ G,
            A ≠ B →
              A ≠ C →
                B ≠ C →
                  A.card = 3 →
                    B.card = 3 → C.card = 3 → a ∈ A → a ∈ B → a ∈ C → ∃ x, G.card ≤ 2 * FranklHeightSix.freq G x
def FranklHeightSix.HeightFive : Prop :=
∀ (G : Finset (Finset ℕ)), ¬FranklHeightSix.Counterexample 5 G
def FranklHeightSix.BoundedCrossFree.{u_1} : {α : Type u_1} →
  [DecidableEq α] → Finset (Finset α) → Finset α → Finset α → Prop :=
fun {α} [DecidableEq α] F E E' =>
  FranklHeightSix.SmallCrossFree F E E' ∧
    ¬E' ⊆ E ∧
      ¬E ⊆ E' ∧
        FranklHeightSix.AtomicBlock F E ∧ FranklHeightSix.AtomicBlock F E' ∧ (FranklHeightSix.ground F).card < 1024
```

In total, 3,159 theorems and 194 other constants (compiler-generated auxiliaries included) across all 50
modules use exclusively `propext`, `Classical.choice`, and `Quot.sound`; zero constants use any
non-standard axiom. Every one of the twelve pure-`rfl` certificate theorems in `BothAtomicCert` depends
solely on `propext`.

### 26.7 `leanchecker` replay

`leanchecker` from the pinned 4.35.0 toolchain replayed every one of the 50 non-umbrella modules of the
fresh `$OUT` build in the kernel, twice. All 50 modules exited 0 with empty output in both runs
(`LEANCHECKER_STATUS(run1)=0`, `LEANCHECKER_STATUS(run2)=0`).

| Module (`MathProofs.FranklHeightSix.…`) | Exit | Wall time (s), run 1 / run 2 | Max RSS (MiB), run 1 | Max RSS (MiB), run 2 |
|---|---:|---:|---:|---:|
| `Band.Incomparable.Scalar` | 0 | 10.4 / 19.5 | 1456 | 1445 |
| `Band.Incomparable.OneAttachedScalar` | 0 | 13.5 / 22.8 | 1489 | 1482 |
| `Band.Incomparable.BothAtomicLargeBScalar` | 0 | 9.8 / 16.8 | 1453 | 1450 |
| `Band.TwoZero.Scalar` | 0 | 9.6 / 13.6 | 1459 | 1448 |
| `Band.NestedGap.Scalar` | 0 | 9.1 / 12.7 | 1444 | 1438 |
| `Basic` | 0 | 9.1 / 11.1 | 1426 | 1421 |
| `Height` | 0 | 9.0 / 10.1 | 1436 | 1435 |
| `Deletion` | 0 | 9.1 / 9.8 | 1430 | 1428 |
| `Small` | 0 | 9.1 / 10.0 | 1428 | 1428 |
| `Minimality` | 0 | 9.2 / 10.9 | 1431 | 1428 |
| `LargeClosure` | 0 | 9.1 / 9.9 | 1431 | 1427 |
| `Staircase` | 0 | 9.4 / 10.1 | 1436 | 1439 |
| `CrossBound` | 0 | 9.4 / 10.0 | 1445 | 1443 |
| `LowWeight` | 0 | 9.4 / 9.9 | 1454 | 1457 |
| `Floor` | 0 | 9.4 / 9.9 | 1541 | 1545 |
| `Trim` | 0 | 9.3 / 9.4 | 1533 | 1537 |
| `Vaughan` | 0 | 9.3 / 9.3 | 1533 | 1532 |
| `Band.Basic` | 0 | 9.3 / 10.2 | 1534 | 1530 |
| `Band.ExceptionalPair` | 0 | 9.3 / 9.9 | 1535 | 1532 |
| `Band.TwoZero` | 0 | 14.6 / 17.9 | 3902 | 3954 |
| `Band.NestedGap` | 0 | 10.7 / 11.0 | 2410 | 2436 |
| `Band.OneOne.Scalar` | 0 | 10.4 / 10.8 | 1467 | 1460 |
| `Band.OneOne` | 0 | 11.7 / 12.3 | 2935 | 2345 |
| `Band.Incomparable` | 0 | 95.7 / 80.7 | 17387 | 18704 |
| `Band.TwoZero.Geometry` | 0 | 12.6 / 11.8 | 1536 | 1565 |
| `Band.Incomparable.Attached` | 0 | 11.2 / 10.9 | 1536 | 1572 |
| `Band.Incomparable.BothAtomic` | 0 | 10.9 / 10.7 | 1543 | 1576 |
| `Band.TwoZero.Symmetry` | 0 | 10.9 / 10.4 | 1541 | 1579 |
| `Band.Incomparable.BothAtomicCert` | 0 | 69.7 / 72.1 | 3289 | 3325 |
| `Band.Incomparable.BothAtomicSmallBScalar` | 0 | 18.8 / 22.2 | 1463 | 1497 |
| `Band.Incomparable.BothAtomicPairFourScalar` | 0 | 18.0 / 18.3 | 1474 | 1507 |
| `Band.Incomparable.BothAtomicComplete` | 0 | 12.9 / 13.9 | 1589 | 1619 |
| `Band.Incomparable.OneAttached` | 0 | 9.7 / 11.0 | 1553 | 1575 |
| `Band.NestedSmall.Scalar` | 0 | 10.2 / 10.9 | 1442 | 1472 |
| `Band.NestedSmall` | 0 | 25.8 / 27.4 | 4088 | 5068 |
| `Band.NestedSmall.CompleteScalar` | 0 | 20.3 / 22.1 | 1513 | 1511 |
| `Band.NestedSmall.Complete` | 0 | 10.2 / 10.8 | 1604 | 1590 |
| `Band.Regular` | 0 | 10.3 / 10.7 | 1562 | 1553 |
| `Band.Exceptional` | 0 | 10.1 / 10.1 | 1559 | 1556 |
| `ThirdBand.Scalar` | 0 | 9.8 / 9.7 | 1466 | 1465 |
| `ThirdBand` | 0 | 10.6 / 12.0 | 1977 | 2135 |
| `FourthBand.Scalar` | 0 | 9.6 / 10.4 | 1466 | 1453 |
| `FourthBand` | 0 | 10.9 / 11.7 | 2181 | 2069 |
| `FifthBand.Scalar` | 0 | 10.1 / 10.4 | 1461 | 1461 |
| `FifthBand` | 0 | 10.6 / 12.6 | 2013 | 2399 |
| `SixthBand.Scalar` | 0 | 9.9 / 10.7 | 1464 | 1458 |
| `SixthBand` | 0 | 14.1 / 11.7 | 2312 | 2453 |
| `LastBands` | 0 | 13.2 / 10.6 | 1569 | 1564 |
| `Band.BoundedResidual` | 0 | 12.5 / 9.9 | 1612 | 1609 |
| `Main` | 0 | 13.5 / 9.7 | 1616 | 1621 |

**Meter note (reconciling §24.7 and §25.7).** `leanchecker <mod>` checks every constant whose module
name carries `<mod>` as a prefix (as noted in §18.6 for `ThirdBand`, `FourthBand`, and `FifthBand`).
Accordingly, `leanchecker MathProofs.FranklHeightSix.Band.Incomparable` replays all nine modules under
`Band.Incomparable.*` (including `Attached`, `BothAtomic`, `OneAttachedScalar`, `OneAttached`,
`BothAtomicSmallBScalar`, `BothAtomicPairFourScalar`, `BothAtomicLargeBScalar`, `BothAtomicCert`, and
`BothAtomicComplete`) in a single process, accounting for its peak residence (17,387 / 18,704 MiB,
95.7 / 80.7 s), while every individual submodule under `Band.Incomparable.*` stays at 1,450–3,325 MiB
(3,289 / 3,325 MiB for `BothAtomicCert`). Wall times also reflect concurrent CPU load from sibling
verification lanes on `dominic`. Both full 50-module replays exited 0 with empty output.

### 26.8 CI

All runs are the workflow `Lean Action CI` (`.github/workflows/lean_action_ci.yml`, unchanged); each
was watched with `gh run watch <run> --exit-status`, exit 0. Times are UTC.

| Run | Branch | Event | Head | Result | Created–completed |
|---|---|---|---|---|---|
| 49054968977 | `lane/math-verify-138-wip-20261210` | push | `193b392d0` | success | 2026-12-13 02:10:45–02:32:22 |
| 49059756342 | `lane/math-verify-138-wip-20261210` | push | `10c6bf1f9` | success | 2026-12-13 03:05:54–03:36:50 |
| 49059754668 | `brian/frankl-height-six-near-floor` (PR head) | push | `10c6bf1f9` | success | 2026-12-13 03:05:53–03:37:15 |
| 49059759199 | `brian/frankl-height-six-near-floor` (PR head) | pull_request | `10c6bf1f9` | success | 2026-12-13 03:05:56–03:26:36 |

The verified Lean head `193b392d0` and the paper/docs commit `10c6bf1f9` have byte-identical `lean/`
trees (`git diff --quiet 193b392d0 10c6bf1f9 -- lean` exits 0). The runs triggered by this receipt
commit itself are reported in the lane's completion summary.

After the pushes, PR #138 remains open, draft, `MERGEABLE`, unmerged, and uncommented. `origin/master`
(`07cd3e281`) is unchanged and an ancestor of the branch head.

### 26.9 Paper and PDF status

**Title.** *Minimum height-six Frankl counterexamples: four size bands and a reduction of the last two*
(draft, 10 December 2026), unchanged. Its source (`paper.tex`), `README.md`, and root `CONTENTS.md`
entry all match verified Lean head `193b392d0`.

**What changed.**
- Abstract, Table 1 (`tab:status`), and Section 1 updated to state that all six size bands and all six
  C++ censuses of PR #138 are now discharged in Lean, proving `|F| ≥ 4n + 10` for all `n ≥ 13` from
  `VaughanThree` alone (`Theorem 13.14`, `headline_of_thirteen`) and the full `Headline` from
  `FranklTwelve` and `VaughanThree` alone (`Theorem 13.15`, `headline_of_franklTwelve_vaughanThree`;
  `HeightFive` no longer needed), with `193b392d0` as the verified Lean commit.
- Section 12: Theorem 12.20 (`TwoZero.incomparable_both_atomic_absurd`) now proves the complete
  both-atomic exclusion for every `n ≥ 13` across all four regimes (analytic `b - h ≤ 4, c ≥ 5`;
  analytic `(3, 4)` and `(4, 4)`; analytic `b, c ≥ 5, n ≥ 66`; and the twelve pure kernel-`rfl`
  certificates in `BothAtomicCert.lean` via `both_atomic_comb_ceiling`); the earlier `n < 1024` tail
  argument (`TwoZero.incomparable_both_atomic_large_absurd`) moves to Remark 12.21; Corollary 12.22
  adds `TwoZero.absurd` and `CriticalPair.absurd` while retaining `BoundedCrossFree` and
  `card_lt_1024`; the former Remark 12.22 is now Remark 12.23.
- Section 13 adds Proposition 13.13 (`boundedResidualLargeCrossRest_of_published`,
  `bandRest_of_published`, `lastTwoBandsExcluded_of_published`), Theorem 13.14 (`headline_of_thirteen`),
  and Theorem 13.15 (`headline_of_franklTwelve_vaughanThree`, `headline_of_published`).
- Sections 14, 15, and 16 updated with exact tranche-8 counts (51 files, 15,997 lines, 3,159 theorems,
  194 other constants), confirming that only the external published theorems (`FranklTwelve`,
  `VaughanThree`, and optional `HeightFive`) remain unformalized and all six C++ censuses are replaced.

**Source checks.**
- ASCII only: `0` non-ASCII lines.
- Structural checks: 115 labels, 101 references, `0` missing references, balanced braces (`depth = 0`).
- Name check against `dump_193b392d0.tsv` (3,353 constants): 409 distinct `\lean{...}` tokens extracted;
  **390 match a constant of the development**, 15 are expected non-declarations (`193b392d0`, `56a00585`,
  `Classical.choice`, `Quot.sound`, `propext`, `#print axioms`, `admit`, `axiom`, `decide +kernel`,
  `lean -DwarningAsError=true`, `leanchecker`, `maxHeartbeats`, `native_decide`, `rfl`, `sorry`), and
  4 are the same expected non-matches as in §25.9 (`proper_fiber_cap`, `W`, `Wb`, `Wt`).

**PDF status (honest host limitation).** `dominic` has only `texlive-base` and `texlive-binaries`
(plain TeX binaries without `pdflatex`/`xelatex`/`lualatex`, without `latex.fmt`/`article.cls`/LaTeX
packages, and without `tectonic` or `qpdf`). Standing fleet rules prohibit fresh installs without
explicit permission. Therefore `paper.pdf` was **not** rebuilt on `dominic` and remains untouched as
the historical 36-page §25 PDF (`9ae125fd3dfa9b66bc88554cd3f052c27c2153c2e8026dc9d26ced13384bd442`).
Both `README.md` and root `CONTENTS.md` record that `paper.tex` governs the tranche-8 update and that
`paper.pdf` awaits regeneration on a TeX-equipped machine via the deterministic Tectonic command in
`README.md`.

**Digests (sha256).**

```text
9ae125fd3dfa9b66bc88554cd3f052c27c2153c2e8026dc9d26ced13384bd442  paper.pdf  (historical §25 PDF, 36 pages)
76c543ded50c09d897c80c0b48cb11b6f44ada762a53d4abb9ea1cc448c374df  paper.tex
3d9187c02db9b64b744a30d5761412819c56632ea983372fe6e80bc77b0f0e47  README.md
c608b18f1aae86f12296e467c3c9f3e90290700009d2ba4cc439a7412f108782  CONTENTS.md (root)
```

### 26.10 Files (sha256)

The Lean proof sources are byte-identical at `193b392d0` and `10c6bf1f9`. New or changed Lean and
scope files, against `ba36279f5` (§25; `Incomparable.lean` and `BothAtomic.lean` changed in `ac56c7a85`,
the remaining nine in `193b392d0`):

```text
949003f81236c6e8796fd2a89cec21df3faf24d2b9dd3e58b4470215cd10ac00  lean/MathProofs/FranklHeightSix.lean
edf6bd14d4fc6464b1fee4480039ae75d98fe7b41d7db03935ec9017bc0a77d9  lean/MathProofs/FranklHeightSix/Band/BoundedResidual.lean
6de36de62e701e2e3dd5d82c556e95de000c0183187d76ef9bebbe419c8906d0  lean/MathProofs/FranklHeightSix/Band/Incomparable.lean
8a5ffe19bc4f7dec40ca15abe038891ac363ffc0dc102d8dbb554ddd144e621e  lean/MathProofs/FranklHeightSix/Band/Incomparable/BothAtomic.lean
eff6e92d3da0798cea5f46a71825abcec21f5b3e4288c7e255155718cd2fe54b  lean/MathProofs/FranklHeightSix/Band/Incomparable/BothAtomicCert.lean
b664ce65e9e9afa02020e2f69ebdec96761fe4a39dbddc950040ca3267fd1d67  lean/MathProofs/FranklHeightSix/Band/Incomparable/BothAtomicComplete.lean
145d3b21ee6f04787b10cd209d08c8341acc6c8c7ec2a5fea9a7522773b2acc8  lean/MathProofs/FranklHeightSix/Band/Incomparable/BothAtomicLargeBScalar.lean
ce6a814bd83a3cd61f2fc2a09e940cd3ecb0d214f2ed1c2933dba96e611fa1cf  lean/MathProofs/FranklHeightSix/Band/Incomparable/BothAtomicPairFourScalar.lean
fc8717dac9b1189b03f5dd7699a244ba088a4470c87cf904ee2c6c89a8986203  lean/MathProofs/FranklHeightSix/Band/Incomparable/BothAtomicSmallBScalar.lean
beefeec81d6836d19c9eebe1d8c33b5b98f1158a3338209b5d6e1dc5f877de3b  lean/MathProofs/FranklHeightSix/Main.lean
f4f2fca0583f91d075fcbec19830a96363c50397063189ba858e3f99d360cf97  lean/docs/frankl-height-six-near-floor.md
```

The other 41 Lean files of the development are unchanged from §25.

### 26.11 Bar

| Bar item | Result |
|---|---|
| `Headline` proved unconditionally | **Not met (external published inputs only).** Proved in full from `FranklTwelve` and `VaughanThree` alone (`headline_of_franklTwelve_vaughanThree`; `HeightFive` no longer needed), and for every `n ≥ 13` from `VaughanThree` alone (`headline_of_thirteen`). Only `FranklTwelve` and `VaughanThree` remain external hypotheses. |
| `BoundedResidualLargeCrossRest 3` and `4` discharged | **Met.** Completely discharged from `FranklTwelve` and `VaughanThree` (`TwoZero.incomparable_both_atomic_absurd`, `TwoZero.absurd`, `CriticalPair.absurd`, `boundedResidualLargeCrossRest_of_published`, `bandRest_of_published`, `lastTwoBandsExcluded_of_published`). All 6 C++ censuses of PR #138 are replaced by kernel-checked Lean proofs. |
| Prior hypotheses and endpoints never weakened | **Met.** 2,210 of 2,210 constants at `ac56c7a85` are 100% byte-for-byte identical in type and body; 2,207 of 2,209 at `ba36279f5` are identical (2 compiler proof auxiliaries from `ac56c7a85`). |
| Fresh build (`-DwarningAsError=true`) | **Met.** 51 of 51 exported files exit 0 with empty output (15,997 lines; §26.4). |
| No `sorry`, `admit`, `native_decide`, `decide +kernel`, `maxHeartbeats` | **Met.** Forbidden-token scan exits 1 (0 matches; §26.5). |
| `#print axioms`: standard only | **Met.** All 3,159 theorems and 194 other constants across 50 modules use only `propext`, `Classical.choice`, `Quot.sound` (the 12 `rfl` certificates use `propext` only; §26.6). |
| `leanchecker` replay | **Met.** 50 of 50 modules exit 0 with empty output, twice (§26.7). |
| Paper updated and PDF rebuilt | **Partial.** `paper.tex`, `README.md`, and `CONTENTS.md` updated to match `193b392d0` (ASCII-only, 390/390 Lean names matched, 0 missing refs); `paper.pdf` not rebuilt on `dominic` due to absence of LaTeX/Tectonic and standing no-fresh-install rule (§26.9). |
| Disk floor (`/` ≥ 100 GiB free) | **Met.** `/` held 120 GiB free and `/dev/sdb` held ≥549 GiB free throughout; builds ran one at a time. |
| No merge, no un-draft, no PR comment | **Met.** PR #138 remains open, draft, unmerged, and uncommented. |
| CI | **Met.** All `Lean Action CI` runs in §26.8 exited 0 (`success`). |

| Progress across tranches | §24 | §25 | §26 |
|---|---|---|---|
| nested, attached `B` (audit gap G1) | impossible (`n ≥ 13`) | unchanged | unchanged |
| nested, atomic `B` | `n < 512` | impossible (`n ≥ 13`) | unchanged |
| incomparable, one attached and one atomic | `n < 64` | impossible (`n ≥ 13`) | unchanged |
| incomparable, both atomic | `n < 1024` | `n < 1024` | **impossible (`n ≥ 13`)** |
| PR C++ census families left unformalized | 3 (6 programs) | 1 (2 programs) | **0 (all 6 replaced)** |
| `Headline` (`|F| ≥ 4n + 10`) from `VaughanThree` alone | `n ≥ 1024` | `n ≥ 1024` | **`n ≥ 13`** |
| Full `Headline` hypotheses | `HeightFive` + `FranklTwelve` + `VaughanThree` + `BoundedResidualLargeCrossRest 3, 4` | same (strictly smaller `BoundedCrossFree`) | **`FranklTwelve` + `VaughanThree` alone** (`HeightFive` optional) |

## 27. Tranche 9: unconditional proof of `Headline` (`VaughanThree`, `FranklEleven`, and direct `n = 12` closure) (math-formalize9r-138)

**Verdict: PARTIAL (Lean `Headline` 100% UNCONDITIONAL; `paper.pdf` rebuild pending TeX host).**
`FranklHeightSix.headline : FranklHeightSix.Headline` (`∀ F : Finset (Finset ℕ), IsMinimum 6 F → 4 * (ground F).card + 10 ≤ F.card`) is now **completely proved in Lean 4 with ZERO external hypotheses** and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). Specifically, Lean now proves unconditionally:

- **Vaughan's three-sets theorem (`VaughanThree`).**
  `FranklHeightSix.vaughanThree` (`Published/Poonen.lean`, `Published/PairCollapse.lean`, `Published/VaughanCert.lean`, `Published/VaughanThree.lean`) discharges `VaughanThree` unconditionally from Poonen's weighting criterion (1992), pair-collapse reductions, and pure kernel-`rfl` weighting certificates covering all five configurations of three 3-sets with a common element (`K_3`, `K_{1,3}`, `P_4`, `P_3 + K_2`, `3K_2`). Immediately yields `headline_of_thirteen_uncond` (`|F| ≥ 4n + 10` for all `n ≥ 13`, with zero external hypotheses) and `headline_of_franklTwelve : FranklTwelve → Headline`.
- **Bošnjak–Marković eleven-element theorem (`FranklEleven`) and `n ≥ 12`.**
  `FranklHeightSix.franklEleven` and `FranklHeightSix.Counterexample.twelve_le_ground` (`Published/FCFive.lean`, `Published/FranklElevenCert.lean`, `Published/FranklElevenA.lean`, `Published/FranklElevenB.lean`) prove Frankl's conjecture for every union-closed family on `n ≤ 11` points unconditionally from Marković's five-element FC-family lemma (2007), pure kernel-`rfl` Poonen weighting certificates, and Lemmas 3.1–3.11 of Bošnjak–Marković (2008). Every counterexample of any height therefore satisfies `n ≥ 12`.
- **Direct exclusion of all six size bands at `n = 12`.**
  `Twelve/RegularAndBands.lean`, `Twelve/Cert.lean`, and `Twelve/TwoZeroTwelve.lean` close all six bands at `n = 12` given sparse triples (`headline_of_twelve_of_triples`), combining with `vaughanThree` to give `FranklHeightSix.headline_of_twelve` unconditionally.
- **Unconditional `Headline` (`FranklHeightSix.headline`).**
  Combining `Counterexample.twelve_le_ground` (`n ≥ 12`), `headline_of_twelve` (`n = 12`), and `headline_of_thirteen_uncond` (`n ≥ 13`) proves `FranklHeightSix.headline : Headline` with **zero external hypotheses**. Neither `FranklTwelve` nor `HeightFive` is needed for `Headline` (both definitions and all prior conditional endpoints remain byte-for-byte unchanged).

**Exact remaining gap (PDF artifact only — zero mathematical or Lean gap):**

1. **Mathematical / Lean gap: NONE.** `FranklHeightSix.headline : FranklHeightSix.Headline` is proved unconditionally with standard axioms only (`[propext, Classical.choice, Quot.sound]`), zero `sorry`, zero `admit`, zero `native_decide`, zero `decide +kernel`, zero `maxHeartbeats`, and zero external hypotheses.
2. **Preprint PDF rebuild pending TeX host:** `paper.tex`, `README.md`, `lean/docs/frankl-height-six-near-floor.md`, and root `CONTENTS.md` are updated to match verified Lean head `ef635da14`, verified 100% ASCII with 444/444 Lean declaration names matched against the fresh 5,633-constant dump; `paper.pdf` remains the untouched historical 36-page §25 PDF because `dominic` has no LaTeX or Tectonic installation and standing rules prohibit fresh software installs without explicit per-machine permission. Hence the tranche bar verdict is honestly **PARTIAL** solely pending `paper.pdf` regeneration on a TeX-equipped host.

The verified Lean head is **`ef635da14`** (`ef635da141374024bb7fff6252fa165a988061ed`), which merges `origin/master` (`d623013f4`, PRs #318 and #142) cleanly on top of the three Lean formalization commits `e332efbe7` (`VaughanThree`), `ae071b9e4` (`FranklEleven`), and `131cf13b9` (`Twelve/*` + unconditional `headline`), with a byte-identical `FranklHeightSix` tree (`git diff --quiet 131cf13b9 ef635da14 -- lean/MathProofs/FranklHeightSix lean/MathProofs/FranklHeightSix.lean` exits 0). The paper/docs commit **`09bfdd77f`** (`09bfdd77f53ab79f2083f78c9c69132c964c1228`) has a byte-identical `lean/MathProofs` tree (`git diff --quiet ef635da14 09bfdd77f -- lean/MathProofs` exits 0). Both are pushed to `lane/math-verify-138-wip-20261210` and `brian/frankl-height-six-near-floor`.

### 27.1 Route, and what changed since section 26

Starting from §26 (`81487c9a3`, whose `lean/` tree is byte-identical to `193b392d0`), this tranche adds 11 new modules under `Published/` and `Twelve/` and wires unconditional `headline : Headline` into `Main.lean` without altering any prior constant:

1. **Vaughan's three-sets theorem (`Published/Poonen.lean`, `Published/PairCollapse.lean`, `Published/VaughanCert.lean`, `Published/VaughanThree.lean`; commit `e332efbe7`):**
   Formalizes Poonen's weighting criterion (`exists_majority_of_sum_share_nonneg`, `exists_majority_of_slice_nonneg`), bitmask encoding (`encFin`, `pullFin`), a branch-and-bound verifier `checkSSN` with proved soundness (`sum_wt_sub_ge_of_checkSSN`), pair-collapse reductions (`PairCollapse.lean`), and pure kernel-`rfl` certificates for the five isomorphism types of three 3-sets with a common element (`k3_codes_nonneg`, `k13_codes_nonneg`, `p4_codes_nonneg`, `p3k2_codes_nonneg`, `threeK2_codes_nonneg`), proving `FranklHeightSix.vaughanThree : VaughanThree` unconditionally.
2. **Bošnjak–Marković eleven-element theorem (`Published/FCFive.lean`, `Published/FranklElevenCert.lean`, `Published/FranklElevenA.lean`, `Published/FranklElevenB.lean`; commit `ae071b9e4`):**
   Formalizes Marković's five-element FC-family lemma (`FCFive.lean`, using `vaughanThree`), pure kernel-`rfl` Poonen weighting certificates (`FranklElevenCert.lean`), Bošnjak–Marković Lemmas 3.1–3.11 (`FranklElevenA.lean`), and the final exclusion cascade `no_two_triples`, `no_triple_subset_quad`, `no_triple_disjoint_quad`, `no_triple`, `no_quad_subset_five`, `no_quad`, `BM11Ctx.absurd` (`FranklElevenB.lean`), proving `FranklHeightSix.franklEleven : FranklEleven` and `Counterexample.twelve_le_ground` (`12 ≤ (ground F).card` for every counterexample).
3. **Direct `n = 12` closure (`Twelve/Cert.lean`, `Twelve/RegularAndBands.lean`, `Twelve/TwoZeroTwelve.lean`; commit `131cf13b9`):**
   - In `Twelve/RegularAndBands.lean`: at `n = 12, k = 4`, case D has `|F10 \ {C_y}| = 16 = 2^4`, which forces `A ↦ A ∩ T00` to be an order-isomorphism onto `P(Q)` (`|Q| = 4`) and yields a 5-chain inside `F10 \ {C_y}` below `C_y ⊂ U`, a 7-chain contradicting `HeightLE F 6` (`BandPair.not_caseD_twelve`). Closes `p = 0`, `(1, 0)`, `(1, 1)`, local caps, `TwoZero` existence, two large cross unions, nested gap `≤ 4`, and incomparable `(3, 3)` at `n = 12`.
   - In `Twelve/TwoZeroTwelve.lean` and `Twelve/Cert.lean`: closes nested attached directly, nested atomic via two kernel-`rfl` certificates (`cert_nested_atomic_3/4`), incomparable `b = 4, c = 3` via disjoint rectangle sides `2 P_B + P_C ≤ R^2 + 8(14 - R)`, incomparable one-attached via the atomic trace lower bound `W ≥ W_C + (c - 1)(13 - d_C)` and two kernel-`rfl` certificates (`cert_one_attached_3/4`), and incomparable both-atomic via `card_sub_two_le_of_heightLE_two` (in a height-two union-closed family `D`, every member has size `≥ |D| - 2`, forcing `Disjoint D00(E) D00(E')` whenever `d_B ≥ sRem + 3 ∨ d_C ≥ sRem + 3`) and four kernel-`rfl` certificates (`cert_both_atomic_3`, `cert_both_atomic_4_b3/b4/b5`). Yields `TwoZero.absurd_twelve`, `CriticalPair.absurd_twelve`, and `headline_of_twelve_of_triples`.
4. **Assembly and master merge (`Main.lean`, `FranklHeightSix.lean`; commits `131cf13b9`, `ef635da14`):**
   Adds `headline_of_twelve` and unconditional `headline : Headline`, and merges `origin/master` (`d623013f4`) cleanly (union on `CONTENTS.md`, clean auto-merge on `lean/Mathproofs.lean`, zero diff on `FranklHeightSix`).

### 27.2 Statement identity and dossier invariance

- **Dossier invariance:** `git diff --quiet 3b516ac15 HEAD -- research/dossiers/frankl-height-six-near-floor` exits 0.
- **Prior-declaration invariance against §26 verified Lean head `193b392d0` (whose `lean/` tree is byte-identical to `81487c9a3`):** comparing the fresh elaborated constant dump `dump_ef635da14.tsv` (5,633 constants) against `cert-t8/dump_193b392d0.tsv` (3,353 constants) found **3,353 of 3,353 prior constants 100% byte-for-byte identical** in kind, module, elaborated type, and definition body (`changed: []`, `removed: []`), plus **2,280 newly added constants** (`new_count: 5633`). Zero prior theorems, definitions, or hypotheses were weakened or altered.
- **Branch/master ancestry:** `git merge-base --is-ancestor origin/master HEAD` exits 0 (`origin/master` = `d623013f4`).

### 27.3 Commands and exit codes

Here `$CERT` is `/root/projects/math/scratch/verify-138-cache/cert-9r` (on `/dev/sdb`, ≥550 GiB free; `/` maintained ≥118 GiB free throughout, well above the 100 GiB floor), `$TC` is the pinned Lean 4.35.0 toolchain (`eb6cafb7290e`), and `$OUT` is `$CERT/build`, created empty before the fresh build.

| Check | Command | Exit |
|---|---|---|
| Master ancestry | `git merge-base --is-ancestor origin/master HEAD` (`d623013f4`) | 0 |
| Lean identity (`131cf13b9`→`ef635da14`) | `git diff --quiet 131cf13b9 ef635da14 -- lean/MathProofs/FranklHeightSix lean/MathProofs/FranklHeightSix.lean` | 0 |
| Lean identity (`ef635da14`→`09bfdd77f`) | `git diff --quiet ef635da14 09bfdd77f -- lean/MathProofs` | 0 |
| Export (`ef635da14`) | `git archive ef635da14 lean/MathProofs/FranklHeightSix lean/MathProofs/FranklHeightSix.lean \| tar -x -C $CERT/tree` | 0 |
| Fresh build (`ef635da14`) | `lean -DwarningAsError=true -R $CERT/tree/lean -o ...` per file in import order (`cert-9r/run_cert.py`) | 0 for all 62 files; `FRESH_BUILD_STATUS(ef635da14)=0` |
| Axioms | `LEAN_PATH="$OUT:..." $TC/bin/lean $CERT/Axioms.lean` | 0 (5,252 theorems, 381 other constants; 0 non-standard) |
| Type dump (`ef635da14`) | `DUMP_OUT=$CERT/dump_ef635da14.tsv $TC/bin/lean $CERT/Dump.lean` | 0 (5,633 constants) |
| Dump comparison vs `193b392d0` | `compare_dumps(cert-t8/dump_193b392d0.tsv, $CERT/dump_ef635da14.tsv)` | 3,353 identical, 0 changed, 0 removed, 2,280 added |
| `leanchecker` replay (×2) | `$TC/bin/leanchecker MathProofs.FranklHeightSix.<M>` on all 61 modules, twice | 0 for all 61 modules, both runs (`run1=0`, `run2=0`) |
| Forbidden tokens | §18.4 `grep -rnE` on exported `ef635da14` tree | 1 (no match) |
| Layout | Python scan of line lengths (≤100), tabs, trailing whitespace | 0 (62 files, 30,223 lines, 0 violations) |
| Dossier invariance | `git diff --quiet 3b516ac15 HEAD -- research/dossiers/frankl-height-six-near-floor` | 0 |
| Paper checks | ASCII, brace balance, label/ref/cite check, `\lean{...}` name check vs `dump_ef635da14.tsv` | 0 (0 non-ASCII, 0 missing refs/cites, 444/444 declarations matched) |
| CI | `gh run list` on `brian/frankl-height-six-near-floor` & `lane/math-verify-138-wip-20261210` | `success` on all runs in §27.8 |

The build used the pinned Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and read-only Mathlib `56a00585` oleans. No software was installed, removed, or reconfigured.

### 27.4 Fresh build

Every module of the `ef635da14` archive export was compiled into empty `$OUT`, one module at a time in topological import order, with `lean -DwarningAsError=true`. No module printed any output or warning (`FRESH_BUILD_STATUS(ef635da14)=0`).

| Module (`lean/MathProofs/FranklHeightSix/…`) | Lines | Exit | Wall time (s) | Max RSS (MiB) |
|---|---:|---:|---:|---:|
| `Band/Incomparable/Scalar.lean` | 245 | 0 | 10.4 | 1932 |
| `Band/Incomparable/OneAttachedScalar.lean` | 333 | 0 | 13.2 | 2440 |
| `Band/Incomparable/BothAtomicLargeBScalar.lean` | 122 | 0 | 2.4 | 1785 |
| `Band/TwoZero/Scalar.lean` | 203 | 0 | 7.4 | 1804 |
| `Band/NestedGap/Scalar.lean` | 39 | 0 | 2.2 | 1724 |
| `Basic.lean` | 160 | 0 | 1.3 | 1687 |
| `Height.lean` | 231 | 0 | 1.3 | 1713 |
| `Deletion.lean` | 100 | 0 | 1.3 | 1680 |
| `Small.lean` | 158 | 0 | 1.3 | 1695 |
| `Minimality.lean` | 234 | 0 | 1.4 | 1717 |
| `LargeClosure.lean` | 171 | 0 | 1.4 | 1697 |
| `Staircase.lean` | 231 | 0 | 1.5 | 1731 |
| `CrossBound.lean` | 232 | 0 | 1.4 | 1715 |
| `LowWeight.lean` | 141 | 0 | 1.5 | 1719 |
| `Floor.lean` | 167 | 0 | 1.6 | 1834 |
| `Trim.lean` | 167 | 0 | 1.5 | 1824 |
| `Vaughan.lean` | 63 | 0 | 1.4 | 1805 |
| `Band/Basic.lean` | 300 | 0 | 1.7 | 1829 |
| `Band/ExceptionalPair.lean` | 810 | 0 | 2.7 | 1894 |
| `Band/TwoZero.lean` | 413 | 0 | 2.5 | 1875 |
| `Band/NestedGap.lean` | 379 | 0 | 1.8 | 1859 |
| `Band/OneOne/Scalar.lean` | 275 | 0 | 3.7 | 1843 |
| `Band/OneOne.lean` | 418 | 0 | 3.0 | 1911 |
| `Band/Incomparable.lean` | 300 | 0 | 2.7 | 1860 |
| `Band/TwoZero/Geometry.lean` | 443 | 0 | 4.0 | 1893 |
| `Band/Incomparable/Attached.lean` | 450 | 0 | 9.8 | 1954 |
| `Band/Incomparable/BothAtomic.lean` | 579 | 0 | 3.8 | 1968 |
| `Band/TwoZero/Symmetry.lean` | 419 | 0 | 2.5 | 1942 |
| `Band/Incomparable/BothAtomicCert.lean` | 1106 | 0 | 83.5 | 5158 |
| `Band/Incomparable/BothAtomicSmallBScalar.lean` | 663 | 0 | 21.8 | 2733 |
| `Band/Incomparable/BothAtomicPairFourScalar.lean` | 812 | 0 | 12.6 | 2627 |
| `Band/Incomparable/BothAtomicComplete.lean` | 958 | 0 | 8.6 | 2347 |
| `Band/Incomparable/OneAttached.lean` | 142 | 0 | 3.9 | 1922 |
| `Band/NestedSmall/Scalar.lean` | 144 | 0 | 9.9 | 1857 |
| `Band/NestedSmall.lean` | 786 | 0 | 7.8 | 2084 |
| `Band/NestedSmall/CompleteScalar.lean` | 827 | 0 | 24.4 | 3422 |
| `Band/NestedSmall/Complete.lean` | 405 | 0 | 4.4 | 1963 |
| `Band/Regular.lean` | 255 | 0 | 2.3 | 1883 |
| `Band/Exceptional.lean` | 299 | 0 | 2.4 | 1864 |
| `ThirdBand/Scalar.lean` | 100 | 0 | 3.2 | 1752 |
| `ThirdBand.lean` | 62 | 0 | 2.3 | 1824 |
| `FourthBand/Scalar.lean` | 182 | 0 | 5.5 | 1793 |
| `FourthBand.lean` | 61 | 0 | 1.7 | 1832 |
| `FifthBand/Scalar.lean` | 128 | 0 | 4.1 | 1764 |
| `FifthBand.lean` | 98 | 0 | 1.8 | 1855 |
| `SixthBand/Scalar.lean` | 119 | 0 | 7.9 | 1777 |
| `SixthBand.lean` | 121 | 0 | 1.8 | 1874 |
| `LastBands.lean` | 133 | 0 | 2.0 | 1890 |
| `Band/BoundedResidual.lean` | 111 | 0 | 1.3 | 1880 |
| `Published/Poonen.lean` | 934 | 0 | 2.4 | 1892 |
| `Published/PairCollapse.lean` | 537 | 0 | 1.9 | 1879 |
| `Published/VaughanCert.lean` | 898 | 0 | 10.7 | 2075 |
| `Published/VaughanThree.lean` | 589 | 0 | 6.9 | 2018 |
| `Published/FCFive.lean` | 775 | 0 | 8.9 | 1938 |
| `Published/FranklElevenCert.lean` | 936 | 0 | 12.1 | 2393 |
| `Published/FranklElevenA.lean` | 3895 | 0 | 16.5 | 2911 |
| `Published/FranklElevenB.lean` | 3312 | 0 | 10.1 | 2703 |
| `Twelve/Cert.lean` | 637 | 0 | 21.6 | 2724 |
| `Twelve/RegularAndBands.lean` | 851 | 0 | 14.0 | 2355 |
| `Twelve/TwoZeroTwelve.lean` | 807 | 0 | 12.9 | 2344 |
| `Main.lean` | 624 | 0 | 1.6 | 1980 |
| `FranklHeightSix.lean (umbrella)` | 133 | 0 | 1.3 | 1909 |
| **Total** | **30,223** | | | |

The slowest and largest module remains `Band/Incomparable/BothAtomicCert.lean` (83.5 s, 5,158 MiB); all 11 newly added modules under `Published/` and `Twelve/` compiled in 1.9–21.6 s and 1,879–2,911 MiB.

### 27.5 Forbidden tokens and layout

The §18.4 scan on the exported `ef635da14` tree finds no `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by`, `@[extern`, `unsafe`, `maxHeartbeats`, `skipKernelTC`, or `decide +kernel`; `grep` exits 1 (no match). The only `set_option` lines in the entire 62-file tree remain the nine pre-existing local `set_option hygiene false in` declarations in `Band/ExceptionalPair.lean`. Across all 62 files (30,223 lines), 0 lines exceed 100 characters, 0 lines have trailing whitespace, and 0 files contain tabs.

### 27.6 Axioms (verbatim, from the fresh build)

`Axioms.lean` imported `MathProofs.FranklHeightSix` against the fresh `$OUT`, enumerated every constant across all 61 non-umbrella modules, and ran `#print axioms` and `#check` on all main and new theorems. Output (verbatim):

```text
modules: 61; theorems: 5252; other constants: 381
axioms used (union, sorted): [Classical.choice, Quot.sound, propext]
constants with a non-standard axiom: 0 []
'FranklHeightSix.tian_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.floor_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.third_band_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.fourth_band_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.fifth_band_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_bandRests' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_bandRest' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_atMostOneExtra' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_twoLargeCrossRest' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_residualLargeCrossRest' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_smallResidualLargeCrossRest' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_boundedResidualLargeCrossRest' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_large' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_thirteen' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_franklTwelve_vaughanThree' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_published' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.vaughanThree' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.franklEleven' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.Counterexample.twelve_le_ground' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.TwelveCert.cert_nested_atomic_3' does not depend on any axioms
'FranklHeightSix.TwelveCert.cert_nested_atomic_4' does not depend on any axioms
'FranklHeightSix.TwelveCert.cert_one_attached_3' does not depend on any axioms
'FranklHeightSix.TwelveCert.cert_one_attached_4' does not depend on any axioms
'FranklHeightSix.TwelveCert.cert_both_atomic_3' depends on axioms: [propext]
'FranklHeightSix.TwelveCert.cert_both_atomic_4_b3' depends on axioms: [propext]
'FranklHeightSix.TwelveCert.cert_both_atomic_4_b4' depends on axioms: [propext]
'FranklHeightSix.TwelveCert.cert_both_atomic_4_b5' depends on axioms: [propext]
'FranklHeightSix.TwoZero.absurd_twelve' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.CriticalPair.absurd_twelve' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_twelve_of_triples' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_thirteen_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_franklTwelve' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_twelve' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline' depends on axioms: [propext, Classical.choice, Quot.sound]
FranklHeightSix.vaughanThree : FranklHeightSix.VaughanThree
FranklHeightSix.franklEleven : FranklHeightSix.FranklEleven
@FranklHeightSix.Counterexample.twelve_le_ground : ∀ {h : ℕ} {F : Finset (Finset ℕ)},
  FranklHeightSix.Counterexample h F → 12 ≤ (FranklHeightSix.ground F).card
FranklHeightSix.headline_of_twelve_of_triples {F : Finset (Finset ℕ)} (hF : FranklHeightSix.IsMinimum 6 F)
  (h12 : (FranklHeightSix.ground F).card = 12) (htri : ∀ (a : ℕ), {A ∈ F | A.card = 3 ∧ a ∈ A}.card ≤ 2) :
  4 * (FranklHeightSix.ground F).card + 10 ≤ F.card
FranklHeightSix.headline_of_thirteen_uncond {F : Finset (Finset ℕ)} (hF : FranklHeightSix.IsMinimum 6 F)
  (h13 : 13 ≤ (FranklHeightSix.ground F).card) : 4 * (FranklHeightSix.ground F).card + 10 ≤ F.card
FranklHeightSix.headline_of_franklTwelve (VZ : FranklHeightSix.FranklTwelve) : FranklHeightSix.Headline
FranklHeightSix.headline_of_twelve {F : Finset (Finset ℕ)} (hF : FranklHeightSix.IsMinimum 6 F)
  (h12 : (FranklHeightSix.ground F).card = 12) : 4 * (FranklHeightSix.ground F).card + 10 ≤ F.card
FranklHeightSix.headline : FranklHeightSix.Headline
def FranklHeightSix.Headline : Prop :=
∀ (F : Finset (Finset ℕ)), FranklHeightSix.IsMinimum 6 F → 4 * (FranklHeightSix.ground F).card + 10 ≤ F.card
def FranklHeightSix.VaughanThree : Prop :=
∀ (G : Finset (Finset ℕ)),
  FranklHeightSix.UnionClosed G →
    ∀ (a : ℕ),
      ∀ A ∈ G,
        ∀ B ∈ G,
          ∀ C ∈ G,
            A ≠ B →
              A ≠ C →
                B ≠ C →
                  A.card = 3 →
                    B.card = 3 → C.card = 3 → a ∈ A → a ∈ B → a ∈ C → ∃ x, G.card ≤ 2 * FranklHeightSix.freq G x
def FranklHeightSix.FranklTwelve : Prop :=
∀ (G : Finset (Finset ℕ)),
  FranklHeightSix.UnionClosed G →
    (∃ A ∈ G, A.Nonempty) → (FranklHeightSix.ground G).card ≤ 12 → ∃ x, G.card ≤ 2 * FranklHeightSix.freq G x
def FranklHeightSix.HeightFive : Prop :=
∀ (G : Finset (Finset ℕ)), ¬FranklHeightSix.Counterexample 5 G
```

In total, 5,252 theorems and 381 other constants (compiler-generated auxiliaries included) across all 61 modules use exclusively `propext`, `Classical.choice`, and `Quot.sound`; zero constants use any non-standard axiom. Four of the eight `TwelveCert` pure-`rfl` certificates depend on **no axioms at all**, and the other four depend solely on `propext`.

### 27.7 `leanchecker` replay

`leanchecker` from the pinned 4.35.0 toolchain replayed every one of the 61 non-umbrella modules of the fresh `$OUT` build in the kernel, twice. All 61 modules exited 0 with empty output in both runs (`LEANCHECKER_STATUS(run1)=0`, `LEANCHECKER_STATUS(run2)=0`).

| Module (`MathProofs.FranklHeightSix.…`) | Exit | Wall time (s), run 1 / run 2 | Max RSS (MiB), run 1 | Max RSS (MiB), run 2 |
|---|---:|---:|---:|---:|
| `Band.Incomparable.Scalar` | 0 | 12.0 / 10.7 | 1436 | 1467 |
| `Band.Incomparable.OneAttachedScalar` | 0 | 13.2 / 13.8 | 1466 | 1498 |
| `Band.Incomparable.BothAtomicLargeBScalar` | 0 | 9.8 / 9.7 | 1435 | 1466 |
| `Band.TwoZero.Scalar` | 0 | 9.4 / 9.5 | 1439 | 1471 |
| `Band.NestedGap.Scalar` | 0 | 9.2 / 9.3 | 1427 | 1459 |
| `Basic` | 0 | 9.0 / 9.1 | 1406 | 1440 |
| `Height` | 0 | 9.2 / 9.1 | 1420 | 1452 |
| `Deletion` | 0 | 9.1 / 9.2 | 1413 | 1445 |
| `Small` | 0 | 9.1 / 9.2 | 1411 | 1443 |
| `Minimality` | 0 | 9.2 / 9.4 | 1415 | 1448 |
| `LargeClosure` | 0 | 9.3 / 9.1 | 1417 | 1446 |
| `Staircase` | 0 | 9.4 / 9.4 | 1419 | 1451 |
| `CrossBound` | 0 | 9.3 / 9.3 | 1428 | 1460 |
| `LowWeight` | 0 | 9.4 / 9.2 | 1436 | 1467 |
| `Floor` | 0 | 9.4 / 9.3 | 1525 | 1558 |
| `Trim` | 0 | 9.2 / 9.2 | 1517 | 1551 |
| `Vaughan` | 0 | 9.3 / 9.2 | 1517 | 1551 |
| `Band.Basic` | 0 | 9.6 / 9.7 | 1518 | 1552 |
| `Band.ExceptionalPair` | 0 | 9.4 / 9.3 | 1520 | 1553 |
| `Band.TwoZero` | 0 | 13.0 / 12.4 | 4472 | 5119 |
| `Band.NestedGap` | 0 | 10.1 / 10.3 | 2373 | 2202 |
| `Band.OneOne.Scalar` | 0 | 10.1 / 10.3 | 1460 | 1460 |
| `Band.OneOne` | 0 | 12.0 / 11.8 | 2941 | 3003 |
| `Band.Incomparable` | 0 | 56.4 / 80.5 | 20585 | 17478 |
| `Band.TwoZero.Geometry` | 0 | 9.7 / 10.1 | 1567 | 1553 |
| `Band.Incomparable.Attached` | 0 | 9.9 / 11.8 | 1575 | 1574 |
| `Band.Incomparable.BothAtomic` | 0 | 9.9 / 12.3 | 1583 | 1581 |
| `Band.TwoZero.Symmetry` | 0 | 9.6 / 10.7 | 1586 | 1583 |
| `Band.Incomparable.BothAtomicCert` | 0 | 51.1 / 54.9 | 3329 | 3328 |
| `Band.Incomparable.BothAtomicSmallBScalar` | 0 | 18.8 / 18.5 | 1493 | 1493 |
| `Band.Incomparable.BothAtomicPairFourScalar` | 0 | 15.4 / 15.8 | 1504 | 1503 |
| `Band.Incomparable.BothAtomicComplete` | 0 | 12.8 / 12.5 | 1627 | 1626 |
| `Band.Incomparable.OneAttached` | 0 | 9.6 / 9.9 | 1588 | 1585 |
| `Band.NestedSmall.Scalar` | 0 | 10.1 / 10.1 | 1469 | 1468 |
| `Band.NestedSmall` | 0 | 20.9 / 21.5 | 6066 | 6236 |
| `Band.NestedSmall.CompleteScalar` | 0 | 19.0 / 19.2 | 1506 | 1506 |
| `Band.NestedSmall.Complete` | 0 | 9.7 / 9.8 | 1602 | 1603 |
| `Band.Regular` | 0 | 9.8 / 9.9 | 1557 | 1557 |
| `Band.Exceptional` | 0 | 10.2 / 9.5 | 1555 | 1554 |
| `ThirdBand.Scalar` | 0 | 10.3 / 9.4 | 1459 | 1464 |
| `ThirdBand` | 0 | 12.9 / 10.4 | 2403 | 2312 |
| `FourthBand.Scalar` | 0 | 10.4 / 9.6 | 1463 | 1465 |
| `FourthBand` | 0 | 10.8 / 10.6 | 2506 | 2512 |
| `FifthBand.Scalar` | 0 | 9.4 / 9.3 | 1470 | 1466 |
| `FifthBand` | 0 | 11.7 / 10.4 | 2479 | 2323 |
| `SixthBand.Scalar` | 0 | 10.3 / 9.3 | 1465 | 1466 |
| `SixthBand` | 0 | 12.4 / 10.6 | 2535 | 2599 |
| `LastBands` | 0 | 10.9 / 9.7 | 1572 | 1574 |
| `Band.BoundedResidual` | 0 | 9.7 / 9.3 | 1617 | 1616 |
| `Published.Poonen` | 0 | 9.7 / 9.3 | 1542 | 1547 |
| `Published.PairCollapse` | 0 | 10.1 / 9.6 | 1552 | 1554 |
| `Published.VaughanCert` | 0 | 17.8 / 15.4 | 1641 | 1648 |
| `Published.VaughanThree` | 0 | 9.9 / 9.9 | 1574 | 1585 |
| `Published.FCFive` | 0 | 11.1 / 9.8 | 1641 | 1647 |
| `Published.FranklElevenCert` | 0 | 17.2 / 15.1 | 2062 | 2075 |
| `Published.FranklElevenA` | 0 | 12.9 / 12.8 | 1599 | 1599 |
| `Published.FranklElevenB` | 0 | 12.6 / 13.3 | 1608 | 1608 |
| `Twelve.Cert` | 0 | 21.6 / 23.2 | 1973 | 1973 |
| `Twelve.RegularAndBands` | 0 | 12.6 / 13.3 | 1650 | 1650 |
| `Twelve.TwoZeroTwelve` | 0 | 12.1 / 12.7 | 1655 | 1646 |
| `Main` | 0 | 9.6 / 10.2 | 1667 | 1658 |

All 11 newly added modules replayed in 9.3–23.2 s and 1,542–2,075 MiB. As noted in §26.7, `leanchecker MathProofs.FranklHeightSix.Band.Incomparable` checks all nine modules carrying that prefix in one process.

### 27.8 CI

All runs are the workflow `Lean Action CI` (`.github/workflows/lean_action_ci.yml`, unchanged); times are UTC.

| Run | Branch | Event | Head | Result | Created–completed |
|---|---|---|---|---|---|
| 49070316256 | `lane/math-verify-138-wip-20261210` | push | `e332efbe7` | success | 2026-12-13 05:10:54–05:48:37 |
| 49077408303 | `lane/math-verify-138-wip-20261210` | push | `ae071b9e4` | success | 2026-12-13 06:35:20–06:56:56 |
| 49079346367 | `lane/math-verify-138-wip-20261210` | push | `131cf13b9` | success | 2026-12-13 06:58:17–07:01:55 |
| 49079467288 | `lane/math-verify-138-wip-20261210` | push | `ef635da14` | success | 2026-12-13 06:59:46–07:06:11 |
| 49082461179 | `lane/math-verify-138-wip-20261210` | push | `09bfdd77f` | success | 2026-12-13 07:34:03–07:46:09 |
| 49082464331 | `brian/frankl-height-six-near-floor` (PR head) | push | `09bfdd77f` | success | 2026-12-13 07:34:05–07:46:04 |
| 49082469604 | `brian/frankl-height-six-near-floor` (PR head) | pull_request | `09bfdd77f` | success | 2026-12-13 07:34:08–07:42:55 |

The verified Lean head `ef635da14` and the paper/docs commit `09bfdd77f` have byte-identical `lean/MathProofs` trees (`git diff --quiet ef635da14 09bfdd77f -- lean/MathProofs` exits 0). The runs triggered by this receipt commit itself are reported in the lane's completion summary.

After the pushes, PR #138 remains open, draft, `MERGEABLE` (`CLEAN`), unmerged, and uncommented. `origin/master` (`d623013f4`) is an ancestor of the branch head.

### 27.9 Paper and PDF status

**Title.** *Minimum height-six Frankl counterexamples: four size bands and a reduction of the last two* (draft, 10 December 2026), unchanged. Its source (`paper.tex`), `README.md`, `lean/docs/frankl-height-six-near-floor.md`, and root `CONTENTS.md` entry all match verified Lean head `ef635da14`.

**What changed.**
- Abstract, Table 1 (`tab:status`), Section 1, and Section 2 updated to state that `FranklHeightSix.headline` proves `Headline` (`|F| ≥ 4n + 10`) **unconditionally** in Lean 4 with zero external hypotheses (at commit `ef635da14`), summarizing `vaughanThree`, `franklEleven` / `Counterexample.twelve_le_ground`, `headline_of_twelve`, and `headline_of_thirteen_uncond`, while preserving all earlier conditional statements unchanged.
- Section 13 adds Theorems `thm:vaughan-three` (`FranklHeightSix.vaughanThree`), `thm:frankl-eleven` (`FranklHeightSix.franklEleven`, `Counterexample.twelve_le_ground`), `thm:twelve` (`headline_of_twelve_of_triples`, `headline_of_twelve`), and `thm:headline-uncond` (`headline_of_thirteen_uncond`, `headline_of_franklTwelve`, `FranklHeightSix.headline`).
- Sections 14, 15, and 16 updated with exact tranche-9 counts (62 files, 30,223 lines, 5,252 theorems, 381 other constants), noting that `FranklHeightSix.headline` has zero unformalized mathematical hypotheses.
- Bibliography adds `Poonen` (1992), `Markovic` (2007), and `BM` (Bošnjak–Marković, 2008).

**Source checks.**
- ASCII only: `0` non-ASCII lines.
- Structural checks: 119 labels (0 duplicates), 441 references (`0` missing), 20 citations (`0` missing), balanced braces (`final = 0`, `min = 0`).
- Name check against `dump_ef635da14.tsv` (5,633 constants): 463 distinct `\lean{...}` tokens extracted; **444 match a constant of the development**, 15 are expected non-declarations (`ef635da14`, `56a00585`, `Classical.choice`, `Quot.sound`, `propext`, `#print axioms`, `admit`, `axiom`, `decide +kernel`, `lean -DwarningAsError=true`, `leanchecker`, `maxHeartbeats`, `native_decide`, `rfl`, `sorry`), and 4 are the same expected non-matches as in §25.9 and §26.9 (`proper_fiber_cap`, `W`, `Wb`, `Wt`).

**PDF status (honest host limitation).** As in §26.9, `dominic` has no LaTeX or Tectonic installation and standing rules prohibit fresh installs without explicit per-machine permission. Therefore `paper.pdf` was **not** rebuilt on `dominic` and remains untouched as the historical 36-page §25 PDF (`9ae125fd3dfa9b66bc88554cd3f052c27c2153c2e8026dc9d26ced13384bd442`). Both `README.md` and root `CONTENTS.md` record that `paper.tex` governs tranche 9 and that `paper.pdf` awaits regeneration on a TeX-equipped machine via the deterministic Tectonic command in `README.md`.

**Digests (sha256).**

```text
9ae125fd3dfa9b66bc88554cd3f052c27c2153c2e8026dc9d26ced13384bd442  paper.pdf  (historical §25 PDF, 36 pages)
fc578fc080ff29bceedb44cc70453e6ad1ae58971c2cd81006c68911efb56d23  paper.tex
18be9ea342fb7a30413557bdb3b0f13b6297a3b5961dae37e537e0849fd54cc8  README.md
eaad576e1eb44c3b17d66965687c56328adc8c07a85096fdde7381d73b11cb3a  CONTENTS.md (root)
```

### 27.10 Files (sha256)

The Lean proof sources under `lean/MathProofs/FranklHeightSix` are byte-identical at `131cf13b9`, `ef635da14`, and `09bfdd77f`. New or changed `FranklHeightSix` Lean and scope files against `193b392d0` (§26):

```text
53cdf94d5e2236a188b484f3a0c6bb6025364b0124a9786f1ffda86868cf9f06  lean/MathProofs/FranklHeightSix.lean
6939fef2889e55455c346c062ed72251636abc1daa1642abda820938a17622d7  lean/MathProofs/FranklHeightSix/Main.lean
bb0bcea4e68298298d43faeb4b2c550f903b0c158a2c53f8a2bbbbc82f7b1d94  lean/MathProofs/FranklHeightSix/Published/Poonen.lean
66339edbf9c75772b3f78407cf32acceb1886b74e8d9e8e820e084c10c677045  lean/MathProofs/FranklHeightSix/Published/PairCollapse.lean
97fa3aa5702e2572cd6407082aa682c37e799cadfa41a53b721c4785b58b2194  lean/MathProofs/FranklHeightSix/Published/VaughanCert.lean
8248c20943442412951c41db74fcd97fb150ca740249d13241079fdb688b69d6  lean/MathProofs/FranklHeightSix/Published/VaughanThree.lean
fc3197cbb5d135c40844c3970628de4f18e849af018295c662fdec85e49bad5a  lean/MathProofs/FranklHeightSix/Published/FCFive.lean
2e1a1e21f4f0aa92ca706173cd3ad2c86037d7d2739c61fbcc3d2545e60459b5  lean/MathProofs/FranklHeightSix/Published/FranklElevenCert.lean
883b29726c54ab3e3dcdc190ea18c1d12eb7294bfaec7487c8081ccf7dfbb76c  lean/MathProofs/FranklHeightSix/Published/FranklElevenA.lean
3855527f265257051f32dc6832c9e203771e7612d348d45a64d1597ae85e6068  lean/MathProofs/FranklHeightSix/Published/FranklElevenB.lean
0228bd465b56ca49cf2697e05da6f39a5814bf91f9f2bb6da9822c3002a915ca  lean/MathProofs/FranklHeightSix/Twelve/Cert.lean
9449d13065ffa4e1a6a36b38b56ddb2ef915e759d8eea4c12edfd59e78e0fc5d  lean/MathProofs/FranklHeightSix/Twelve/RegularAndBands.lean
2dbd8e944872cc046d4718c311bb1231ec3c5be6999ee53ed74c3f2e968cec5f  lean/MathProofs/FranklHeightSix/Twelve/TwoZeroTwelve.lean
6e1889f694ef3ddcd701f556e41b5187312bd4e8808ffcbe8581dcdcfec51f97  lean/docs/frankl-height-six-near-floor.md
```

The other 49 Lean files under `lean/MathProofs/FranklHeightSix/` are unchanged from §26.

### 27.11 Bar

| Bar item | Result |
|---|---|
| `Headline` proved unconditionally | **Met.** `FranklHeightSix.headline : FranklHeightSix.Headline` proved with **zero external hypotheses** (`vaughanThree` + `franklEleven` + `headline_of_twelve` + `headline_of_thirteen_uncond`). |
| Prior hypotheses and endpoints never weakened | **Met.** 3,353 of 3,353 constants at `193b392d0` (`81487c9a3`) are 100% byte-for-byte identical in kind, module, type, and body (`changed: []`, `removed: []`; 2,280 added). |
| Fresh build (`-DwarningAsError=true`) | **Met.** 62 of 62 exported files exit 0 with empty output (30,223 lines; §27.4). |
| No `sorry`, `admit`, `native_decide`, `decide +kernel`, `maxHeartbeats` | **Met.** Forbidden-token scan exits 1 (0 matches; §27.5). |
| `#print axioms`: standard only | **Met.** All 5,252 theorems and 381 other constants across 61 modules use only `propext`, `Classical.choice`, `Quot.sound` (0 non-standard; §27.6). |
| `leanchecker` replay | **Met.** 61 of 61 modules exit 0 with empty output, twice (§27.7). |
| Paper updated and PDF rebuilt | **Partial (sole remaining bar item).** `paper.tex`, `README.md`, `lean/docs/frankl-height-six-near-floor.md`, and `CONTENTS.md` updated to match `ef635da14` (ASCII-only, 444/444 Lean names matched, 0 missing refs/cites); `paper.pdf` not rebuilt on `dominic` due to absence of LaTeX/Tectonic and standing no-fresh-install rule (§27.9). |
| Master merged (`d623013f4`) | **Met.** `origin/master` (`d623013f4`) is an ancestor of `HEAD`. |
| Disk floor (`/` ≥ 100 GiB free) | **Met.** `/` held ≥118 GiB free and `/dev/sdb` held ≥550 GiB free throughout; builds ran one at a time. |
| No merge, no un-draft, no PR comment | **Met.** PR #138 remains open, draft, `MERGEABLE`, `CLEAN`, unmerged, and uncommented. |
| CI | **Met.** All `Lean Action CI` runs in §27.8 exited 0 (`success`). |

| Progress across tranches | §25 | §26 | §27 |
|---|---|---|---|
| PR C++ census families left unformalized | 1 (2 programs) | **0 (all 6 replaced)** | **0 (all 6 replaced)** |
| `VaughanThree` | external hypothesis | external hypothesis | **PROVED unconditionally (`vaughanThree`)** |
| Small-universe lower bound | `FranklTwelve` hypothesis (`n ≥ 13`) | `FranklTwelve` hypothesis (`n ≥ 13`) | **PROVED unconditionally (`franklEleven` `n ≥ 12` + direct `n = 12` closure `headline_of_twelve`)** |
| `Headline` (`|F| ≥ 4n + 10`) for `n ≥ 13` | `n ≥ 1024` (from `VaughanThree`) | `n ≥ 13` (from `VaughanThree`) | **UNCONDITIONAL (`headline_of_thirteen_uncond`)** |
| Full `Headline` (`|F| ≥ 4n + 10`, all `n`) | `HeightFive` + `FranklTwelve` + `VaughanThree` + `BoundedResidualLargeCrossRest 3, 4` | `FranklTwelve` + `VaughanThree` alone | **100% UNCONDITIONAL (`FranklHeightSix.headline`, ZERO external hypotheses)** |

## 28. Tranche 9 resumed on dominic, 2026-12-13 (math-formalize9r-138)

**Headline verdict — PASS.** `FranklHeightSix.headline : Headline` has no mathematical inputs beyond the stated minimum-counterexample premise. The paper and its 40-page PDF now agree. This resolves the PDF item in §27.11.

**Full twelve-point formalization — PARTIAL.** The new [supplement](lean/docs/frankl-height-six-near-floor.md#supplement-on-the-twelve-element-theorem) proves two sufficient conditions for the usual half-frequency conclusion. It also proves `FranklTwelve ↔ TwelveResidual`. Proving `TwelveResidual` remains open. The headline has no dependency on the supplement.

### 28.1 Branch and statement checks

At resumption, `gh pr view 138 --json state,mergedAt,headRefOid,mergeCommit,headRefName` (exit 0) already reported `MERGED` at 07:57:54 UTC. The head was `44b500d0ef1e7d55334b2c8f89269bcfb17d8bfa`, with merge commit `c8d61c150cc7f729a5c957717b51bdac5f9457d4`. No PR action, review, comment, or push to the PR branch or master was made in this run. All new work is on the existing `lane/math-verify-138-wip-20261210` branch.

The WIP branch fast-forwarded to `26614aa2e35533e467bae91d7a1f137b60ab1ac0` and subsequently incorporated `f0a66022fe9b7eec848bc0075aabe561c883d7dc` (PR #147). Both catalogue entries and default imports are present. The proof and documentation snapshot for the following checks is `4fc9130574478c3f0b3dbc640fd47bf9ad44bfc6`.

| Command | Exit | Result |
|---|---:|---|
| `git fetch origin master`, `git merge --ff-only origin/master`, later `git merge --no-edit origin/master` | 0 each | Master incorporated into WIP only |
| `git merge-base --is-ancestor origin/master HEAD`, `git merge-base --is-ancestor c8d61c150 HEAD` | 0 each | Both histories included |
| `git diff --exit-code 81487c9a3 HEAD -- lean/MathProofs/FranklHeightSix/Basic.lean` | 0 | Original definitions and hypotheses unchanged |
| `git diff --exit-code ef635da14 HEAD -- lean/MathProofs/FranklHeightSix{,.lean}` | 0 | All 62 paper proof files unchanged |
| `git diff --check origin/master...HEAD` | 0 | Clean |
| `git push origin HEAD:refs/heads/lane/math-verify-138-wip-20261210` | 0 | Fast-forward WIP pushes |

### 28.2 Source comparison and exact gap

The [published abstract of Vaughan (2004)](https://combinatorialpress.com/jcmcc-articles/volume-049/three-sets-in-a-union-closed-family/) bounds the number of triples through a point in a counterexample. The contrapositive in `Basic.lean` requires three pairwise distinct triples with a common point and concludes `∃ x, G.card ≤ 2 * freq G x`. The proof in `Published/VaughanThree.lean` is already unconditional. It uses Poonen weights, pair collapse and kernel-checked finite cases.

I checked [Vučković and Živković (2017), Table I, Lemma 4 and Theorem 2](https://ipsitransactions.org/journals/papers/tir/2017jan/fullPaper.pdf#page=67) against the original `FranklTwelve` and the supplementary row definitions. Theorem 2 handles twelve points and the paper also gives the at-most-twelve consequence. The Lean formulation explicitly requires a nonempty member, so it excludes the degenerate empty-ground family. The supplementary proof removes ∅, checks the strict-majority version for the remaining family, and translates the conclusions back. The earlier proof of `franklEleven` handles smaller grounds.

The supplementary calculations use the supports of rows 25, 29, 32 and 33 with their tabulated weights. For rows 4, 18 and 17, the two triples have intersection sizes one, two and zero respectively. The Lean checks use weights 4, 4 and 3 on these supports, each with unit outside weight. Row 4 thus uses a different weighting from the paper. Row 30 uses weights 2 and 1 with an added contribution of 11 per triple and 7 per four-set. These are independent inequalities proved by the kernel, with no reliance on the published numerical minima.

Let `t` count the triples and `q` the four-sets. In the original at-most-twelve formulation, `franklTwelve_of_no_nested` proves the conclusion when no four-set lies inside a five-set. Independently, `franklTwelve_of_few_small` proves it when `11t + 7q < 51`. In particular a triple-free obstruction needs at least eight four-sets.

The remaining task is to exclude an inclusion-minimal nonempty union-closed family of nonempty sets on exactly twelve points with no strict-majority point. It must contain a four-set inside a five-set (row 30) and have `11t + 7q ≥ 51`. Height is at most ten, the size is even and at least 46, and at height at most six the size is at least 58. Each coordinate deletion identifies two members, each point occurs in at most two triples, and every smaller nonempty union-closed subfamily has a strict-majority point. The [equivalence](lean/MathProofs/FranklTwelve/Reduction.lean) proves that these restrictions suffice. This does not certify the whole of row 30 or replay all 33 rows.

### 28.3 Fresh verification

Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The workshop run directory was `/root/projects/math/scratch/verify-138-cache/resume9-20261213T193606` (`$A`). Fresh outputs and temporary files were on the workshop volume. The shared build lock was `/tmp/dominic-lean-build.lock`. The pre-build guards used `df -h / "$A"` and a root free-space floor of 107374182400 bytes. At the first check root had 114 GiB available and the workshop had 539 GiB available.

The §27 proof tree was exported from `26614aa2e` and built from an empty output directory. The supplementary proof tree was exported separately, with matching source files checked against the WIP snapshot. The Lean path contained only the fresh output directory, the installed package dependencies and the toolchain. No previous project outputs were used.

```sh
git archive 26614aa2e lean/MathProofs/FranklHeightSix{,.lean} | tar x -C "$A/tree"
TMPDIR="$A/tmp" flock /tmp/dominic-lean-build.lock python3 "$A/build.py"
# Per module in dependency order, with the fresh output directory first in LEAN_PATH
lean -DwarningAsError=true -R "$A/tree/lean" -o "$A/build/$module.olean" "$A/tree/lean/$module.lean"
lean "$A/Axioms.lean"
```

All commands exited 0. The fresh build recorded 62/62 files, 30,223 lines and no warnings or other diagnostics. The first axiom audit reported the following.

```text
modules: 61; theorems: 5252; other constants: 381
axioms used (union, sorted): [Classical.choice, Quot.sound, propext]
constants with a non-standard axiom: 0 []
'FranklHeightSix.headline' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.vaughanThree' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.franklEleven' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.Counterexample.twelve_le_ground' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_twelve' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_thirteen_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.headline_of_franklTwelve' depends on axioms: [propext, Classical.choice, Quot.sound]
FranklHeightSix.headline : FranklHeightSix.Headline
FranklHeightSix.vaughanThree : FranklHeightSix.VaughanThree
FranklHeightSix.franklEleven : FranklHeightSix.FranklEleven
```

The supplement is imported by the repository default target independently of `MathProofs.FranklHeightSix`. These are the expanded per-file build commands for the additional modules.

```sh
cd "$A/tree/lean"
for name in Slices Fives Staircase Pairs TripleChecks Triples Deficit Reduction
do
  module="MathProofs/FranklTwelve/$name"
  lean --trust=0 -DwarningAsError=true -R . -o "$A/build/$module.olean" "$module.lean"
done
lean --trust=0 -DwarningAsError=true "$A/Additional.lean"
```

Each of the eight new modules exited 0 with no diagnostics, and the combined audit exited 0. The supplement has 1,922 lines, bringing the total to 32,145. The declaration scan selected all modules with prefix `MathProofs.FranklHeightSix.` or `MathProofs.FranklTwelve.` plus the height-six umbrella. The umbrella declares no constants. The audit used `Lean.collectAxioms` on each declaration and `#print axioms` on the individual endpoints.

```text
modules: 69; theorems: 5560; other constants: 458
axioms used (union, sorted): [Classical.choice, Quot.sound, propext]
constants with a non-standard axiom: 0 []
'FranklHeightSix.VZ.no_adjacent_fives' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.VZ.small_member' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.VZ.forced_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.VZ.lower_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.franklTwelve_iff_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.VZ.obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.VZ.nested' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.franklTwelve_of_no_nested' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.VZ.small_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'FranklHeightSix.franklTwelve_of_few_small' depends on axioms: [propext, Classical.choice, Quot.sound]
```

From the repository root, these commands checked the exported inputs and the full scope.

```sh
diff -qr "$A/tree/lean/MathProofs/FranklTwelve" lean/MathProofs/FranklTwelve
diff -qr "$A/tree/lean/MathProofs/FranklHeightSix" lean/MathProofs/FranklHeightSix
cmp "$A/tree/lean/MathProofs/FranklHeightSix.lean" lean/MathProofs/FranklHeightSix.lean
rg -nw 'sorry|admit|native_decide|axiom|maxHeartbeats|unsafe|implemented_by' \
  lean/MathProofs/FranklHeightSix{,.lean} lean/MathProofs/FranklTwelve
```

The comparisons exited 0. The scan exited 1 with no matches in any of the 70 files.

### 28.4 Paper

`git diff --exit-code 44b500d0e HEAD -- "$pre/paper.tex" "$pre/paper.pdf"`, `pdfinfo`, `pdftotext -raw` and `sha256sum` all exited 0 for `pre=preprints/frankl-height-six-near-floor-December-10-2026`. The rebuilt PDF has **40 pages**. The text includes Theorems 13.16–13.19 and the §14 scope of the 62-file height-six development. The lower bound `n ≥ 12` is the consequence for counterexamples of the theorem for grounds of size at most eleven. All six bands are excluded directly at twelve. The paper does not claim the general twelve-point result.

```text
a31fbb01990e69bebd20d8d5c5d22958c7f44ebf1662ba6cf0c44197df3dcde8  paper.pdf
fc578fc080ff29bceedb44cc70453e6ad1ae58971c2cd81006c68911efb56d23  paper.tex
```

Commit `44b500d0e` supplied the PDF from two pdfLaTeX passes on the unchanged §27 source. No new TeX build was needed. This host has raw pdfTeX but no pdfLaTeX format or Tectonic. The catalogue, README and Lean proof map now distinguish the paper from the independent supplement.

### 28.5 CI

`gh run view 49084277877` and `gh run view 49084283189` (exit 0 each) both report **success** at the merged PR head `44b500d0e` ([push](https://github.com/derekblair/math-proofs/actions/runs/49084277877), [pull request](https://github.com/derekblair/math-proofs/actions/runs/49084283189)). The WIP pushes have separate CI. The following snapshot comes from `gh run list -b lane/math-verify-138-wip-20261210 -L6 --json databaseId,status,conclusion,headSha` at 20:20 UTC (exit 0).

| WIP commit | Lean Action CI | State at snapshot |
|---|---|---|
| `142fa8f07` | [49154321967](https://github.com/derekblair/math-proofs/actions/runs/49154321967) | in progress |
| `460b519c4` | [49155836285](https://github.com/derekblair/math-proofs/actions/runs/49155836285) | in progress |
| `4bff719c0` | [49156190193](https://github.com/derekblair/math-proofs/actions/runs/49156190193) | queued |
| `946be89a1` | [49156543164](https://github.com/derekblair/math-proofs/actions/runs/49156543164) | queued |
| `ee5e63994` | [49157068230](https://github.com/derekblair/math-proofs/actions/runs/49157068230) | queued |
| `4fc913057` | [49157737891](https://github.com/derekblair/math-proofs/actions/runs/49157737891) | queued |

The [branch run history](https://github.com/derekblair/math-proofs/actions?query=branch%3Alane%2Fmath-verify-138-wip-20261210) includes subsequent status changes and the receipt-only push. The local verification results above are independent of the GitHub queue.
