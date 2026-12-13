# PR #137: verification receipt

**Verdict: PASS (headline), after formalization (§15).** The title theorem of PR #137 (H1
and H2, §2) is now proved in Lean end to end, for the combinatorial form of its privacy and
recovery policy. One step stays outside Lean: the passage from perfect threshold sharing to
that combinatorial form. The paper names it as its modelling step (Proposition 2.6,
(i)⇔(ii)), as the formalization brief allows.

| Bar item | Result |
|---|---|
| A Lean statement of the headline: faithful, no weaker substitute | **Met.** `NestedThreshold.frontier` is H2. `frontier_63_6` is H1, with the PR's own table (§15.2, §15.3). |
| CI builds the new Lean | Yes. `lean/Mathproofs.lean` imports it (§15.1). CI is green (§15.8). |
| Fresh build on the pinned toolchain (Lean 4.35.0, Mathlib `56a00585`), empty output directory | 7 of 7 modules exit 0, with warnings as errors and no messages (§15.4) |
| No `sorry`, `admit`, `native_decide` or `axiom` declarations | None (§15.5) |
| `#print axioms` on the headline | Only `propext`, `Classical.choice` and `Quot.sound` (§15.6) |
| `leanchecker` replay | 7 of 7 exit 0 (§15.7) |
| Paper (`paper.tex` and `paper.pdf`) | Updated to the proved scope: 11 pages, sha256 `8bcd0104…` (§15.9) |

**History.** The first verification, by lane math-verify-137 at head `d88e0476`, recorded
**FAIL (headline)**. The PR's Lean files proved arithmetic components only, and the
combinatorial content of the theorem entered them as hypotheses. Sections 1–14 record that
verification as written: they describe head `d88e0476` and the paper as first made. Lane
math-formalize-137 then merged master into the branch and added the proof under
`lean/MathProofs/NestedThreshold/` (§15).

- Verification lane: math-verify-137, on bakkie, 2026-12-10.
- Formalization lane: math-formalize-137, on bakkie, 2026-12-10.
- PR: #137 in `derekblair/math-proofs`. Base `master`, **draft**, open.
- Branch: `brian/nested-threshold-site-frontier`.
- Verified head: **`d88e0476ca9efbd5d5374857aa9c737edc63cec8`**.
- Formalized head: **`4c6cec6c5084d208ccfa666e08257e365cd2876e`**. Only this receipt
  changes after it.
- At verification: merge base with `origin/master` `e49cbaf4d`. The branch had 34 commits,
  and master was 616 commits ahead. The formalization lane merged master in (§15.1).
- Size of the PR at verification: 40 files added, 2,721 lines, no deletions. All files are under
  `research/dossiers/nested-threshold-site-frontier/`, written `D/` below.

The verification lane added only this receipt and the preprint, and changed no proof
source. The formalization lane added the Lean proof, its scope document and a
`CONTENTS.md` entry, and updated the preprint. It changed no file of the PR's dossier
(§15.1).

## 1. What the pull request contains

| Group | Files |
|---|---|
| Title result | `D/FRONTIER.md`, `D/GENERIC.md`, `D/Frontier.lean`, `D/AllParityEnvelope.lean`, `D/check_frontier.py`, `D/generic_all_parity_check.py`, `D/SHA256SUMS` |
| Pooled-ramp extension | 25 documents `D/pooled-ramp/*.md`, plus `D/pooled-ramp/SiteRanks.lean`, `profiles.py`, `profiles.log` and `mixed_width_replay.py` |
| Witness reduction | `D/pooled-ramp/witness/TOPOLOGY_WITNESS.md`, `WitnessFloor.lean`, `checks.py` and `SHA256SUMS` |

There are four Lean files in all. None of them is under `lean/` or imported by
`lean/Mathproofs.lean`, so CI does not build them (§11).

## 2. Headline claims (exact)

The PR title is *Exact capsule and site frontier for four nested threshold domains*.
The headline is the dossier's first result (commit `d8b9c8a0b`, "Prove an exact site/capsule
frontier for nested threshold sharing").

**Model.** The model is passive, independent and nested-threshold:
- Four local threshold sharings with positive thresholds `k_i`, and an outer threshold
  of three of four.
- Local sharing randomness is independent across domains.
- Each site holds at most one local position per domain.
- A full-domain event affects only that domain, not colocated positions of other domains.
  A physical-site event affects every position at the site.
- **Privacy** against one fully disclosed domain plus `c` disclosed sites.
- **Recovery** after one domain outage plus `f` site outages.

**H1, `FRONTIER.md` (title result, c = 63, f = 6).** For physical site cap `U`, the exact
minimum number of capsule positions `M` is:

| U | Minimum M |
|---:|---:|
| 0–69 | infeasible |
| 70–75 | 217 |
| 76–80 | 216 |
| 81–91 | 456 − 3U |
| 92–151 | ⌈(456 − U)/2⌉ |
| ≥ 152 | 152 |

In the PR body's words: "130 sites need exactly 163 capsules; 152 is the unrestricted
minimum and requires 152 sites."

**H2, `GENERIC.md`.** Let `C = c + 1 ≥ 12` and `0 ≤ 2f ≤ C`. Write `B = 6C + 12f`,
`H₂ = 3C + 4f` and `M₀ = max(2C + (C mod 2) + 4f, ⌈(B−U)/2⌉, B − 3U)`. Then:
- `U < C+f` is infeasible.
- `C+f ≤ U < C+2f` has optimum `3C+1+4f`.
- `U ≥ C+2f` has optimum `min(H₂, M₀)`.

H1 is the case C = 64, f = 6.

**What the PR itself says about H1 and H2** (PR body): "Independently audited proof,
314,034 exact integer checks, and Lean kernel verification of the parity floor,
lower-envelope arithmetic, and rounding implication. The full set-system and sharing
semantics are paper proof, not end-to-end Lean." `FRONTIER.md` says: "The integer
occupancy and envelope arithmetic are kernel-checked in Frontier.lean (not the whole
graph-theoretic argument)."

**Secondary claims that cite a Lean file.**
- **R1, `pooled-ramp/RAMP.md`.** A joint linear "pooled local ramp" sharing places
  **160** capsules on the same 130 sites under the same policy. 160 is tight inside the
  stated two-signal rank-five ramp subclass, not among arbitrary schemes. The Lean
  component is `SiteRanks.lean`: the site-cut and rank-count implications.
- **R2, `pooled-ramp/witness/TOPOLOGY_WITNESS.md`.** For the same scheme, the passive
  reduction loss falls from 56.772 to 50.094 bits. The certified floor is
  λ = 667/21088616915084640. A near-tight barrier is proved for prechosen
  fixed-coordinate witnesses. The Lean component is `WitnessFloor.lean`: the minimum
  numerator 1,560,780 and where it is attained.

**The other 24 documents in `pooled-ramp/`** are written proofs with finite replays. Each
states that it has no Lean. They cover:
- active, Byzantine and compact-list envelopes;
- symmetric, asymmetric, wide-star, count-based and identity-aware outage frontiers;
- coupled, two-evaluation and dual codes;
- the many-domain coverage theorem;
- the scalar-linear impossibility;
- mixed-width bounds and the adaptive witness barrier.

Each document's own status line says "written proof" or "not Lean verified". None of
them can meet a Lean bar as written. This lane did not verify them; see §14.

## 3. Statement fidelity

In the Lean files, `c` is `GENERIC.md`'s `C`, the number of disclosures plus one.

| Claim | Lean declarations | What the Lean statement says | Gap to the claim | Fidelity |
|---|---|---|---|---|
| H1 | `PhysicalFrontier.envelope`, `PhysicalFrontier.occupancy` | `envelope`: for naturals `u m h` with `h ≤ 4`, if the five per-`h` bounds hold for the actual `h` (`h0`…`h4'`, e.g. `h = 0 → 76 ≤ u ∧ 152 ≤ m ∧ 456 ≤ 2m+u ∧ 456 ≤ m+3u`), then `70 ≤ u ∧ optimum u ≤ m`. `optimum` is the H1 table. `occupancy`: for `1 ≤ s ≤ 4`, `s ≤ C(s,2)+1`, `2s ≤ C(s,2)+3` and `3s ≤ C(s,2)+6`. | No Lean object represents a layout, a threshold sharing, privacy, recovery, or the number of high domains. The five case bounds, which are the whole combinatorial argument, are **hypotheses**. The constructions (the upper bound) are not in Lean at all. | **FAIL (headline).** Arithmetic component only. |
| H2 | `PhysicalAllParity.lower` (via `low_capped`, `one_high_compare`), `parity_floor`, `boundary_mix` | `lower`: for `1 ≤ c` and `2f ≤ c`, the five parametric case bounds imply `c+f ≤ u ∧ optimum c f u ≤ m`. `parity_floor`: six pair sums `≥ c` force the total to be at least `2c + c%2`. `boundary_mix`: the rounding identity `B+1 = 2m+u ∧ 5m ≤ 2B+3`. | Same as H1. The model, the five case derivations and the constructions are not formalized. | **FAIL (headline).** Arithmetic components only. |
| R1 | `RampSiteRanks.two_family_impossible`, `three_family_impossible`, `two_minimum_survivors_impossible`, `read_rank_ceiling`, `recover_rank_floor` | Finite-set union bounds (`Finset` cards) and `units t = min 2 (t−33)` rank arithmetic. | Not in Lean: the Moore-matrix sharing, the local rank lemma, exact privacy and recovery of the scheme, and the subclass lower bound `M ≥ 160`. | Component only |
| R2 | `WitnessFloor.lower`, `exact_at_11_33_34`, `critical_counts` | Over sorted `a ≤ b ≤ c` in `Fin 36` with `b+c ≤ 68` and `a+b+c ≤ 78`, a nonzero numerator is at least 1,560,780. Equality holds at (11,33,34). Two counts `≥ 34` with sum `≤ 68` are both 34. | Not in Lean: the reduction, the survival probabilities, the mixture, and the legality of the relaxed constraints. | Component only |
| 24 other documents | none | none | none | No Lean |

The Lean statements are true, and they match how the documents use them:
- `envelope`'s hypotheses are exactly the five case bounds of `FRONTIER.md`.
- `lower`'s hypotheses are exactly those of `GENERIC.md`.
- `boundary_mix` is the "kernel-checked as boundary_mix" step of `GENERIC.md`, case 2.
  Its hypothesis `small` is not needed by the `omega` proof, but it does hold where the
  lemma is applied (`U < B/5 + 1 ≤ 2C+4f`).
- `parity_floor` is the odd-`C` floor.

The PR is candid that the theorem is "not end-to-end Lean". By the brief's standard (the
Lean statements must express the headline, not a weaker substitute), the verdict is
**FAIL (headline)**. §14 lists what a full formalization would need.

## 4. Fresh build (pinned toolchain, empty output directory)

**Pin on the branch:**
- `lean/lean-toolchain`: `leanprover/lean4:v4.34.1`.
- `lean/lake-manifest.json`: Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- `RAMP.md` and `GENERIC.md` name the same pin.

**Binary:** `~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean`, which reports
"Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413…, Release)".

**Dependencies:** the prebuilt Mathlib `d13f23b7` package oleans in
`~/lean-cache/mathlib-d13f23b7/packages/*/.lake/build/lib/lean`. They were used read-only.
Mathlib was not rebuilt and nothing was installed.

The output directory `$OUT/olean` was **empty** before the build (0 files). Each file
was compiled from its own directory, one at a time, under a memory cap:

```sh
export LEAN_PATH=$(ls -d ~/lean-cache/mathlib-d13f23b7/packages/*/.lake/build/lib/lean | sort | paste -sd:):$OUT/olean
cd research/dossiers/nested-threshold-site-frontier/<dir>
systemd-run --user --scope --quiet -p MemoryMax=8G -p MemorySwapMax=0 \
  ~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean --root=. \
  -o $OUT/olean/<M>.olean -i $OUT/olean/<M>.ilean <M>.lean
```

`WitnessFloor` was compiled with `MemoryMax=16G`.

| File (`D/…`) | Exit | Wall time (s) | Max RSS (MiB) | Output |
|---|---:|---:|---:|---|
| `Frontier.lean` | 0 | 1.2 | 505 | 2 `#print axioms` lines, no warnings |
| `AllParityEnvelope.lean` | 0 | 0.4 | 529 | 3 `#print axioms` lines, no warnings |
| `pooled-ramp/SiteRanks.lean` | 0 | 2.8 | 1588 | 5 `#print axioms` lines, no warnings |
| `pooled-ramp/witness/WitnessFloor.lean` | 0 | 5.8 | 2833 | 3 `#print axioms` lines, no warnings |

Every log consists only of its `#print axioms` lines, reproduced in §6, followed by the
wrapper's line `EXIT 0 SECS … MAXRSS_MB …`.

**Supplementary build on master's pin.** All four files were also built on Lean 4.35.0
(commit `eb6cafb7…`) with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, into a
second empty output directory. All four exit 0, with no warnings or errors. The same 13
axiom lines are printed. The files therefore keep compiling after a merge into master.

## 5. Forbidden-token scan

```sh
F="Frontier.lean AllParityEnvelope.lean pooled-ramp/SiteRanks.lean pooled-ramp/witness/WitnessFloor.lean"
grep -nwE "sorry|admit|native_decide|axiom|implemented_by|extern|unsafe|opaque|elab|macro|syntax|run_cmd|initialize" $F | grep -v "#print axioms"
```

The output is empty. The `set_option` uses are both in `WitnessFloor.lean`:
- line 15: `set_option maxHeartbeats 0 in`;
- line 16: `set_option maxRecDepth 100000 in`.

Both are scoped to `WitnessFloor.lower`, and neither weakens the kernel check. There is
no `debug.skipKernelTC`. The only automation is `omega`, `decide` and `decide +kernel`,
which is kernel reduction, not `native_decide`.

The PR's own manifests verify: `sha256sum -c D/SHA256SUMS` passes 6 of 6, and
`D/pooled-ramp/witness/SHA256SUMS` passes 3 of 3.

## 6. `#print axioms` (verbatim, from the fresh build)

```text
'PhysicalFrontier.envelope' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysicalFrontier.occupancy' depends on axioms: [propext, Quot.sound]
'PhysicalAllParity.parity_floor' depends on axioms: [propext, Quot.sound]
'PhysicalAllParity.lower' depends on axioms: [propext, Quot.sound]
'PhysicalAllParity.boundary_mix' depends on axioms: [propext, Classical.choice, Quot.sound]
'RampSiteRanks.two_family_impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
'RampSiteRanks.three_family_impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
'RampSiteRanks.two_minimum_survivors_impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
'RampSiteRanks.read_rank_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
'RampSiteRanks.recover_rank_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'WitnessFloor.lower' does not depend on any axioms
'WitnessFloor.exact_at_11_33_34' does not depend on any axioms
'WitnessFloor.critical_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`low_capped` and `one_high_compare` have no `#print axioms` line of their own. They are
used by `lower`, so their axioms are included in its line. There is no theorem for the
headline itself whose axioms could be printed (§3).

## 7. `leanchecker` replay

`leanchecker` comes from the same 4.34.1 toolchain, with the same `LEAN_PATH`, under
`MemoryMax=12G`. It was run once per module:
- with `--fresh` for the two files that import only `Init.Omega`;
- without it for the two that import Mathlib.

| Module | Mode | Exit | Wall time (s) | Max RSS (MiB) | Output |
|---|---|---:|---:|---:|---|
| `Frontier` | `--fresh` | 0 | 35.1 | 520 | none |
| `AllParityEnvelope` | `--fresh` | 0 | 36.6 | 521 | none |
| `SiteRanks` | no `--fresh` | 0 | 1.0 | 1304 | none |
| `WitnessFloor` | no `--fresh` | 0 | 6.3 | 2601 | none |

## 8. The PR's non-Lean replays

Each was run in place at `d88e0476` with Python 3.14.10 and `python3 -B`.

| Script | Exit | Time (s) | Output (tail) |
|---|---:|---:|---|
| `D/check_frontier.py` | 0 | 0.0 | Asserts hold for every `u ≤ 200`. Prints, for example, `130 163 ([35, 35, 35, 34], [41, 41, 41, 40], 130)` and `152 152 ([32, 32, 32, 32], [38, 38, 38, 38], 152)`. |
| `D/generic_all_parity_check.py` | 0 | 2.3 | `314034 exact occupancy constructions` |
| `D/pooled-ramp/profiles.py` | 0 | 0.0 | `7707 privacy cut profiles, 67 outage profiles`, identical to the committed `profiles.log` |
| `D/pooled-ramp/witness/checks.py` | 0 | 0.1 | `A min 667/891236742240 (11, 33, 34) 7696 critical 11`. It also prints `new bits 50.0936985603594 gain 6.678333312430468`. |
| `D/pooled-ramp/mixed_width_replay.py` | 0 | 0.4 | `verified full row span under 120 GF257 exposure complements; widths 299` |

These scripts check the PR's constructions. They are not independent of the PR's
reasoning: they encode its constructions and its reduced conditions. §9 gives the
independent check.

## 9. Independent exact-model check (this lane)

To check H1 and H2 without the PR's case analysis, this lane wrote an integer program for
the combinatorial model itself (Appendix A). It uses `lp_solve` 5.5.2.14, which was
already on the machine; nothing was installed.

**Variables.**
- One count `w_T` per nonempty site type `T ⊆ {1,2,3,4}`: 15 types.
- Thresholds `k_i`.
- The site cap is `Σ w_T ≤ U`, and the objective is to minimize `M = Σ|T| w_T`.

**Constraints.**
- Availability: `n_i ≥ k_i + f`.
- Privacy, for every pair: `k_i + k_j − min(s_ij, k_i, k_j) ≥ C`.

These are the two conditions to which the security and recovery definitions reduce
(paper, Proposition 2.4, re-derived by this lane).

**Solving.** Each `(C,f,U)` is solved as five programs, one for each number `h` of high
domains:
- A high domain has `k_i = C`. This loses nothing, because a larger `k_i` only tightens
  availability and leaves privacy unaffected.
- The low thresholds are sorted, by symmetry.
- For two low domains, privacy is linear: `s_ij ≤ k_i + k_j − C`.

**Exact re-check.** Every optimal layout the solver returns is re-checked exactly in
Python against the **min-form** conditions. Attainment is therefore exactly verified for
every instance, without trusting the solver. Only the lower-bound half rests on
`lp_solve`'s floating-point branch-and-bound.

| Run | Instances `(C,f,U)` | Agree | Mismatches |
|---|---:|---:|---:|
| H1: C = 64, f = 6, every U = 0…220 | 221 | 221 | 0 |
| H2: C = 12…40, 50, 63, 64, 65, 100; every f with 0 ≤ 2f ≤ C; U = C+f−2 … 2C+4f+4 | 45,936 | 45,936 | 0 |
| Outside H2's hypothesis: C = 2…11, same f and U ranges | 790 | 790 | 0 |

**H1 detail.** U = 0…69 is infeasible. At U = 70…75 the optimum uses three high domains.
At 76…79 it uses two. From 80 on it uses none; at U = 80 the two-high and all-low layouts
tie at 216. These are exactly the regimes of `FRONTIER.md`. The whole sweep took about one
minute on 8 processes.

The out-of-hypothesis rows suggest that `GENERIC.md`'s `C ≥ 12` is needed only by its
construction argument. §10 shows that argument actually needs only `C ≥ 8`. This is not
claimed anywhere.

## 10. First-hand review of the written proof (H1, H2)

All steps were re-derived:

- **Model reduction.** Privacy holds if and only if, for every pair `i < j`,
  `k_i + k_j − min(s_ij,k_i,k_j) ≥ C`. That expression is the least number of sites
  covering both thresholds. Recovery holds if and only if `n_i ≥ k_i + f`.
  - Sufficiency uses perfect local schemes with independent randomness and the fact that
    any two outer shares are independent of the secret.
  - Necessity picks the other domain to disclose or take down.
  - The domain-only and site event semantics are as stated.
- **High and low domains.** A domain with `k_i ≥ C` makes every pair containing it
  private. For two low domains, privacy is equivalent to `s_ij ≤ k_i + k_j − C`, which
  forces `k_i + k_j ≥ C`.
- **Occupancy.** For a site of multiplicity `1 ≤ a ≤ 4`, `C(a,2)` is at least `a−1`,
  `2a−3` and `3a−6`. Summed over the sites used, this gives `O ≥ M−U`, `O ≥ 2M−3U` and
  `O ≥ 3M−6U`.
- **The five cases.** For `h = 0, …, 4` high domains the derived bounds are those of
  `FRONTIER.md` and `GENERIC.md`:

  | h | Bounds |
  |---|---|
  | 0 | `U ≥ C+2f`, `M ≥ 2C+(C mod 2)+4f`, `2M+U ≥ B`, `M+3U ≥ B` |
  | 1 | `U ≥ C+2f`, `2M ≥ 5C+8f`, `M+U ≥ 4C+7f` |
  | 2 | `U ≥ C+2f`, `M ≥ 3C+4f` |
  | 3 | `U ≥ C+f`, `M ≥ 3C+4f+1` |
  | 4 | `U ≥ C+f`, `M ≥ 4C+4f` |

  The `h = 1` comparison with `min(H₂, M₀)` is correct, including the split at
  `U ≤ 2C+2f`, which uses `2f ≤ C`.
- **Constructions.** All of them check out:
  - the three-high and two-high layouts;
  - the triple-site layout when `M₀ = B−3U`;
  - the pair-and-singleton layout when `M₀` is the pair or floor bound;
  - the one-triple rounding repair.

  In the repair, `5M₀ > 2B` cannot happen at the floor when `C ≥ 3`. `boundary_mix` then
  gives `U = B−2M₀+1` and `ℓ = 5M₀−2B ∈ {1,2,3}`. The pair counts inside the repaired
  triple are at least `2A−C ≥ 1`, because `20A+15 ≥ 5K > 12C` and `C ≥ 8`.
  `GENERIC.md` says "2floor(K/4) ≥ C+1 … for C ≥ 12", which is correct but stronger than
  needed.
- **Instance arithmetic.** The specialization to C = 64, f = 6 reproduces the H1 table at
  every boundary: 69/70, 75/76, 80/81, 91/92 and 151/152.

No error was found in `FRONTIER.md` or `GENERIC.md`. The PR body's claims of an
"independently audited proof", and RAMP's "independent paper review", have no audit
artifact in the PR. This lane could not verify them, and its own check above takes their
place for H1 and H2 only.

## 11. CI, pins and merge

- **CI.** It is green on `d88e0476`. Run 46953913203 (push) and run 46953929598
  (pull_request) both succeeded on 2026-12-02. However,
  `.github/workflows/lean_action_ci.yml` builds only the `lean/` package
  (`lake-package-directory: lean`). The PR's four Lean files live under
  `research/dossiers/…`, outside that package, so **CI never compiled them**. The green
  check says nothing about these files. §4 is the only build evidence.
- **Pins.** The branch pins Lean v4.34.1 and Mathlib `d13f23b7`. Master pins v4.35.0 and
  `56a00585`. The files compile under both (§4).
- **Merge.** `git merge-tree --write-tree origin/master d88e0476` reports no conflicts.
  The dossier path does not exist on master.

## 12. Paper

**Location.**
[`preprints/nested-threshold-site-frontier-December-10-2026/`](preprints/nested-threshold-site-frontier-December-10-2026/),
containing `paper.tex`, `paper.pdf` and `README.md`. This is a new folder in the existing
`preprints/<slug>/` layout. There is no new top-level structure.

**Title.** *Exact capsule and site frontier for four nested threshold domains* (draft,
10 December 2026).

**Contents.**
- The model (Definitions 2.1–2.2).
- The reduction to the counting conditions (Proposition 2.5).
- Theorem 3.1 (`C ≥ 12`, `2f ≤ C`), which is H2.
- Corollary 3.2, which is the H1 table, and Example 3.3 (`U = 130`).
- A complete proof: the lower bound in Lemmas 4.1–4.3, and the constructions in §5,
  including the rounding repair.
- A verification record (§6): what is Lean-checked, what is replayed, the
  integer-programming cross-check, and what is not machine-checked.
- The out-of-scope pooled-ramp material (§7), and scope and limitations (§8).

**Scope statements.**
- The status table on page 2 and §6.1 state explicitly that the theorem is **not**
  Lean-verified end to end. The Lean statements take the counting inequalities as
  hypotheses.
- Remark 5.1 records that the argument needs only `C ≥ 8`, and that the integer programs
  agree for `2 ≤ C ≤ 11`. It does not claim the theorem below `C = 12`.

**Build.** Tectonic 0.17.0
(`~/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic`),
offline, with its cached bundle. No TeX installation was used or changed.

```sh
cd preprints/nested-threshold-site-frontier-December-10-2026
SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --keep-logs --outdir <scratch> paper.tex
```

It exits 0, and two builds are **byte-identical**. `SOURCE_DATE_EPOCH` is
2026-12-10T00:00:00Z.

**Log.**
- 0 overfull boxes, 0 undefined references, 0 missing characters, 0 hyperref warnings.
- 1 underfull line (badness 1005), in the intro paragraph that contains the long branch
  name.

**PDF.**
- 9 pages, US letter, PDF 1.5, 98,985 bytes, not encrypted.
- `pdffonts`: 17 fonts, all embedded (Latin Modern, Type 1C).
- The source is ASCII only: `LC_ALL=C grep -P '[^\x00-\x7F]' paper.tex` is empty.

**Visual check.**
- All 9 pages were rendered with `pdftoppm -r 70` and inspected one by one. There is no
  clipping, overlap, missing glyph or blank page, and the tables, displayed formulas and
  proof boxes are intact.
- The inspected build differs from the committed one only in its `SOURCE_DATE_EPOCH`
  metadata. Their `pdftotext` output is identical, and all 9 rendered pages are
  byte-identical.

**Digests (sha256).**

```text
34529ae16a5b5acce4f1d7eb3919f9a5d935702327d73d589e32c308f4c17689  paper.pdf
26f7808990b1c99783dace31dd9b786cf41b0c82f20f592bfdf170b8835346f7  paper.tex
82179fad328aec913dd4f6938413dce7ae71f48ee8fc56aacbf3a07a84ea3005  README.md
```

## 13. Files at the verified head (sha256)

These are all 40 files the PR adds, relative to `D/ = research/dossiers/nested-threshold-site-frontier/`:

```text
6b96f7e90fc04e09fb05373a4afc0a67e7a52ebf6bb1e362c5a54000ead8562c  AllParityEnvelope.lean
f4419bd1bbb6d405f3675a688203e92382e846eb5e4d6256da54eccf7809e804  FRONTIER.md
22e5a1e0afe709b7210ab4fa4cdbd72262251fed8ccf14c439db80ced7883221  Frontier.lean
34cd9a86a6c5f422b15bf4448037aafcd8f2945d956824f3d80791b77ab4e5d3  GENERIC.md
80acc64ae64f9a239b082b92b160b2255c7b2f8b98fdd1d3dba0bab627465caa  SHA256SUMS
d457e591328d3067d6a7ec5a0a4f6997d11c57248093b9adb4c3dc0d426c0485  check_frontier.py
623ab8f9a20f91c8f1b6af368134f1ce0dc8f8d2db226443c805f1b2fe77c0ef  generic_all_parity_check.py
925176ee447f4cc64d7aacd361d113e2a28fa7e9b243176f3eaaa5f8e105dcf5  pooled-ramp/ACTIVE-ENVELOPE.md
bff0aa17080b485ac202ee86fca5c5326b9e328ded1e4318df57286f4855c612  pooled-ramp/ADAPTIVE-WITNESS-LOSS-BARRIER.md
4c4b026df03fd06c0b31f81b5a2b44025d5cb370c77d17222513201699e98b5a  pooled-ramp/ASYMMETRIC-OUTAGE-FRONTIER.md
2330d6236c0d97b21dfb42a8adb1b3c8d742a056237afc4d2e3bb8e8e3d267af  pooled-ramp/BYZANTINE-ENVELOPE.md
1fec4a38ede72e5782b45d3126cec0bdb015958c72c4118bfc9dad466765e6cd  pooled-ramp/COMPACT-LIST-ENVELOPE.md
ef758a5e3ab8ad435297a4eb1ec2d0a24b62c2326870756e95469c4e549ac99c  pooled-ramp/COMPLETE-COUNT-BASED-FRONTIER.md
df5ccaf1256a7f14771e086c8a6d7368f824bf54e210cdf165e269fd05108145  pooled-ramp/COUPLED-POLYNOMIAL-RECOVERY.md
f0bf365a1c9fff4b656270b2bdea29a4d3cfb69b6a540ce3246d8c4b04cd8ccb  pooled-ramp/DUAL-PRIVACY-OUTAGE-PROFILES.md
22e1783184673286760d8ecf7882061c3630264d2c4c37a9b5abf0a5167edd42  pooled-ramp/DUAL-SCALAR-BYZANTINE-DECODER.md
9db56063fd5b60043d38d6c07d574cf9f70944252320448d41fd7e3e09a994e8  pooled-ramp/EXACT-GENERIC-INTERPOLATION-CRITERION.md
73eefb5ab6e3d1ed83afa45eb9ec312464cc99baae67ad44165e0d3505599f0c  pooled-ramp/EXACT-MANY-DOMAIN-SITE-FRONTIER.md
e0f6732180661ae68d95ade940aa3ec37c01b8f3360c4f8065fe5cb28150f53d  pooled-ramp/EXACT-MIXED-FAULTS-AND-ALGEBRAIC-DECODER.md
a3377a45a962e020b3bb071411d7a713b8d2fa61c5b98a8f927eb93cd3f5d4bc  pooled-ramp/IDENTITY-AWARE-OUTAGE-FRONTIER.md
b35bf8a3db36c20f4c8bd668d0efeedf646f91d442c407d45d3985e1acf4281a  pooled-ramp/JOINT-IDENTITY-AWARE-FRONTIER.md
4b4d2bca43a5abb398df04519490dceba9c3867177c6890eb1d821748e5a8673  pooled-ramp/MANY-DOMAIN-COVERAGE-AND-COMPOUND-CODE.md
33c5bd465c9a8775ad0bc7ebb5d2097ea0b83dedde135b1d847ec6c89d890eda  pooled-ramp/MIXED-WIDTH-BOUNDS.md
f229ce89e3c8473c7a1cb35a2cb63ae3e6463163c81d5fd943f584f707c4a309  pooled-ramp/ONE-SYMBOL-LAYER-RIGIDITY.md
299f3f6fc1c59c67ef6f5ef4d7d3abf7630d857310e721dcf4efaa9e97e44ee0  pooled-ramp/RAMP.md
357b6aac67527965763daadc109bb2637fc296579aaf9fc2cb99cdee8e6eb354  pooled-ramp/RATE-INDEPENDENT-OF-DOMAIN-COUNT.md
44a04475fccaeb9bd4df37400335e48d1a17c82e011aeb1dfd615274f677a2b9  pooled-ramp/SCALAR-LINEAR-IMPOSSIBILITY.md
10935b96f29473b96907f93becbff6997a386573437e37ca5c6c14b8c6ec840f  pooled-ramp/SHARED-CODE-FOR-ALL-OUTAGE-MODES.md
de85d6440b413503d6839c2d93c1e7d130302d00c559061561145b0483b2e621  pooled-ramp/SYMMETRIC-OUTAGE-FRONTIER.md
6e4048a53fcbd1b8cb22c2a8620569bbcb7a75f47194c9f6ebe20557e866adef  pooled-ramp/SiteRanks.lean
bc27d137d19a168e6a834bc3bbb114d70f35844523de57fc02648476b5bfb435  pooled-ramp/TWO-EVALUATION-COUPLED-FRONTIER.md
8447f75e0b3d989ac393973c57be76abc70e017befe916efd64d9276250db7fe  pooled-ramp/TWO-SYMBOL-LAYERED-DUAL.md
5f75fd9204b9a3517fb2d3fba9edf28d4ff5b4b91657cb2ab8a38460262f539e  pooled-ramp/WIDE-STAR-OUTAGE-FRONTIER.md
971de8e0bc505c90d5e25e30bc53888c4de3f9410838a5541ed97f2f44dcc15a  pooled-ramp/mixed_width_replay.py
ae3dc6f69e5162274669d038c79af694c6d302d33c7a2c860167719b78292377  pooled-ramp/profiles.log
04a56d23810ecea62b8fb33d86eda467d071ff78450baa679ea6bc1cf97a6ce7  pooled-ramp/profiles.py
51f694abe758e7c70b0a72d6843f0f191135a259b7208760f1ce98649e67c553  pooled-ramp/witness/SHA256SUMS
2951f847c309dd78871d7e772fd64f3f8d2360a66912f7954c93e39abbdd3acf  pooled-ramp/witness/TOPOLOGY_WITNESS.md
0ed8089188a0c653035cfc24c44522db150ee1db0967cdcb4aa40f8fc1febcbc  pooled-ramp/witness/WitnessFloor.lean
1d72174a95c9ec35d2285b115343d24c8a30abb6cd300553df17df1ab345a183  pooled-ramp/witness/checks.py
```

## 14. Observations for the coordinator

1. **What a passing Lean proof needs.** The headline is finite combinatorics over four
   domains and 15 site types, and its arithmetic is all `omega`-friendly. A faithful
   formalization would:
   1. define a layout as thresholds `k : Fin 4 → ℕ` and site counts
      `w : Finset (Fin 4) → ℕ`, with `n_i`, `s_ij` and the site count;
   2. state admissibility as the two min-form conditions of §9;
   3. prove that every admissible layout with at most `U` sites has `M ≥ Opt(U)`, and
      that a layout attaining `Opt(U)` exists, for all `C ≥ 12` and `2f ≤ C`. The PR's
      `lower`, `occupancy`, `parity_floor` and `boundary_mix` would be reused.

   The remaining step, from the secret-sharing semantics to the two conditions (paper,
   Proposition 2.4), could be formalized separately, or stated in the paper as the
   modelling step. A formalize lane could do this; it is of the same size as the PR #291
   work or smaller.
2. **CI does not build dossier Lean files.** This holds for all four files here, as it did
   for PR #291's unimported modules. A green check on this PR is not evidence for them.
3. **Pooled-ramp results are not verified.** R1, R2 and the other 24 documents are
   unverified by this lane, apart from the replays in §4–§8. Their Lean files are
   components only. RAMP's 160-position scheme is a different, joint linear sharing class.
   It does not contradict H1, which concerns nested independent threshold sharing only.
4. **Audit claims.** The PR body and RAMP.md mention an independent audit or review, but
   the PR contains no audit record.
5. **`CONTENTS.md` is not updated.** The brief limits this lane to VERIFY and paper
   artifacts, so it was left alone. The branch's `CONTENTS.md` predates many master
   changes in any case.
6. **The branch is 616 commits behind master** but merges without conflicts (§11).

## 15. Formalization of the headline (lane math-formalize-137)

Lane math-formalize-137, on bakkie, 2026-12-10, carried out §14.1. The headline (H1 and H2)
is now a Lean theorem about layouts on actual sites, with privacy and recovery as access
conditions. The only step outside Lean is the modelling step from perfect threshold sharing
to those access conditions (§15.3).

### 15.1 What was added

**Merge.** `origin/master` (`197cc5db3`) was merged into the branch with no conflicts. The
merge commit is `70384aa07`, with parents `6b850fa7b` and `197cc5db3`, and its tree equals
the output of `git merge-tree --write-tree`. The branch now pins master's Lean v4.35.0 and
Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. CI was green on the merge before any
Lean was added: run 48551765036 (push) and run 48551764932 (pull_request).

**Commits** (fast-forward pushes to the PR branch):

| Commit | Content |
|---|---|
| `7f2e023b5` | Modules `Envelope`, `Layout`, `Lower`, `Constructions` and `Main`, and the import in `lean/Mathproofs.lean` |
| `be4bdcca5` | Module `Placement`; the headline restated for placements on actual sites |
| `5c0fc7cd6` | Scope document, `CONTENTS.md` entry, and `frontier_of_two_le` |
| `7aa0781d1` | Preprint (`paper.tex`, `paper.pdf`, `README.md`) updated to the proved scope |
| `4c6cec6c5` | Preprint §6.1: the axioms of each named theorem stated exactly |

**Files.** All new Lean is in the `lean/` package, in the existing
`lean/MathProofs/<Topic>/` layout, and there is no new top-level structure:

| Module (`lean/MathProofs/…`) | Lines | Content |
|---|---:|---|
| `NestedThreshold/Envelope.lean` | 104 | The dossier's eight declarations `low`, `optimum`, `low_capped`, `one_high_compare`, `lower`, `boundary_mix`, `parity_floor` (from `AllParityEnvelope.lean`) and `occupancy` (from `Frontier.lean`), in namespace `NestedThreshold`. With comments ignored, all eight statements and proofs are identical to the dossier's. |
| `NestedThreshold/Layout.lean` | 226 | `Layout` (thresholds `k`, counts `w T`), `n`, `s`, `sites`, `capsules` and `Admissible`; the counts written out over the 16 site types; `occupancy_sum` |
| `NestedThreshold/Placement.lean` | 242 | `Placement`, `Reads`, `Private`, `Recoverable`, `Valid`; `pair_iff` (the covering lemma), `valid_iff`; `Placement.layout` and `Layout.placement`, with `layout_admissible` and `placement_layout` |
| `NestedThreshold/Lower.lean` | 208 | `low_pair`, `case_zero` … `case_four`, `Layout.lower_bound` |
| `NestedThreshold/Constructions.lean` | 257 | `Plan`, `Plan.admissible`, `threeHigh`, `twoHigh`, `split4`, `tripleLayout`, `pairLayout` (with the rounding repair), their `_spec` lemmas, and `attain` |
| `NestedThreshold/Main.lean` | 147 | `feasible`, `layout_frontier`, `placements`, `placements_eq`, `Placement.lower_bound`, `frontier_of_two_le`, `frontier`, `table`, `optimum_64_6`, `frontier_63_6`, `frontier_63_6_at_130`, `table_le_capsules`, `unrestricted_63_6`, `unrestricted_63_6_sites` |
| `NestedThreshold.lean` | 22 | The umbrella module, which imports `Main` |

- `lean/Mathproofs.lean` gains a comment line and `import MathProofs.NestedThreshold`, so
  the default `lake build` target builds the modules.
- The new scope document is
  [`lean/docs/nested-threshold-site-frontier.md`](lean/docs/nested-threshold-site-frontier.md).
- `CONTENTS.md` gains a **[PROVED]** bullet under "Additional preprints", and the preprint
  is named in its header line.
- No file of the PR's dossier changed: `git diff 6b850fa7b..HEAD --
  research/dossiers/nested-threshold-site-frontier/` is empty, and
  `sha256sum -c SHA256SUMS` there still passes. The dossier's Lean files stay outside
  the package; `Envelope.lean` is their built copy.

### 15.2 The headline statements (verbatim)

`#check` output, from the fresh build of §15.4:

```text
@frontier : ∀ {c f U : ℕ},
  11 ≤ c →
    2 * f ≤ c + 1 →
      (U < c + 1 + f → placements c f U = ∅) ∧ (c + 1 + f ≤ U → IsLeast (placements c f U) (optimum (c + 1) f U))
frontier_63_6 : ∀ (U : ℕ), (U < 70 → placements 63 6 U = ∅) ∧ (70 ≤ U → IsLeast (placements 63 6 U) (table U))
frontier_63_6_at_130 : IsLeast (placements 63 6 130) 163
unrestricted_63_6 : IsLeast {M | ∃ S x x_1 A, A.Valid 63 6 ∧ A.capsules = M} 152
@unrestricted_63_6_sites : ∀ {S : Type u_1} [inst : Fintype S] [inst_1 : DecidableEq S] (A : Placement S),
  A.Valid 63 6 → A.capsules ≤ 152 → 152 ≤ Fintype.card S
@Placement.valid_iff : ∀ {S : Type u_1} [inst : Fintype S] [inst_1 : DecidableEq S] (A : Placement S) {c f : ℕ},
  A.Valid c f ↔
    (∀ (i : Fin 4), 0 < A.k i) ∧
      (∀ (i : Fin 4), A.k i + f ≤ (A.P i).card) ∧
        ∀ (i j : Fin 4), i ≠ j → c + 1 ≤ A.k i + A.k j - min (A.P i ∩ A.P j).card (min (A.k i) (A.k j))
```

The definitions they use, as `#print` shows them:

```text
def NestedThreshold.Placement.Reads … := fun {S} [DecidableEq S] A X i => A.k i ≤ (X ∩ A.P i).card
def NestedThreshold.Placement.Private … := fun {S} [DecidableEq S] A c =>
  ∀ (d : Fin 4) (X : Finset S), X.card ≤ c → ∀ (i j : Fin 4), i ≠ j → i ≠ d → j ≠ d → ¬(A.Reads X i ∧ A.Reads X j)
def NestedThreshold.Placement.Recoverable … := fun {S} [Fintype S] [DecidableEq S] A f =>
  ∀ (d : Fin 4) (F : Finset S), F.card ≤ f → ∀ (i : Fin 4), i ≠ d → A.Reads (Finset.univ \ F) i
def NestedThreshold.Placement.Valid … := fun {S} [Fintype S] [DecidableEq S] A c f =>
  (∀ (i : Fin 4), 0 < A.k i) ∧ A.Private c ∧ A.Recoverable f
def NestedThreshold.Placement.capsules … := fun {S} A => ∑ i, (A.P i).card
def NestedThreshold.optimum : ℕ → ℕ → ℕ → ℕ :=
fun c f u => if u < c + 2 * f then 3 * c + 1 + 4 * f else min (3 * c + 4 * f) (low c f u)
def NestedThreshold.low : ℕ → ℕ → ℕ → ℕ :=
fun c f u => max (2 * c + c % 2 + 4 * f) (max ((6 * c + 12 * f + 1 - u) / 2) (6 * c + 12 * f - 3 * u))
def NestedThreshold.table : ℕ → ℕ :=
fun u =>
  if u < 76 then 217 else if u ≤ 80 then 216 else if u ≤ 91 then 456 - 3 * u else if u ≤ 151 then (457 - u) / 2 else 152
```

`Placement S` is a structure with fields `k : Fin 4 → ℕ` and `P : Fin 4 → Finset S`. The
pretty-printer hides the binder types of `placements` and `unrestricted_63_6`. In the source
they are:

```lean
def placements (c f U : ℕ) : Set ℕ :=
  {M | ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (A : Placement S),
    A.Valid c f ∧ Fintype.card S ≤ U ∧ A.capsules = M}
```

### 15.3 Statement fidelity

| Claim (§2) | Lean | Gap to the claim | Fidelity |
|---|---|---|---|
| H2 (`GENERIC.md`) | `frontier`. Here `c ≥ 11` is `C = c + 1 ≥ 12`, and `2f ≤ c + 1` is `2f ≤ C`. Fewer than `C + f` sites are infeasible; for `U ≥ C + f` the least count is `optimum C f U`, which is the dossier's own function and equals `Opt(U)` there. | Only the modelling step (below) | **PASS** |
| H1 (`FRONTIER.md`) | `frontier_63_6`, with `c = 63` (`C = 64`) and `f = 6`. Fewer than 70 sites are infeasible; from 70 on, the least count is `table U`. `table` is the dossier's `PhysicalFrontier.optimum` verbatim, apart from writing `ℕ` for `Nat`. | Only the modelling step | **PASS** |
| PR body: "130 sites need exactly 163 capsules" | `frontier_63_6_at_130` | Only the modelling step | **PASS** |
| PR body: "152 is the unrestricted minimum and requires 152 sites" | `unrestricted_63_6`: 152 is the least count over all site budgets. `unrestricted_63_6_sites`: at most 152 capsules force at least 152 sites, on any finite site type in any universe. | Only the modelling step | **PASS** |
| R1, R2, and the 24 other documents | none | Not formalized | Out of scope, as in §3 |

**The plan of §14.1, item by item.**
1. `Layout` has thresholds `k : Fin 4 → ℕ` and site counts `w : Finset (Fin 4) → ℕ`, with
   `n`, `s`, `sites` and `capsules`.
2. `Layout.Admissible C f` is positive thresholds plus the two min-form conditions of §9:
   `k i + f ≤ n i`, and `C ≤ k i + k j − min (s i j) (min (k i) (k j))` for `i ≠ j`.
3. `layout_frontier` proves, for all `C ≥ 3` and `2f ≤ C`, that no admissible layout has
   fewer than `C + f` sites. For `U ≥ C + f`, `optimum C f U` is the least capsule count
   of an admissible layout with at most `U` sites. `IsLeast` gives both halves, the
   lower bound and a layout attaining it. The lower bound uses the PR's `lower`,
   `occupancy` and `parity_floor`, and the constructions use `boundary_mix`, all from
   `Envelope`.

The placement theorems go one step further than §14.1 asked. `Placement.valid_iff` and
`Placement.layout_admissible` prove that the two min-form conditions are exactly privacy
and recovery on actual sites, so the theorem no longer takes them as given.

How the Lean statements match the model of §2:
- **Sites and positions.** The sites form an arbitrary finite type `S`, and domain `i`'s
  positions are a set `P i` of sites. So each site holds at most one position per domain.
- **Events.** A disclosed or failed domain `d` is quantified separately from the disclosed
  sites `X` or failed sites `F`. Its event therefore touches only its own share. A site
  event touches every position on the site, because `Reads` uses `X ∩ P i` for every
  domain `i`.
- **Privacy** against one fully disclosed domain plus `c` disclosed sites, with outer
  threshold three of four, is `Private c`: no `c` sites read two domains other than `d`.
- **Recovery** after one domain outage plus `f` site outages is `Recoverable f`: the
  surviving sites read every domain other than `d`.
- **Positive thresholds** are part of `Valid`, as in §2.
- **Both halves of "exact minimum".** `IsLeast` asserts that a valid placement on at most
  `U` sites attains the count, and that every valid placement on at most `U` sites has at
  least that count.
- **Sites storing nothing.** Lean allows them. They change neither condition and only
  count against `U`. So the least count is the same as for the paper's layouts, which
  exclude them, and the infeasibility statement is, if anything, stronger.

**The modelling step.** The paper's policy (Definition 2.2) is distributional. Privacy
asks that the view be independent of the secret, and recovery asks that the surviving
positions determine it. `Private` and `Recoverable` are its access-structure form
(Definition 2.5). The equivalence of the two is Proposition 2.6, (i)⇔(ii). It uses
perfectness of the local and outer schemes and independence of their randomness, which the
Lean model does not represent. It is a written proof, re-checked line by line in §10. The
paper names it as the modelling step in its abstract, Table 1, §2, §6.4 and §8, and so do
the preprint README and the scope document. The rest of Proposition 2.6, (ii)⇔(iii), is
`Placement.valid_iff`, and its covering Lemma 2.4 is `Placement.pair_iff`. (§9 and §14.1
cite this proposition as "Proposition 2.4". It was Proposition 2.5 in the paper as first
made, and it is Proposition 2.6 now.)

**Beyond the PR.** `frontier_of_two_le` proves the same theorem for every `C ≥ 3`, and
`layout_frontier` proves it for layouts. The paper's Remark 5.1 now says so. Its rounding
repair argument was updated to match: `5A = 3C + f − ℓ` gives positive pair counts inside
the repaired triple for every `C ≥ 3`. §10 had recorded `C ≥ 8` for the earlier argument.
`C = 2` is not covered, though the integer programs of §9 agree with the formula there.

### 15.4 Fresh build (pinned toolchain, empty output directory)

- Toolchain: `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit
  eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`.
- Mathlib: `56a005855ea17e0b0958f73ec801ae140b0a1679`, the `lean/lake-manifest.json` pin,
  from its prebuilt package cache on bakkie.
- Each module was compiled in dependency order into a new, empty output directory with
  `lean -DwarningAsError=true --root=. -o <out>/….olean -i <out>/….ilean <file>`, run from
  `lean/`. `LEAN_PATH` was the Mathlib package builds plus that directory, and each process
  was capped at 16 GB with `systemd-run --user --scope -p MemoryMax=16G
  -p MemorySwapMax=0`. One module was built at a time.

The Lean sources are those of `4c6cec6c5`; no Lean file changed after `7aa0781d1`.

| Module | Exit | Time | Peak RSS | Messages |
|---|---:|---:|---:|---|
| `MathProofs.NestedThreshold.Envelope` | 0 | 0.4 s | 518 MiB | none |
| `MathProofs.NestedThreshold.Layout` | 0 | 2.0 s | 1,894 MiB | none |
| `MathProofs.NestedThreshold.Lower` | 0 | 2.4 s | 1,948 MiB | none |
| `MathProofs.NestedThreshold.Constructions` | 0 | 3.5 s | 2,186 MiB | none |
| `MathProofs.NestedThreshold.Placement` | 0 | 0.9 s | 1,890 MiB | none |
| `MathProofs.NestedThreshold.Main` | 0 | 0.9 s | 1,876 MiB | none |
| `MathProofs.NestedThreshold` (umbrella) | 0 | 0.5 s | 1,805 MiB | none |

No `lake build` was run locally, because the worktree has no `.lake` package checkout. CI
runs it on every push (§15.8).

### 15.5 Forbidden-token scan

```sh
grep -nE '\bsorry\b|\badmit\b|native_decide|^\s*axiom\b|\baxiom\s|implemented_by|@\[extern|\bunsafe\b|\bopaque\b|set_option|ofReduceBool|decide \+kernel' \
  lean/MathProofs/NestedThreshold.lean lean/MathProofs/NestedThreshold/*.lean
```

There are no matches (`grep` exit 1). This also excludes `set_option`, so no heartbeat
limit was raised, and `decide +kernel`. The finite steps are `omega`, `simp`, `decide`
and `fin_cases` on small goals.

### 15.6 `#print axioms` (verbatim, from the fresh build)

These are the headline theorems and every theorem the paper names:

```text
'NestedThreshold.occupancy' depends on axioms: [propext, Quot.sound]
'NestedThreshold.parity_floor' depends on axioms: [propext, Quot.sound]
'NestedThreshold.low_capped' depends on axioms: [propext, Quot.sound]
'NestedThreshold.one_high_compare' depends on axioms: [propext, Quot.sound]
'NestedThreshold.lower' depends on axioms: [propext, Quot.sound]
'NestedThreshold.boundary_mix' depends on axioms: [propext, Classical.choice, Quot.sound]
'NestedThreshold.Layout.occupancy_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'NestedThreshold.case_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'NestedThreshold.case_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'NestedThreshold.case_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'NestedThreshold.case_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'NestedThreshold.case_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'NestedThreshold.Layout.lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'NestedThreshold.Plan.admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
'NestedThreshold.attain' depends on axioms: [propext, Classical.choice, Quot.sound]
'NestedThreshold.Placement.pair_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'NestedThreshold.Placement.valid_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'NestedThreshold.frontier' depends on axioms: [propext, Classical.choice, Quot.sound]
'NestedThreshold.frontier_of_two_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'NestedThreshold.frontier_63_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'NestedThreshold.frontier_63_6_at_130' depends on axioms: [propext, Classical.choice, Quot.sound]
'NestedThreshold.unrestricted_63_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'NestedThreshold.unrestricted_63_6_sites' depends on axioms: [propext, Classical.choice, Quot.sound]
'NestedThreshold.optimum_64_6' depends on axioms: [propext, Quot.sound]
'NestedThreshold.layout_frontier' depends on axioms: [propext, Classical.choice, Quot.sound]
'NestedThreshold.placements_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

All reported axioms are standard. Five of the dossier's arithmetic lemmas (`occupancy`,
`parity_floor`, `low_capped`, `one_high_compare`, `lower`) and `optimum_64_6` need only
`propext` and `Quot.sound`. All the other theorems also use `Classical.choice`. This
matches §6, where the dossier's `boundary_mix` also uses `Classical.choice`.

### 15.7 `leanchecker` replay

`leanchecker <module>` loads the module's imports from their `.olean` files and replays
the module's own declarations into the kernel. It treats the name as a prefix, so the
umbrella name `MathProofs.NestedThreshold` replays all seven modules in one run, in
parallel, which accounts for its higher peak memory. It was run against the fresh build
of §15.4:

| Module | Exit | Time | Peak RSS |
|---|---:|---:|---:|
| `MathProofs.NestedThreshold.Envelope` | 0 | 0.9 s | 477 MiB |
| `MathProofs.NestedThreshold.Layout` | 0 | 1.1 s | 1,545 MiB |
| `MathProofs.NestedThreshold.Lower` | 0 | 2.3 s | 1,565 MiB |
| `MathProofs.NestedThreshold.Constructions` | 0 | 2.8 s | 1,569 MiB |
| `MathProofs.NestedThreshold.Placement` | 0 | 1.2 s | 1,553 MiB |
| `MathProofs.NestedThreshold.Main` | 0 | 1.2 s | 1,556 MiB |
| `MathProofs.NestedThreshold` | 0 | 4.3 s | 12,041 MiB |

`Envelope` imports nothing beyond core. It also replays with `leanchecker --fresh`, which
replays every constant, core included, into an empty environment (exit 0, 31.4 s).

### 15.8 CI

`.github/workflows/lean_action_ci.yml` runs `leanprover/lean-action@v1` on the `lean/`
package. Its default target is the executable `mathproofs`, rooted at `Main`, which imports
`lean/Mathproofs.lean` and so `MathProofs.NestedThreshold`.

| Commit | Push run | Pull-request run |
|---|---|---|
| `70384aa07` (merge) | 48551765036, success | 48551764932, success |
| `7f2e023b5` | 48557685962, success | 48557699797, success |
| `be4bdcca5` | none of its own: pushed together with `5c0fc7cd6` | none |
| `5c0fc7cd6` | 48560113569, success | 48560126382, success |
| `7aa0781d1` | 48561202427, success | 48561217836, success |
| `4c6cec6c5` | 48562782669, success | 48562800696, success |

Every CI run on the branch since the merge succeeded. The pull-request runs build GitHub's
merge of the branch into `master`, and `master` has not moved since `197cc5db3`. The
commit adding this section changes only this file, so its own CI runs are not recorded
here.

Run 48561202427 (push of `7aa0781d1`) restored the build cache saved by the
`7f2e023b5` run, recompiled the modules changed since then, `Placement` among them, and
ended with `Build completed successfully (18440 jobs).`:

```text
⚠ [18424/18440] Built MathProofs.NestedThreshold.Layout (4.4s)
⚠ [18426/18440] Built MathProofs.NestedThreshold.Placement (2.2s)
✔ [18427/18440] Built MathProofs.NestedThreshold.Placement:c.o (665ms)
✔ [18428/18440] Built MathProofs.NestedThreshold.Lower (5.1s)
⚠ [18430/18440] Built MathProofs.NestedThreshold.Constructions (7.7s)
⚠ [18432/18440] Built MathProofs.NestedThreshold.Main (1.7s)
✔ [18433/18440] Built MathProofs.NestedThreshold.Main:c.o (81ms)
✔ [18434/18440] Built MathProofs.NestedThreshold (1.2s)
```

`Envelope` did not change after `7f2e023b5`, so it came from the cache. Run 48557685962
compiled it (`✔ … Built MathProofs.NestedThreshold.Envelope (776ms)`).

Each `⚠` line is followed only by Lake's advisory, one per direct Mathlib import, that the
file "imports `Mathlib…` from package `mathlib`, which is designed for use with the module
system; consider adding `module` to the start of this file". The same log carries 395 such
advisories, for 100 files of the repository. They are not Lean warnings, and the
warnings-as-errors build of §15.4 has no messages.

### 15.9 Paper

The preprint in
[`preprints/nested-threshold-site-frontier-December-10-2026/`](preprints/nested-threshold-site-frontier-December-10-2026/)
now states exactly what is proved:
- **Abstract.** The theorem is proved in Lean 4 for the combinatorial form of the
  policy. The modelling step is the one unformalized step, and the Lean proof gives every
  `C ≥ 3`.
- **Table 1.** It gives the Lean name for every part, and "written proof: the modelling
  step" for Proposition 2.6, (i)⇔(ii).
- **§2.** Definition 2.5 (combinatorial form) is new. Proposition 2.6 now has three
  equivalent conditions, and its proof is split into the modelling step and the counting
  step.
- **§3–§5.** They name the Lean declarations for Theorem 3.1, Corollary 3.2, Lemmas 4.1–4.3
  and the constructions. The rounding repair is argued for `C ≥ 3`, and Remark 5.1 is
  updated to match.
- **§6.1, §6.4 and §8.** These are the Lean record, what is not machine-checked (only the
  modelling step), and the scope.
- **README.** Its status section is rewritten to match.

**Build.** Tectonic 0.17.0, offline, with the same command and `SOURCE_DATE_EPOCH` as in
§12. It exits 0, and two builds are byte-identical.

**Log.** There are no overfull boxes, undefined references, missing characters or
hyperref warnings. There is 1 underfull line (badness 1005), the same intro line as in
§12.

**PDF.**
- 11 pages, US letter, PDF 1.5, 106,941 bytes, not encrypted.
- `pdffonts`: 17 fonts, all embedded.
- The source is ASCII only.
- All 11 pages were rendered with `pdftoppm -r 70` and inspected one by one. There is no
  clipping, overlap, missing glyph or blank page. `4c6cec6c5` changed only the §6.1 axiom
  sentence. Its pages 9 and 10 were inspected again, and its other nine pages render
  byte-identical to the build inspected before.

**Digests (sha256)** at `4c6cec6c5`:

```text
8bcd010451bbf3c3b1b887e60a5c98a6a2dd2508485ad3f7aa785e995559f740  paper.pdf
cdc18833de5f4aecb692e0566ccec103f32d0ff988f3016f197e7ada9c151358  paper.tex
2ad644a623bfbe8120750f4ea7c92d341912df9726080a2eb902f470957fcfdf  README.md
```

**Other new or changed files (sha256)** at `4c6cec6c5`:

```text
e6f2ea599864d029fd8c231abb9b201fd3d1ffa73a44b10709424e050be757dc  lean/MathProofs/NestedThreshold.lean
ea10e807f2bc0e5032e19403cf98726437c2c16d176b110100961236525eed2c  lean/MathProofs/NestedThreshold/Constructions.lean
7b1df4efd63f9cbad75a59152d6f08893b21f21136d0aeefd0220efb0f378b09  lean/MathProofs/NestedThreshold/Envelope.lean
58e691247683ad542a9472a9b4285dab3e70a3418073b327426d1c44fd1db6d6  lean/MathProofs/NestedThreshold/Layout.lean
ab9440b99eab62af69770d0a3b0c3926d700b4ff8b11c0d8b961b0955f3c34b0  lean/MathProofs/NestedThreshold/Lower.lean
1af25327a7276dec7dc8ed2de437d5767b659fae92397aaa0942cd1ff72129e4  lean/MathProofs/NestedThreshold/Main.lean
470ee58ec5912b1d96e92debcd347783356371ad0ab7c53d3fb02ba7e6e60611  lean/MathProofs/NestedThreshold/Placement.lean
4af5818d599e3a0acb68a4957ebf453d93d53a8c4a5c62c737bc23c7ac7be852  lean/Mathproofs.lean
66ed7c1d3b132889eb46f16f13da8049c3e7a61b69ea829216714b658cfe271f  lean/docs/nested-threshold-site-frontier.md
a86a41d5d506fbfc864e00075b4e86293f5a5b04f3f8223488a314070ea94b1b  CONTENTS.md
```

### 15.10 Observations for the coordinator

1. **The modelling step is the only gap.** Formalizing it would mean modelling perfect
   secret sharing and independence of distributions in Lean. That is a different project
   from this combinatorial theorem.
2. **`lean/formalization.yaml` was not changed.** Its catalog was last updated on
   2026-11-26 and still names Lean 4.34.1. The two most recent formalizations (Erdős #902
   `PaleyRepair` and PR #291) did not add entries either. Adding an entry for this PR
   would be a separate catalog update.
3. **The PR's pooled-ramp results** (R1, R2 and 24 other documents) are unverified, as in
   §14.3.
4. **§14, items 5 and 6, are resolved.** `CONTENTS.md` now lists the preprint (§15.1).
   The branch is no longer behind master: it contains `origin/master` at `197cc5db3`.
   The PR stays a draft, and nothing was merged into master.

## Appendix A. The independent check, verbatim

The script is `frontier_ilp.py`, sha256
`eefe7ca63983fa9500bc78d07fc8e85de434b532d3f89c3cc28f754bcc570809`. Run it as
`python3 frontier_ilp.py headline` or `python3 frontier_ilp.py generic 12,13,…`. It
requires `lp_solve` on `PATH`.

```python
"""Independent exact-model check of the PR #137 frontier (verification lane, not PR code).

Model, written from the problem statement rather than the PR's proof:
four domains with thresholds k_i >= 1; a layout is a multiset of physical sites,
each site holding at most one position of each domain (a nonempty subset T of
{1,2,3,4}); w_T counts sites of type T, and at most U sites are used.
  availability: n_i = #sites holding domain i >= k_i + f      (one domain down + f site outages)
  privacy:      for every pair i<j, the fewest sites revealing k_i shares of i
                and k_j shares of j is k_i + k_j - min(s_ij, k_i, k_j) >= C (= c + 1)
Minimise M = sum_i n_i.  Each instance is five integer programs (h = number of
high domains, k_i >= C) solved by lp_solve 5.5.2.14; see lp() for the two
without-loss-of-generality reductions.
Every returned layout is re-checked exactly here against the min-form condition,
so only the optimality claim rests on the solver.
"""
import itertools, subprocess, sys

T = [t for r in range(1, 5) for t in itertools.combinations(range(4), r)]
nm = lambda t: "w" + "".join(str(i + 1) for i in t)


def lp(C, f, U, h):
    """Domains 1..h are high (k_i = C, WLOG: any k_i >= C makes every pair through i
    private and only raises n_i), domains h+1..4 are low (1 <= k_i <= C-1), sorted
    k_{h+1} >= ... >= k_4 (WLOG by relabelling).  For a low pair the min-form privacy
    condition is exactly s_ij <= k_i + k_j - C; pairs through a high domain are free."""
    L = ["min: " + " + ".join(f"{len(t)} {nm(t)}" for t in T) + ";"]
    for i in range(4):
        L.append(f"n{i+1}: " + " + ".join(nm(t) for t in T if i in t) + f" - k{i+1} >= {f};")
    for i, j in itertools.combinations(range(h, 4), 2):
        s = " + ".join(nm(t) for t in T if i in t and j in t)
        L.append(f"p{i+1}{j+1}: {s} - k{i+1} - k{j+1} <= {-C};")
    for i in range(1, 5):
        if i <= h:
            L.append(f"kh{i}: k{i} = {C};")
        else:
            L += [f"kl{i}: k{i} >= 1;", f"ku{i}: k{i} <= {C-1};"]
            if i > h + 1:
                L.append(f"ks{i}: k{i-1} - k{i} >= 0;")
    L.append("sites: " + " + ".join(nm(t) for t in T) + f" <= {U};")
    L.append("int " + ",".join([nm(t) for t in T] + [f"k{i}" for i in range(1, 5)]) + ";")
    return "\n".join(L) + "\n"


def solve(C, f, U):
    """Exact optimum over all h (minimum of the five per-h optima)."""
    best = None
    for h in range(5):
        if C == 1 and h < 4:
            continue  # C = 1 would make "low" mean k <= 0; excluded (C >= 2 below)
        r = solve_h(C, f, U, h)
        if r is not None and (best is None or r[0] < best[0]):
            best = r + (h,)
    return best


def solve_h(C, f, U, h):
    r = subprocess.run(["lp_solve", "-S3", "-e", "1e-9"], input=lp(C, f, U, h),
                       capture_output=True, text=True, timeout=600)
    out = r.stdout
    if "infeasible" in out:
        return None
    val = {}
    go = False
    for line in out.splitlines():
        if line.startswith("Actual values of the variables"):
            go = True
            continue
        if line.startswith("Actual values of the constraints"):
            break
        if go and line.strip():
            a, b = line.split()
            val[a] = round(float(b))
    w = {t: val.get(nm(t), 0) for t in T}
    k = [val[f"k{i}"] for i in range(1, 5)]
    M = sum(len(t) * x for t, x in w.items())
    obj = [l for l in out.splitlines() if l.startswith("Value of objective function")]
    assert obj and round(float(obj[0].split(":")[1])) == M, out
    # exact re-check of the returned layout in the original (min-form) model
    n = [sum(x for t, x in w.items() if i in t) for i in range(4)]
    assert all(x >= 0 for x in w.values()) and all(x >= 1 for x in k)
    assert sum(w.values()) <= U
    assert all(n[i] >= k[i] + f for i in range(4))
    for i, j in itertools.combinations(range(4), 2):
        s = sum(x for t, x in w.items() if i in t and j in t)
        assert k[i] + k[j] - min(s, k[i], k[j]) >= C, (C, f, U, k, w)
    return M, k, {nm(t): x for t, x in w.items() if x}


def formula(C, f, U):  # GENERIC.md statement
    if U < C + f:
        return None
    if U < C + 2 * f:
        return 3 * C + 1 + 4 * f
    B = 6 * C + 12 * f
    return min(3 * C + 4 * f, max(2 * C + C % 2 + 4 * f, -(-(B - U) // 2), B - 3 * U))


def table(U):  # FRONTIER.md table for c = 63 (C = 64), f = 6
    if U <= 69: return None
    if U <= 75: return 217
    if U <= 80: return 216
    if U <= 91: return 456 - 3 * U
    if U <= 151: return -(-(456 - U) // 2)
    return 152


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "headline":
        bad = 0
        for U in range(0, 221):
            got = solve(64, 6, U)
            g = None if got is None else got[0]
            ok = g == table(U) == formula(64, 6, U)
            bad += not ok
            print(f"U={U}\tILP={g}\ttable={table(U)}\tGENERIC={formula(64, 6, U)}\t{'OK' if ok else 'MISMATCH'}"
                  + ("" if got is None else f"\tk={got[1]}\t{got[2]}"), flush=True)
        print(f"HEADLINE C=64 f=6 U=0..220: {221 - bad} agree, {bad} mismatches")
    else:
        Cs = [int(x) for x in sys.argv[2].split(",")]
        tot = bad = 0
        for C in Cs:
            for f in range(C // 2 + 1):
                for U in range(max(0, C + f - 2), 2 * C + 4 * f + 5):
                    got = solve(C, f, U)
                    g = None if got is None else got[0]
                    e = formula(C, f, U)
                    tot += 1
                    if g != e:
                        bad += 1
                        print(f"MISMATCH C={C} f={f} U={U} ILP={g} GENERIC={e}"
                              + ("" if got is None else f" k={got[1]} {got[2]}"), flush=True)
            print(f"C={C} done; cumulative {tot} instances, {bad} mismatches", flush=True)
        print(f"GENERIC C in {Cs}: {tot} instances, {bad} mismatches")
```
