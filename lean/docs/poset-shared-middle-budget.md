# Bounded-range poset balance: the shared middle-anchor budget (PR #318)

**[CONDITIONAL]** PR #318's headline is stated in Lean as `PosetSharedMiddle.Headline` in [PosetSharedMiddle/Statement.lean](../MathProofs/PosetSharedMiddle/Statement.lean). For `D ≥ 4`, every finite non-chain poset in which each element is incomparable with at most `D` others has balance constant `δ(P) > (5 − √5)/10 + 1/(12 F(D))`, where `F(D) = C(D+⌊D/2⌋, ⌊D/2⌋) · C(D+⌈D/2⌉, ⌈D/2⌉)`. Lean does **not** prove `Headline`. It proves, in [PosetSharedMiddle/Main.lean](../MathProofs/PosetSharedMiddle/Main.lean),

- `headline_of_acppParametric : ACPPParametric → Headline`, and
- `headline_of_cited : CitedInputs → ACPPLemma23 → Headline`.

`ACPPParametric` (in `Statement.lean`) is the argument of Aires–Chan–Pak–Panova (ACPP, arXiv:2609.30888v2, §§2–4) with its two probability lower bounds as parameters. Lean proves it from four statements (`acppParametric_of_cited`, in [ACPP/Theorem13.lean](../MathProofs/PosetSharedMiddle/ACPP/Theorem13.lean)); see "The exact remaining gap" below. They are stated in [ACPP/Defs.lean](../MathProofs/PosetSharedMiddle/ACPP/Defs.lean) with ACPP's wording:

- `CitedInputs`, the three results that ACPP v2 cites without proof: Lemma 2.1 (Kahn–Linial), [BFT95, Thms 4.1, 4.2] for Cases A and B, and the [BFT95] inequalities (2.1)–(2.2) for Case D;
- `ACPPLemma23`, ACPP v2's Lemma 2.3 for Case C, which ACPP proves in its Appendix A by reproducing [BFT95, §6].

**[PROVED]** The four new ingredients of PR #318 are kernel-checked, bundled as `PosetSharedMiddle.components`:

- `SharedMiddleBound`: `P[a ≺ b ≺ c] ≥ 1/F(D)` for every feasible three-mark order in a finite poset of range at most `D` (Theorem A of the PR).
- `MarkedPathBound`: a feasible event that depends only on the relative order of a set `S` has probability at least `∏_{x∈S} C(2π(x), π(x))^{-1/2}`.
- `FirstVertexBound`: a vertex of least expected height that is incomparable with some element has `d₁ ≥ 1/(D+1)`.
- `MarginArithmetic`: `c₀ + η < 67/242`, `(5 + 3√5) η < 1/F(D)`, and `η < M/6` whenever `M ≥ 1/(D+1)`, for `η = 1/(12 F(D))` and `D ≥ 4`.

**[PROVED, conditional on `CitedInputs` and `ACPPLemma23`]** The argument of ACPP v2, §§2–4, in [PosetSharedMiddle/ACPP/](../MathProofs/PosetSharedMiddle/ACPP/). Each of ACPP's statements is transcribed in `ACPP/Defs.lean` and proved:

- the reduction to a connected incomparability graph (`acppParametric_of_connected`);
- Corollary 2.2 (`acppCorollary22`, from Lemma 2.1);
- Lemma 2.4, (2.5) and (2.6) (`acppLemma24`), including the first inequality of (2.1), `2a₁ + a₂ ≤ S` (`bftR_nonneg`);
- Lemma 3.1 (`acppLemma31`) and Lemma 3.2 (`acppLemma32`; parametric form `bft_structure`);
- Lemma 4.1 (`acppLemma41`, unconditional) and Lemma 4.2 with Claims 4.3 and 4.4 (`acppLemma42`; parametric form `lemma42_param`);
- §4.3 and Theorem 1.3 (`acppTheorem13`), and `ACPPParametric` (`acppParametric_of_cited`).

Every theorem listed here depends only on `propext`, `Classical.choice` and `Quot.sound` (`F_four` uses no axioms). No `sorry`, `native_decide` or custom axiom is used. `VERIFY-318.md` at the repository root records the build, axiom and replay evidence, and the [preprint](../../preprints/poset-shared-middle-budget/) gives the proofs.

## Definitions

The statements use plain Mathlib terms; `Statement.lean` contains only definitions.

- `LinExt α`: linear extensions, as order-preserving bijections `α ≃ Fin |α|`. This is `PosetFiber.RankLinearExtension` from PR #122.
- `prob E`: the number of linear extensions in `E`, divided by the number of all linear extensions.
- `incompDeg x = π(x)`: the number of elements incomparable with `x`. `IsThin α D` means `π(x) ≤ D` for every `x` (range at most `D`).
- `balance α = δ(P) = max_{x≠y} min(P[x ≺ y], P[y ≺ x])`.
- `expBefore v = ∑_w P[w ≺ v]`: the expected number of elements before `v`. This is `h(v) − 1` for ACPP's expected height `h`, so `d₁ = expBefore v₁`.

[PosetSharedMiddle/Balance.lean](../MathProofs/PosetSharedMiddle/Balance.lean) checks that these definitions behave as intended:

- `P[x ≺ y] + P[y ≺ x] = 1`;
- both orders of an incomparable pair have positive probability;
- `0 < δ(P) ≤ 1/2` for a non-chain;
- the bound claimed by the headline is below `1/2` (`headline_bound_lt_half`).

## Proof map

All modules are in `lean/MathProofs/` and are built by the default target, through `Mathproofs.lean` → `MathProofs.PosetSharedMiddle.Main`.

| Module | Role |
|---|---|
| `PosetPairShuffle` | PR #122, moved byte-identical from `research/dossiers/poset-pair-shuffle/`: `choose_bound_for_rank_extensions`, the directional shuffle bound |
| `PosetSharedMiddle/Statement` | Definitions; `Headline`, `SharedMiddleBound`, `MarkedPathBound`, `FirstVertexBound`, `MarginArithmetic`, `ACPPParametric` |
| `PosetSharedMiddle/Extension` | Basic facts on `LinExt` and `prob`; #122 restated as `card_le_before_mul_choose` |
| `PosetSharedMiddle/Imposed` | The poset `Imposed a b h`: `α` with the comparison `a ≺ b` added and transitively closed. Its linear extensions are those of `α` with `a` before `b` (`card_imposed_eq`); imposing creates no incomparability (`incompDeg_up_le`, `incompDeg_up_b_add_le`) |
| `PosetSharedMiddle/Chain` | `chain_count`: imposing a feasible chain `a₀ ≺ ⋯ ≺ a_k` costs `∏ C(oᵢ + nᵢ₊₁, nᵢ₊₁)` with `nᵢ + oᵢ ≤ π(aᵢ)` |
| `PosetSharedMiddle/Binomial` | `f_mul_le_F` (the exchange lemma), `choose_sq_le_H`, `H_mul_le`; facts about `F`: `F 4 = 225`, monotone, `≥ D+1`, `≤ 8^D`, `< (D+1)^{3(D+1)}` |
| `PosetSharedMiddle/SharedMiddle` | `shared_middle`, `sharedMiddleBound` |
| `PosetSharedMiddle/MarkedPath` | `marked_path`, `markedPathBound`; `marked_path_thin` (`P[E]² ≥ H(D)^{−\|S\|}`) and `marked_path_ge_acpp` (the bound implies ACPP's `q_m`) |
| `PosetSharedMiddle/FirstVertex` | `minimal_pair` (`P[z ≺ v] ≥ 1/(D+1)` for distinct minimal `z, v`), `first_vertex`, `firstVertexBound` |
| `PosetSharedMiddle/Margin` | `margin_case_C`, `margin_correction`, `margin_first_vertex`, `marginArithmetic`; `acpp_margin_lt` (the new margin exceeds ACPP's) |
| `PosetSharedMiddle/Balance` | The sanity checks above |
| `PosetSharedMiddle/ACPP/Expect` | Expectations of random variables on `LinExt`; the expected height `h(x)` (`height`); `δ(P; x, y)` (`pairBalance`) |
| `PosetSharedMiddle/ACPP/Defs` | ACPP v2's definitions and statements: BFT triples, Cases A–D, `p(i, j)`, `a₁, a₂, a₃, S, R`, `S`-dependent events, `q_m`, `η_D`, displacements; the four hypotheses; Corollary 2.2, Lemmas 2.4, 3.1, 3.2, 4.1, 4.2, Theorem 1.3 as `Prop`s |
| `PosetSharedMiddle/ACPP/Swap` | Swapping two adjacent incomparable elements of a linear extension, and the resulting equalities of probabilities |
| `PosetSharedMiddle/ACPP/Component` | Linear extensions restricted to a convex block; a connected component of `G(P)` is a block; `acppParametric_of_connected` |
| `PosetSharedMiddle/ACPP/CaseD` | Corollary 2.2; Lemma 2.4: the swap identities, (2.6), Claim 2.5 and the chord bound (2.5) |
| `PosetSharedMiddle/ACPP/Dual` | The dual poset: heights, probabilities and BFT triples reverse; used for the duals of Cases A and B |
| `PosetSharedMiddle/ACPP/Structure` | Lemma 3.1; Lemma 3.2 (i)–(v), including the two bridges |
| `PosetSharedMiddle/ACPP/ChooseTriple` | Lemma 4.1 |
| `PosetSharedMiddle/ACPP/Displacement` | Lemma 4.2: the counting behind ACPP's factorization `e(P) = e(L′) e(U′) (1 + r + s)` (adjacent swaps, and an exchange of upper parts inside `{x ≺ y ≺ z}`), `h(x) = m + p − α`, `h(z) = m + 2 + β − p′`, Claims 4.3 and 4.4 |
| `PosetSharedMiddle/ACPP/Theorem13` | §4.3: `acppParametricConnected_of_cited`, `acppParametric_of_cited`, `acppTheorem13` |
| `PosetSharedMiddle/Main` | `components`, `headline_of_acppParametric`, `headline_of_cited`, `headline_bound_lt_half` |

## The exact remaining gap

`Headline` follows from four statements, transcribed from ACPP v2 in `ACPP/Defs.lean`:

- `KahnLinial` (ACPP Lemma 2.1, cited from [KL91], [AK25a]): for distinct `x, y` with `h(x) ≤ h(y)`, `P[f(y) < f(x)] ≤ 1 − e⁻¹`.
- `BFTCasesAB` ([BFT95, Thms 4.1, 4.2], cited): a BFT triple in Case A or B has `P[f(y) < f(x)] ≥ 1/3`.
- `BFTCaseDIneq` ([BFT95, (5.2), (5.5), (5.7)–(5.8)], cited): a BFT triple in Case D has `2a₂ + 2a₃ ≤ S`, `4a₁a₃ ≤ a₂²` and `7 ≤ 9S + 7a₁ + 3a₂ + 3a₃`. The remaining inequality of (2.1), `2a₁ + a₂ ≤ S`, is proved.
- `ACPPLemma23` (ACPP Lemma 2.3, proved in ACPP's Appendix A by reproducing [BFT95, §6]): a BFT triple in Case C has `max{δ(P; x, y), δ(P; y, z)} > 67/242`.

`CitedInputs` is the conjunction of the first three. These are exactly the results that ACPP v2's proof of Theorem 1.3 uses without proving them in §§2–4. Closing the gap means formalizing them: the Kahn–Linial bound, the Brightwell–Felsner–Trotter case analysis, and Appendix A (which rests on the packing and monotonicity lemmas of [BFT95, §2] and [KS84, §3]).

All four are stated with ACPP's wording. If one of them were stated more strongly than ACPP states it, the conditional theorems could be vacuous. The transcriptions are checked by hand against ACPP v2, read verbatim (arXiv PDF, SHA-256 `0ef795da…0890332`); `VERIFY-318.md` Part II records the reading.

## Finite regressions

`research/reports/2026-12-07-poset-shared-middle-budget/replay.py` checks finitely many instances of the proved theorems, and Lean proves each one in general:

- `F · #{a ≺ b ≺ c} ≥ #ext`, for every feasible triple of each of the 5228 naturally labelled posets on 3–6 elements (every isomorphism type occurs), is `shared_middle_count`, which holds for all finite posets.
- The block conditions `A ∩ B = ∅` and `|A ∪ B| ≤ D` are the budget `n₁ + o₁ ≤ π(b)` in `chain_count`.
- The 5,151 inequalities `C(d+s, s) C(2d−s, d−s) ≤ F(d)` for `d ≤ 100` are `f_mul_le_F`, for all `d`.
- The rational constants serve `margin_case_C` and `margin_correction`. Their √5 bounds are `sqrt_five_gt` (`2236/1000`, the replay's `559/250`) and `sqrt_five_lt` (`7/3`, in place of the replay's `9/4`).

No separate finite certificate is needed.
