# Bounded-range poset balance: the shared middle-anchor budget (PR #318)

**[CONDITIONAL]** PR #318's headline is stated in Lean as `PosetSharedMiddle.Headline` in [PosetSharedMiddle/Statement.lean](../MathProofs/PosetSharedMiddle/Statement.lean). For `D ≥ 4`, every finite non-chain poset in which each element is incomparable with at most `D` others has balance constant `δ(P) > (5 − √5)/10 + 1/(12 F(D))`, where `F(D) = C(D+⌊D/2⌋, ⌊D/2⌋) · C(D+⌈D/2⌉, ⌈D/2⌉)`. Lean does **not** prove `Headline`. It proves the reduction

- `headline_of_acppParametric : ACPPParametric → Headline` (in [PosetSharedMiddle/Main.lean](../MathProofs/PosetSharedMiddle/Main.lean)),

where `ACPPParametric` is stated in `Statement.lean`. It is the argument of Aires–Chan–Pak–Panova (arXiv:2609.30888v2, §§2–4) with its two probability lower bounds as parameters, and it is not formalized.

**[PROVED]** The four new ingredients of PR #318 are kernel-checked, bundled as `PosetSharedMiddle.components`:

- `SharedMiddleBound`: `P[a ≺ b ≺ c] ≥ 1/F(D)` for every feasible three-mark order in a finite poset of range at most `D` (Theorem A of the PR).
- `MarkedPathBound`: a feasible event that depends only on the relative order of a set `S` has probability at least `∏_{x∈S} C(2π(x), π(x))^{-1/2}`.
- `FirstVertexBound`: a vertex of least expected height that is incomparable with some element has `d₁ ≥ 1/(D+1)`.
- `MarginArithmetic`: `c₀ + η < 67/242`, `(5 + 3√5) η < 1/F(D)`, and `η < M/6` whenever `M ≥ 1/(D+1)`, for `η = 1/(12 F(D))` and `D ≥ 4`.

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
| `PosetSharedMiddle/Main` | `components`, `headline_of_acppParametric`, `headline_bound_lt_half` |

## The exact remaining gap

`ACPPParametric` fixes `D ≥ 2` and reals `q, m, η`, and assumes:

- every feasible three-mark order in every finite poset of range at most `D` has probability at least `q`;
- a vertex of least expected height that is incomparable with some element has `d₁ ≥ m`;
- `η > 0`, `c₀ + η < 67/242`, `(5 + 3√5) η < q` and `η < m/6`.

Under these assumptions it concludes that every finite non-chain poset of range at most `D` has `δ(P) > c₀ + η`. It packages everything not formalized here:

- ACPP v2's Lemmas 2.1, 2.3 and 2.4 (the Brightwell–Felsner–Trotter case analysis, including Case C's `67/242`);
- Lemma 3.2, with `q₃` replaced by `q` in (iii);
- Lemmas 4.1 and 4.2;
- §4.3 with `d₁ ≥ q₂` replaced by `d₁ ≥ m`;
- the reduction to a connected incomparability graph (components are ordinally arranged).

PR #318 reads ACPP v2 as proving `ACPPParametric`. That reading has been checked by hand, not by Lean. The ACPP v2 lemma numbers above come from the reading recorded in `VERIFY-318.md` §I.1, which also says which parts were read verbatim.

## Finite regressions

`research/reports/2026-12-07-poset-shared-middle-budget/replay.py` checks finitely many instances of the proved theorems, and Lean proves each one in general:

- `F · #{a ≺ b ≺ c} ≥ #ext`, for every feasible triple of each of the 5228 naturally labelled posets on 3–6 elements (every isomorphism type occurs), is `shared_middle_count`, which holds for all finite posets.
- The block conditions `A ∩ B = ∅` and `|A ∪ B| ≤ D` are the budget `n₁ + o₁ ≤ π(b)` in `chain_count`.
- The 5,151 inequalities `C(d+s, s) C(2d−s, d−s) ≤ F(d)` for `d ≤ 100` are `f_mul_le_F`, for all `d`.
- The rational constants serve `margin_case_C` and `margin_correction`. Their √5 bounds are `sqrt_five_gt` (`2236/1000`, the replay's `559/250`) and `sqrt_five_lt` (`7/3`, in place of the replay's `9/4`).

No separate finite certificate is needed.
