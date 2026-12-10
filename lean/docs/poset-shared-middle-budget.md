# Bounded-range poset balance: the shared middle-anchor budget (PR #318)

**[CONDITIONAL]** PR #318's headline is stated in Lean as `PosetSharedMiddle.Headline` in [PosetSharedMiddle/Statement.lean](../MathProofs/PosetSharedMiddle/Statement.lean). For `D ≥ 4`, every finite non-chain poset in which each element is incomparable with at most `D` others has balance constant `δ(P) > (5 − √5)/10 + 1/(12 F(D))`, where `F(D) = C(D+⌊D/2⌋, ⌊D/2⌋) · C(D+⌈D/2⌉, ⌈D/2⌉)`. Lean does **not** prove `Headline`. It proves, in [PosetSharedMiddle/Main.lean](../MathProofs/PosetSharedMiddle/Main.lean),

- `headline_of_acppParametric : ACPPParametric → Headline`,
- `headline_of_cited : CitedInputs → ACPPLemma23 → Headline`, and
- `headline_of_bft : KahnLinial → KSPacking → BFTCaseB → BFTCrossProduct → Headline`, and
- `headline_of_kahnLinial_packing_caseB : KahnLinial → KSPacking → BFTCaseB → Headline`.

`ACPPParametric` (in `Statement.lean`) is the argument of Aires–Chan–Pak–Panova (ACPP, arXiv:2609.30888v2, §§2–4) with its two probability lower bounds as parameters. Lean proves it from four statements (`acppParametric_of_cited`, in [ACPP/Theorem13.lean](../MathProofs/PosetSharedMiddle/ACPP/Theorem13.lean)). They are stated in [ACPP/Defs.lean](../MathProofs/PosetSharedMiddle/ACPP/Defs.lean) with ACPP's wording:

- `CitedInputs`, the three results that ACPP v2 cites without proof: Lemma 2.1 (Kahn–Linial), [BFT95, Thms 4.1, 4.2] for Cases A and B, and the [BFT95] inequalities (2.1)–(2.2) for Case D;
- `ACPPLemma23`, ACPP v2's Lemma 2.3 for Case C, which ACPP proves in its Appendix A by reproducing [BFT95, §6].

Lean proves three of these four from results that their proofs in the literature cite, and `headline_of_bft` collects what is left: Lemma 2.1, the packing lemma of Kahn and Saks, [BFT95, Thm 4.2] for Case B, and [BFT95, Thm 3.2]. Lean then proves [BFT95, Thm 3.2] (`bftCrossProduct`), so `headline_of_kahnLinial_packing_caseB` needs only the first three. See "The exact remaining gap" below.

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

**[PROVED, conditional on `KahnLinial`, `KSPacking` and `BFTCaseB`]** Three of the four statements above, by the proofs of ACPP v2's Appendix A and of [BFT95] (Brightwell–Felsner–Trotter, Order 12 (1995)):

- ACPP Lemma 2.3 (`acppLemma23_of_packing`, [ACPP/CaseC.lean](../MathProofs/PosetSharedMiddle/ACPP/CaseC.lean)), from Lemma 2.1 and the packing lemma, following Appendix A step by step:
  - the packed sequences of [BFT95, §2] and their height formulas (A.2), with the ranges of the two cases ([BFT95, (2.7)–(2.10)], `IsPacked.exists_level`);
  - the monotonicity lemma [BFT95, Lemma 2.3] for `B ≤ 67/242` (`packPhi_anti`);
  - Claims A.1 and A.2 (`claimA1`, `claimA2`) and (A.7) (`packPhi_one_ge_of_eq`, `packPhi_ge_of_le_vq`);
  - [BFT95, Lemma 6.2], which Appendix A cites for (A.1), and Lemma 6.1, from which BFT prove it (`bftLemma62`, `bftLemma61`).
- [BFT95, Thm 4.1] for Case A (`bftCaseA`, [ACPP/CaseA.lean](../MathProofs/PosetSharedMiddle/ACPP/CaseA.lean)), with no hypothesis. With Case B it gives `BFTCasesAB` (`bftCasesAB_of_caseB`).
- The Case D inequalities `BFTCaseDIneq` (`bftCaseDIneq_of_crossProduct`, [ACPP/CaseDIneq.lean](../MathProofs/PosetSharedMiddle/ACPP/CaseDIneq.lean)), following [BFT95, §5]:
  - with no hypothesis: (5.1) (`bftIneq51`), [BFT95, Lemma 5.1] (`bftLemma51`), (5.3) (`bftIneq53`), (5.4) (`bftIneq54`), and (5.6)–(5.8) (`bftIneq56`, `bftIneq57`, `bftIneq58`);
  - from [BFT95, Thm 3.2]: (5.5) (`bftIneq55`).

  So of the three inequalities in `BFTCaseDIneq`, (5.7) and (5.8) are proved outright, and only (5.5) uses Thm 3.2. Since Thm 3.2 is proved (below), `BFTCaseDIneq` holds with no hypothesis (`bftCaseDIneq`, `Main.lean`).

**[PROVED]** [BFT95, Thm 3.2], `BFTCrossProduct` (`bftCrossProduct`, [ACPP/CrossProduct.lean](../MathProofs/PosetSharedMiddle/ACPP/CrossProduct.lean)), by the proof of [BFT95, §3]:

- Fishburn's inequality [BFT95, Thm 3.4], `L(V) L(W) |V ∩ W|! |V ∪ W|! ≤ L(V ∩ W) L(V ∪ W) |V|! |W|!` for up-sets `V, W` (`fishburn`), and the weak form `L(V) L(W) ≤ L(V ∩ W) L(V ∪ W)` that BFT use (`fishburn_weak`), in [ACPP/Fishburn.lean](../MathProofs/PosetSharedMiddle/ACPP/Fishburn.lean). Both are proved for `V, W` that are up-sets of `V ∪ W`. [BFT95] state the theorem without proof, citing Fishburn and a proof by Brightwell based on an inequality of Shepp. The Lean proof counts strictly order-preserving maps into `{0, …, M − 1}`, applies Mathlib's four functions theorem for set families (`Finset.le_card_infs_mul_card_sups`), and lets `M → ∞`; it was not compared with those proofs.
- [BFT95, Lemma 3.5] (`posCount_ratio_mono`), and the inequality (\*\*) of [BFT95, §3], `f₁(A) f₂(B) ≤ f₂(A ∪ B) f₁(A ∩ B)`, for up-sets (`posCount_cross`) and, in the dual order, for down-sets (`rposCount_cross`), in [ACPP/Positions.lean](../MathProofs/PosetSharedMiddle/ACPP/Positions.lean).
- The decomposition `L(i, j) = ∑_S g_i(S) f_j(X \ (S ∪ {y}))` over the sets `S` of elements before `y` (`card_filter_listExts_split`, `card_bftEvent_eq`), and the four functions theorem (`four_functions_theorem`) on these sets, which gives `L(1,1) L(2,2) ≤ L(1,2) L(2,1)` (`crossCount_mul_le`).

BFT first reduce to `x < y < z` with `y` the only element between `x` and `z`. The Lean proof does not need this reduction, and `crossCount_mul_le` holds for all `x, y, z`. Linear extensions of subposets are represented as lists (`listExts`, [ACPP/ListExt.lean](../MathProofs/PosetSharedMiddle/ACPP/ListExt.lean)), and [ACPP/LinExtList.lean](../MathProofs/PosetSharedMiddle/ACPP/LinExtList.lean) identifies `LinExt` with them (`linExtEquiv`).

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

The hypotheses in `ACPP/Defs.lean` also use `bftP x y z i j = p(i, j) = P[f(y) − f(x) = i, f(z) − f(y) = j]`, where `f` is the position in the linear extension, and the packed pairs of [BFT95, §2] (`ACPP/Packed.lean`): `IsPacked q u a b` says that the pair of sequences `(a, b)` is packed with parameters `B = q` and `ε = u`, and `seqHeight a b = ∑ i (a_i − b_i)` is its height.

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
| `PosetSharedMiddle/ACPP/Expect` | Expectations of random variables on `LinExt`; the expected height `h(x)` (`height`); `δ(P; x, y)` (`pairBalance`); the union bound `prob_or_le` |
| `PosetSharedMiddle/ACPP/Packed` | Packed sequences ([BFT95, §2], [KS84, §3]): `IsPacked`, `seqHeight`, the levels `PackLevel` and the height formula `packPhi` of each level; `IsPacked.exists_level` ((A.2), [BFT95, (2.7)–(2.10)]) |
| `PosetSharedMiddle/ACPP/Defs` | ACPP v2's definitions and statements: BFT triples, Cases A–D, `p(i, j)`, `a₁, a₂, a₃, S, R`, `S`-dependent events, `q_m`, `η_D`, displacements; the four hypotheses of `headline_of_cited`, and `KSPacking`, `BFTCaseB`, `BFTCrossProduct`; Corollary 2.2, Lemmas 2.4, 3.1, 3.2, 4.1, 4.2, Theorem 1.3 as `Prop`s |
| `PosetSharedMiddle/ACPP/Swap` | Swapping two adjacent incomparable elements of a linear extension, and the resulting equalities of probabilities; injections by a swap with a neighbour chosen in each extension (`prob_le_of_swap_next`, `prob_le_of_swap_prev`), as in the proof of [BFT95, Lemma 5.1] |
| `PosetSharedMiddle/ACPP/Component` | Linear extensions restricted to a convex block; a connected component of `G(P)` is a block; `acppParametric_of_connected` |
| `PosetSharedMiddle/ACPP/CaseD` | Corollary 2.2; Lemma 2.4: the swap identities, (2.6), Claim 2.5 and the chord bound (2.5) |
| `PosetSharedMiddle/ACPP/Dual` | The dual poset: heights, probabilities and BFT triples reverse; used for the duals of Cases A and B |
| `PosetSharedMiddle/ACPP/Structure` | Lemma 3.1; Lemma 3.2 (i)–(v), including the two bridges |
| `PosetSharedMiddle/ACPP/ChooseTriple` | Lemma 4.1 |
| `PosetSharedMiddle/ACPP/Displacement` | Lemma 4.2: the counting behind ACPP's factorization `e(P) = e(L′) e(U′) (1 + r + s)` (adjacent swaps, and an exchange of upper parts inside `{x ≺ y ≺ z}`), `h(x) = m + p − α`, `h(z) = m + 2 + β − p′`, Claims 4.3 and 4.4 |
| `PosetSharedMiddle/ACPP/Theorem13` | §4.3: `acppParametricConnected_of_cited`, `acppParametric_of_cited`, `acppTheorem13` |
| `PosetSharedMiddle/ACPP/CaseA` | [BFT95, Thm 4.1] (`bftCaseA`); `bftCasesAB_of_caseB` |
| `PosetSharedMiddle/ACPP/PackedMono` | [BFT95, Lemma 2.3] (`packPhi_anti`); Claims A.1 and A.2 and (A.7) of ACPP's Appendix A; `H(B, 1) > 2` for `B < 3/22` (`two_lt_packPhi_one`) |
| `PosetSharedMiddle/ACPP/CaseC` | [BFT95, Lemmas 6.1, 6.2]; ACPP Lemma 2.3 (`acppLemma23_of_packing`) |
| `PosetSharedMiddle/ACPP/CaseDIneq` | [BFT95, §5]: (5.1), Lemma 5.1, (5.3)–(5.8); `bftCaseDIneq_of_crossProduct` |
| `PosetSharedMiddle/ACPP/ListExt` | Linear extensions of a finite subposet `C` as lists (`listExts`, `extCount`); counting by the first element (`card_filter_listExts`); reversal and the dual order (`card_filter_listExts_toDual`); splitting at an element `y` (`splits`, `card_filter_listExts_split`) |
| `PosetSharedMiddle/ACPP/Fishburn` | [BFT95, Thm 3.4], Fishburn's inequality (`fishburn`, `fishburn_weak`) |
| `PosetSharedMiddle/ACPP/Positions` | `S_i(C; z)` (`posCount`) and positions from the end (`rposCount`); [BFT95, Lemma 3.5] (`posCount_ratio_mono`); (\*\*) of [BFT95, §3] (`posCount_cross`, `rposCount_cross`) |
| `PosetSharedMiddle/ACPP/LinExtList` | `LinExt` as lists (`LinExt.toList`, `linExtEquiv`, `natCard_linExt_eq`); positions as list indices |
| `PosetSharedMiddle/ACPP/CrossProduct` | [BFT95, Thm 3.2]: the decomposition at `y` (`card_bftEvent_eq`), `crossCount_mul_le`, `bftCrossProduct` |
| `PosetSharedMiddle/Main` | `components`, `headline_of_acppParametric`, `headline_of_cited`, `citedInputs_of_bft`, `headline_of_bft`, `bftCaseDIneq`, `headline_of_kahnLinial_packing_caseB`, `headline_bound_lt_half` |

## The exact remaining gap

`Headline` follows from three statements (`headline_of_kahnLinial_packing_caseB`), stated in `ACPP/Defs.lean`:

- `KahnLinial` (ACPP Lemma 2.1, cited from [KL91], [AK25a]): for distinct `x, y` with `h(x) ≤ h(y)`, `P[f(y) < f(x)] ≤ 1 − e⁻¹`.
- `KSPacking` (the packing lemma of Kahn and Saks, [KS84, §3]; [BFT95, Lemmas 2.1–2.2]), for posets, in the form in which ACPP's (A.5) applies it: for incomparable `x, y` with `B = P[f(y) < f(x)] ≤ 67/242`, some packed pair with parameters `B` and `ε = P[f(x) = f(y) + 1]/B` has height at most `h(y) − h(x)`.
- `BFTCaseB` ([BFT95, Thm 4.2]): a BFT triple in Case B has `P[f(y) < f(x)] ≥ 1/3`.

`headline_of_bft` takes a fourth, `BFTCrossProduct` ([BFT95, Thm 3.2]: `p(1,1) p(2,2) ≤ p(1,2) p(2,1)` for distinct `x, y, z`), which is now proved (`bftCrossProduct`); `headline_of_kahnLinial_packing_caseB` is `headline_of_bft` with it discharged.

These are results from the literature that the proofs of the four statements of `headline_of_cited` cite. Compared with those four:

- `KahnLinial` is unchanged.
- `BFTCaseB` is the Case B half of `BFTCasesAB`; Case A is proved.
- `BFTCaseDIneq` is proved (`bftCaseDIneq`).
- `KSPacking` replaces `ACPPLemma23`, which Appendix A derives from it and `KahnLinial`.

The new statements imply the old ones (`citedInputs_of_bft`, `acppLemma23_of_packing`), so as formulas they are not weaker. What is smaller is the mathematics left unformalized: ACPP's Appendix A, [BFT95, §3, Thm 4.1, §5 and §6], and the height formulas and monotonicity lemma of [BFT95, §2] are now kernel-checked, and only the three cited results remain. Closing the gap means formalizing them:

- the Kahn–Linial bound, which [KL91] prove with the Brunn–Minkowski inequality;
- the packing lemma: (2.5) and (2.6) from `i = 1` for the sequences of a poset ([FT93, Lemma 2.3, Thm 2.4], after [KS84]; the proof of (2.6) uses the Aleksandrov–Fenchel inequalities), and a proof of Lemma 2.2 under these conditions (see below);
- [BFT95, Thm 4.2], whose published proof is a sketch ("It turns out that the worst case occurs in Case (ii) with k = 3").

### Checking the transcriptions

If a hypothesis were stated more strongly than its source, the conditional theorems could be vacuous. `KahnLinial` and the four statements of `headline_of_cited` are checked against ACPP v2, read verbatim (arXiv PDF, SHA-256 `0ef795da…0890332`; `VERIFY-318.md` Part II). `KSPacking`, `BFTCaseB` and `BFTCrossProduct` are checked against the published [BFT95] (`VERIFY-318.md` Part III), and `BFTCrossProduct`, Fishburn's inequality and Lemma 3.5 again before they were proved (Part IV).

[BFT95, Lemma 2.2], read literally, is false. A pair of sequences satisfies (2.1)–(2.6) as printed, with `B = 1/4` and `ε = 1/2`, and has height `0`, below the height `47/32` of the packed pair with these parameters (`VERIFY-318.md` Part III). Conditions (2.5) and (2.6) are printed for `i ≥ 2` only, and the counterexample violates the log-concavity (2.6) at `i = 1`. Requiring (2.6) also at `i = 1` is not enough: `a = (1/4, 1/2)`, `b = (1/4)` satisfies (2.1)–(2.6) as printed and (2.6) at `i = 1`, with `B = 1/4` and `ε = 1`, and has height `1 < H(1/4, 1) = 9/8`; it violates (2.5) at `i = 1`. For the sequences of a poset, (2.5) and (2.6) hold from `i = 1` ([FT93, Lemma 2.3, Thm 2.4], after [KS84]), which excludes both examples. We know of no checked proof of Lemma 2.2 with (2.5)–(2.6) from `i = 1`; a randomized search found no counterexample to it (`VERIFY-318.md` Part III). So `KSPacking` is stated for posets, as ACPP's (A.5) and [BFT95, §6] apply it, and not for sequences; and for `B ≤ 67/242`, the range of Appendix A, where [BFT95] allow `B ≤ 1/3`. No proof of `KSPacking` is checked here. A finite check found no counterexample: all incomparable pairs with `B ≤ 1/3` in the 5,230 naturally labelled posets on 2–6 elements and in 420 random posets on 7 and 8 elements, 25,184 pairs in all, with the least slack exactly `0`.

## Finite regressions

`research/reports/2026-12-07-poset-shared-middle-budget/replay.py` checks finitely many instances of the proved theorems, and Lean proves each one in general:

- `F · #{a ≺ b ≺ c} ≥ #ext`, for every feasible triple of each of the 5228 naturally labelled posets on 3–6 elements (every isomorphism type occurs), is `shared_middle_count`, which holds for all finite posets.
- The block conditions `A ∩ B = ∅` and `|A ∪ B| ≤ D` are the budget `n₁ + o₁ ≤ π(b)` in `chain_count`.
- The 5,151 inequalities `C(d+s, s) C(2d−s, d−s) ≤ F(d)` for `d ≤ 100` are `f_mul_le_F`, for all `d`.
- The rational constants serve `margin_case_C` and `margin_correction`. Their √5 bounds are `sqrt_five_gt` (`2236/1000`, the replay's `559/250`) and `sqrt_five_lt` (`7/3`, in place of the replay's `9/4`).

No separate finite certificate is needed.
