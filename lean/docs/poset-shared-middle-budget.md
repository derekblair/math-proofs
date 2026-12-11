# Bounded-range poset balance: the shared middle-anchor budget (PR #318)

**[CONDITIONAL]** PR #318's headline is stated in Lean as `PosetSharedMiddle.Headline` in [PosetSharedMiddle/Statement.lean](../MathProofs/PosetSharedMiddle/Statement.lean). For `D ≥ 4`, every finite non-chain poset in which each element is incomparable with at most `D` others has balance constant `δ(P) > (5 − √5)/10 + 1/(12 F(D))`, where `F(D) = C(D+⌊D/2⌋, ⌊D/2⌋) · C(D+⌈D/2⌉, ⌈D/2⌉)`. Lean does **not** prove `Headline`. It proves, in [PosetSharedMiddle/Main.lean](../MathProofs/PosetSharedMiddle/Main.lean),

- `headline_of_acppParametric : ACPPParametric → Headline`,
- `headline_of_cited : CitedInputs → ACPPLemma23 → Headline`, and
- `headline_of_bft : KahnLinial → KSPacking → BFTCaseB → BFTCrossProduct → Headline`,
- `headline_of_kahnLinial_packing_caseB : KahnLinial → KSPacking → BFTCaseB → Headline`,
- `headline_of_kahnLinial_packing_logConcave : KahnLinial → KSPacking → KSLogConcave → Headline`,
- `headline_of_kahnLinial_logConcave : KahnLinial → KSLogConcave → Headline`,
- `headline_of_logConcave : KSLogConcave → Headline`,
- `headline_of_alexandrovFenchelStronglyIsomorphic : AlexandrovFenchelStronglyIsomorphic → Headline`,
- `headline_of_alexandrovFenchel : AlexandrovFenchelTwoBodies → Headline`, and
- `headline_of_alexandrovFenchelStronglyIsomorphicInner : AlexandrovFenchelStronglyIsomorphicInner → Headline`.

`ACPPParametric` (in `Statement.lean`) is the argument of Aires–Chan–Pak–Panova (ACPP, arXiv:2609.30888v2, §§2–4) with its two probability lower bounds as parameters. Lean proves it from four statements (`acppParametric_of_cited`, in [ACPP/Theorem13.lean](../MathProofs/PosetSharedMiddle/ACPP/Theorem13.lean)). They are stated in [ACPP/Defs.lean](../MathProofs/PosetSharedMiddle/ACPP/Defs.lean) with ACPP's wording:

- `CitedInputs`, the three results that ACPP v2 cites without proof: Lemma 2.1 (Kahn–Linial), [BFT95, Thms 4.1, 4.2] for Cases A and B, and the [BFT95] inequalities (2.1)–(2.2) for Case D;
- `ACPPLemma23`, ACPP v2's Lemma 2.3 for Case C, which ACPP proves in its Appendix A by reproducing [BFT95, §6].

Lean proves three of these four from results that their proofs in the literature cite, and `headline_of_bft` collects what is left: Lemma 2.1, the packing lemma of Kahn and Saks, [BFT95, Thm 4.2] for Case B, and [BFT95, Thm 3.2]. Lean then proves [BFT95, Thm 3.2] (`bftCrossProduct`), so `headline_of_kahnLinial_packing_caseB` needs only the first three. Lean also proves the packing lemma and [BFT95, Thm 4.2] from the Kahn–Saks inequality `KSLogConcave` ([KS84]; [FT93, Thm 2.4]), the log-concavity (2.6) that [BFT95, Lemma 2.1] cites from [KS84], so `headline_of_kahnLinial_logConcave` needs only Lemma 2.1 and `KSLogConcave`. Lean also proves Lemma 2.1 from `KSLogConcave`, so `headline_of_logConcave` needs only the Kahn–Saks inequality. Finally, Lean proves the Kahn–Saks inequality itself, by the argument of [KS84], from the Alexandrov–Fenchel inequality for two strongly isomorphic polytopes with nonempty interior (`AlexandrovFenchelStronglyIsomorphic`), so `headline_of_alexandrovFenchelStronglyIsomorphic` needs only this case of a classical theorem. Lean proves that this case follows from Minkowski's theorem on mixed volumes and the Alexandrov–Fenchel inequality for two convex bodies (`AlexandrovFenchelTwoBodies`), so `headline_of_alexandrovFenchel` also holds. Lean proves the Brunn–Minkowski inequality, and from it the inequalities of `AlexandrovFenchelStronglyIsomorphic` for the first and last indices, which are cases of Minkowski's quadratic inequality; so `headline_of_alexandrovFenchelStronglyIsomorphicInner` needs only its inequalities for the other indices (`AlexandrovFenchelStronglyIsomorphicInner`), of which there are none in dimension at most 3. See "The exact remaining gap" below.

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

**[PROVED, conditional on `KSLogConcave`]** The packing lemma `KSPacking`, [BFT95, Thm 4.2] `BFTCaseB` and ACPP Lemma 2.1 `KahnLinial`, from the Kahn–Saks inequality. For incomparable `x, y` let `a_i = P[f(y) − f(x) = i]` and `b_i = P[f(x) − f(y) = i]` (`pairSeq x y i`, `pairSeq y x i`). `KSLogConcave` says `a_i a_{i+2} ≤ a_{i+1}²` and `b_i b_{i+2} ≤ b_{i+1}²` for all `i ≥ 1`, as [FT93, Thm 2.4] states it.

- The other conditions of [BFT95, Lemma 2.1], with no hypothesis ([ACPP/PairSeq.lean](../MathProofs/PosetSharedMiddle/ACPP/PairSeq.lean)): `a₁ = b₁ > 0` (`prob_succ_eq_prob_succ`, `pairSeq_one_pos`), no internal zeros (2.2) (`pairSeq_noGap`), `∑ a_i + ∑ b_i = 1` (`sum_pairSeq`, `prob_before_add`), (2.4) `a₂ + b₂ ≤ a₁ + b₁` (`pairSeq_two_add_le`), and `h(y) − h(x) = ∑ i (a_i − b_i)` (`height_sub_eq_sum`).
- [FT93, Lemma 2.3], (2.5) from `i = 1`: `a_{i+1} ≤ a_i + a_{i+2}` for `i ≥ 1`, with no hypothesis (`pairSeq_succ_le_add`, [ACPP/Lemma23.lean](../MathProofs/PosetSharedMiddle/ACPP/Lemma23.lean)). [FT93, §4] proves it by three injections, and the Lean proof has the same three cases: moving `x` one place right or left, and, when the neighbours of `x` are both comparable to it, a map that keeps `x` in place and brings `y` one step closer. For the third, [FT93] shifts the elements above `x`; Lean uses promotion of the run between `x` and `y` ([ACPP/Promotion.lean](../MathProofs/PosetSharedMiddle/ACPP/Promotion.lean), injective by `PromSteps.inj`) followed by moving `y` one place left.
- The comparison of heights in [BFT95, Lemma 2.2], for finitely supported sequences satisfying (2.1)–(2.4), with (2.5) for `a` and (2.6) from `i = 1`: every packed pair with their parameters `B = ∑ b_i` and `ε = b₁/B` has height at most theirs (`IsPacked.seqHeight_le_of_isLCSeq`, [ACPP/PackingSeq.lean](../MathProofs/PosetSharedMiddle/ACPP/PackingSeq.lean)). A packed pair exists on every level, that is, when `B(1 + 2ε) ≤ 1` (`exists_isPacked`). [BFT95] takes Lemma 2.2 from [KS84] without proof; [KS84] was not consulted, and the Lean proof was written without it. Log-concavity gives `∑ i b_i ≤ B²/b₁ = B/ε`, the value for the packed `b`, and `a_i ≤ Bε(1+ε)^{i−1}`; then every tail sum `∑_{i≥j} a_i` is at least that of the packed `a` (at `j = k + 2` by (2.5) at `i = k`). The facts about log-concave sequences are in [ACPP/LogConcave.lean](../MathProofs/PosetSharedMiddle/ACPP/LogConcave.lean).
- `KSPacking` from `KSLogConcave` (`ksPacking_of_logConcave`, [ACPP/Packing.lean](../MathProofs/PosetSharedMiddle/ACPP/Packing.lean); the sequences are log-concave by `isLCSeq_pairSeq`, [ACPP/KSSeq.lean](../MathProofs/PosetSharedMiddle/ACPP/KSSeq.lean)).
- `BFTCaseB` from `KSLogConcave` (`bftCaseB_of_logConcave`, [ACPP/CaseB.lean](../MathProofs/PosetSharedMiddle/ACPP/CaseB.lean)). The published proof is a sketch, and [FT93, Thm 6.2] gives the same one (see below). The Lean proof: BFT's height bound `h(y) − h(x) ≤ 1 − 3b₁ + 2b₂` (`caseB_height_bound`), and an inequality for pairs of log-concave sequences, `one_third_le_of_isLCSeq` ([ACPP/CaseBIneq.lean](../MathProofs/PosetSharedMiddle/ACPP/CaseBIneq.lean)), which replaces the sketch's appeal to the techniques of [KS84] (not consulted) by a direct estimate. It reduces `B ≥ 1/3` to the one-variable fact that for `0 < ε ≤ 1/2` some `J` has `(1+ε)^J < 3(J−1)ε + ε² + 2ε³` (`exists_one_add_pow_lt`), proved by an exponential estimate on `(0, 1/25]` and eight chord/tangent certificates with exact rational endpoints on `[1/25, 1/2]`.
- `KahnLinial` from `KSLogConcave` (`kahnLinial_of_logConcave`, [ACPP/KahnLinial.lean](../MathProofs/PosetSharedMiddle/ACPP/KahnLinial.lean)). If `x < y`, then `P[f(y) < f(x)] = 0`, and `y < x` contradicts `h(x) ≤ h(y)` (`height_lt_of_lt`). For incomparable `x, y`, `h(x) ≤ h(y)` says `∑ i b_i ≤ ∑ i a_i`, and an inequality for log-concave sequences gives `B ≤ (1 − e⁻¹)(A + B)`, where `A = ∑ a_i` and `B = ∑ b_i` (`sum_le_one_sub_exp_mul`, [ACPP/KahnLinialSeq.lean](../MathProofs/PosetSharedMiddle/ACPP/KahnLinialSeq.lean)). With `d = a₁/A`: log-concavity of `a` gives `A(a₁ − a₂) ≤ a₁²` (`IsLCSeq.mul_sub_le_sq`), so (2.1) and (2.4) give `b₂ ≤ (1 + d) b₁`, and log-concavity of `b` gives `b_i ≤ b₁(1 + d)^{i−1}`. With `∑ i a_i ≤ A²/a₁ = A/d` (`IsLCSeq.sum_mul_le_sq_div`), this yields `J d (A + B) ≤ A (1 + d)^J` for every `J`, and `J = ⌈1/d⌉` gives `(1 + d)^J ≤ e J d` (`exists_one_add_pow_le_exp_mul`, from `1 + t ≤ eᵗ`), so `A + B ≤ e A`. According to [FT93] and [BFT95], [KL91] proves Lemma 2.1 with the Brunn–Minkowski inequality; [KL91] was not consulted, and this proof uses no geometry.

**[PROVED, conditional on `AlexandrovFenchelStronglyIsomorphic`]** The Kahn–Saks inequality `KSLogConcave` (`ksLogConcave_of_alexandrovFenchelStronglyIsomorphic`, [ACPP/KahnSaks.lean](../MathProofs/PosetSharedMiddle/ACPP/KahnSaks.lean)), by the proof of [KS84] as [vHYZ, §3.1] (van Handel–Yan–Zeng, arXiv:2309.13434v2) recalls it. `AlexandrovFenchelStronglyIsomorphic` ([ACPP/StronglyIsomorphic.lean](../MathProofs/PosetSharedMiddle/ACPP/StronglyIsomorphic.lean)) says: for every `m ≥ 1` and all polytopes `K, L ⊆ ℝ^m` (convex hulls of finite nonempty sets) with nonempty interior that are strongly isomorphic (`dim F(K, u) = dim F(L, u)` for every direction `u ≠ 0`, where `F(K, u)` is the face of `K` on which `⟨u, ·⟩` is largest and `dim` is the dimension of its affine hull), and all reals `V_0, …, V_m` with `vol(aK + bL) = ∑_j C(m, j) a^{m−j} b^j V_j` for all `a, b > 0`, `V_{j−1} V_{j+1} ≤ V_j²` for `1 ≤ j ≤ m − 1`. This is the Alexandrov–Fenchel inequality [CP22, Thm 6.2] (Chan–Pak, arXiv:2203.01533v1) for `A = K`, `B = L` and the other bodies among `K`, `L`, in the case of two strongly isomorphic polytopes with nonempty interior ([CP22, §6.2]; [SvH19, §5]). It does not assert that the `V_j` exist. It follows from `AlexandrovFenchelTwoBodies` ([ACPP/AlexandrovFenchel.lean](../MathProofs/PosetSharedMiddle/ACPP/AlexandrovFenchel.lean); Minkowski's theorem on mixed volumes and the Alexandrov–Fenchel inequality, [CP22, Thms 6.1, 6.2] with `r = 2` and `V_j = V(K[m−j], L[j])`), because the coefficients of a volume polynomial are unique (`alexandrovFenchelStronglyIsomorphic_of_twoBodies`).

- With no hypothesis ([ACPP/OrderSlice.lean](../MathProofs/PosetSharedMiddle/ACPP/OrderSlice.lean), [ACPP/ChainVolume.lean](../MathProofs/PosetSharedMiddle/ACPP/ChainVolume.lean), [ACPP/SliceVolume.lean](../MathProofs/PosetSharedMiddle/ACPP/SliceVolume.lean)), for distinct `x, y`, consider the slices `S_c = {t ∈ O_P : t_y − t_x = c}` of the order polytope, recorded by their coordinates in `P ∖ {y}` (`orderSlice`). Then:
  - `S_c` is compact and convex, `S_0` is nonempty, and so is `S_1` when `y ≰ x` (`isCompact_orderSlice`, `convex_orderSlice`, `zero_mem_orderSlice_zero`, `upperIndicator_mem_orderSlice_one`);
  - `(1 − c) S_0 + c S_1 = S_c` for `0 < c < 1` (`orderSlice_minkowski`);
  - `vol(S_c) = e(P) ∑_{k ≥ 1} c^{k−1}/(k−1)! · (1−c)^{n−k}/(n−k)! · a_k` (`volume_orderSlice`; cf. [KS84, (2.14)], [vHYZ, Lemma 3.2]). The proof cuts `S_c` into the cells of the linear extensions, maps each cell by a volume-preserving shear onto a product of two chains of coordinates, and uses the volume `vol(I)^m/m!` of a chain (`volume_chainSet`).

  [vHYZ] measure the slices by the Euclidean volume of the hyperplane, which is `√2` times the volume in these coordinates; a constant factor does not affect log-concavity.
- With no hypothesis, for incomparable `x, y` and `0 < c, c' < 1` ([ACPP/SlicePolytope.lean](../MathProofs/PosetSharedMiddle/ACPP/SlicePolytope.lean), [ACPP/StronglyIsomorphic.lean](../MathProofs/PosetSharedMiddle/ACPP/StronglyIsomorphic.lean)):
  - `S_0` and `S_1` are the convex hulls of their points with coordinates in `{0, 1}` (`orderSlice_eq_convexHull`): a point with a coordinate `v ∈ (0, 1)` is the midpoint of two points of the slice, obtained by moving all coordinates equal to `v` up and down by a small `δ` (`exists_levelShift_mem`), so it is not extreme, and the Krein–Milman theorem applies. So `S_c = (1 − c) S_0 + c S_1` is a polytope (`isPolytope_orderSlice`);
  - `S_c` has positive volume, so it lies in no hyperplane, and being convex it has nonempty interior (`interior_orderSlice_nonempty`);
  - `S_c` and `S_{c'}` are strongly isomorphic (`stronglyIsomorphic_orderSlice`), by [CP22, Lemma 6.18] (`stronglyIsomorphic_smul_add_smul`), which rests on `F(aK + bL, u) = a F(K, u) + b F(L, u)` (`normalFace_smul_add_smul`) and `aff′(aK + bL) = aff′ K + aff′ L` ([vHYZ, §4]; `vectorSpan_smul_add_smul`);
  - `a S_c + b S_{c'} = (a + b) S_{(ac + bc')/(a+b)}` for `a, b > 0` (`smul_orderSlice_add_smul`).
- With no hypothesis ([ACPP/Subdivision.lean](../MathProofs/PosetSharedMiddle/ACPP/Subdivision.lean), [ACPP/KahnSaks.lean](../MathProofs/PosetSharedMiddle/ACPP/KahnSaks.lean)): with `m = n − 1` and `W_j = e(P) a_{j+1}/m!`, `vol(S_c) = ∑_j C(m, j) (1 − c)^{m−j} c^j W_j` (`slice_sum_eq_bernstein`), so for `0 < ε < 1`, `vol(a S_ε + b S_{1−ε}) = ∑_i C(m, i) a^{m−i} b^i V_i(ε)` (`volume_smul_orderSlice_add_smul`), where `V_i(ε)` (`subdivCoeff`) is a polynomial in `ε` with `V_i(0) = W_i` (`sum_subdivCoeff`, `subdivCoeff_zero`).
- From `AlexandrovFenchelStronglyIsomorphic`, applied to `S_ε` and `S_{1−ε}`: `V_{j−1}(ε) V_{j+1}(ε) ≤ V_j(ε)²` for `0 < ε < 1`, so by continuity `W_{j−1} W_{j+1} ≤ W_j²` (`mul_le_sq_of_subdivCoeff`), which is `a_j a_{j+2} ≤ a_{j+1}²` (`pairSeq_mul_le_sq`). In these coordinates `W_j = V(K[m − j], L[j])` is [vHYZ, Lemma 3.2] (`N_k = (n − 1)! V(K[n − k], L[k − 1])` with `N_k = e(P) a_k`), but the proof does not need it. The same argument for the pair `(y, x)` gives the inequality for `b`. The inequality is not applied to `S_0` and `S_1` themselves, since `S_1` lies in the hyperplane `t_x = 0`.

**[PROVED]** The Brunn–Minkowski inequality and Minkowski's quadratic inequality, by the proof of K. Ball, *An elementary introduction to modern convex geometry* (Flavors of Geometry, MSRI Publications 31, 1997), Lecture 5:

- The one-dimensional Brunn–Minkowski inequality: for nonempty measurable `S, T ⊆ ℝ`, `0 ≤ θ ≤ 1` and any `U ⊇ (1 − θ)S + θT`, the outer measure of `U` is at least `(1 − θ)|S| + θ|T|` (`brunnMinkowski_line`, [ACPP/PrekopaLeindler.lean](../MathProofs/PosetSharedMiddle/ACPP/PrekopaLeindler.lean); compact sets first, then inner regularity).
- The one-dimensional Prékopa–Leindler inequality ([Ball, Thm 5.4] for `n = 1`), for measurable `f, g, h : ℝ → [0, ∞]` with `f, g` bounded and `0 < θ < 1`: if `h((1 − θ)x + θy) ≥ f(x)^{1−θ} g(y)^θ`, then `∫ h ≥ (∫ f)^{1−θ} (∫ g)^θ` (`prekopaLeindler_line`; normalised to `sup f = sup g = 1`, level sets, the layer-cake formula and the AM–GM inequality).
- The multiplicative Brunn–Minkowski inequality [Ball, (5.1)]: `vol(C) ≥ vol(A)^{1−θ} vol(B)^θ` for compact `A, B ⊆ ℝⁿ` and measurable `C ⊇ (1 − θ)A + θB`, by induction on `n`, slicing along the first coordinate (`brunnMinkowski_mul`, [ACPP/BrunnMinkowski.lean](../MathProofs/PosetSharedMiddle/ACPP/BrunnMinkowski.lean)); and the Brunn–Minkowski inequality [Ball, Thm 5.2] for nonempty compact sets, `vol((1 − θ)A + θB)^{1/n} ≥ (1 − θ) vol(A)^{1/n} + θ vol(B)^{1/n}` (`brunnMinkowski`), `vol(A + B)^{1/n} ≥ vol(A)^{1/n} + vol(B)^{1/n}` (`brunnMinkowski_add`) and, in the plane, [CP22, Thm 6.16] (`brunnMinkowski_plane`).
- Minkowski's quadratic inequality for the coefficients of `vol(aK + bL) = ∑_j C(m, j) a^{m−j} b^j V_j`, for convex bodies `K, L ⊆ ℝ^m`, `m ≥ 2` ([ACPP/MinkowskiQuadratic.lean](../MathProofs/PosetSharedMiddle/ACPP/MinkowskiQuadratic.lean)): `V_0 V_2 ≤ V_1²` if `K` has nonempty interior (`minkowskiQuadratic`) and `V_{m−2} V_m ≤ V_{m−1}²` if `L` has (`minkowskiQuadratic_symm`); so, for two bodies with nonempty interior, all the inequalities `V_{j−1} V_{j+1} ≤ V_j²` when `m ≤ 3` (`mul_le_sq_of_le_three`). By Brunn–Minkowski, `vol(K + tL)^{1/m}` is concave in `t > 0`, and a positive polynomial `P(t) = ∑_j C(m, j) t^j V_j` with `P^{1/m}` concave on `(0, ∞)` has `V_0 V_2 ≤ V_1²` (`binomPoly_mul_le_sq`): `P^{1/m}` lies above its chords from `(0, P(0)^{1/m})` and below its tangent there, and comparing the coefficients of `t` and `t²` gives the inequality. This is how [CP22, proof of Lemma 6.17] derives the case `m = 2` from Brunn–Minkowski, with the comparison of coefficients in place of the difference of (6.13) and (6.14). [SvH19, §1]: the cases `n = 2, 3` of the Alexandrov–Fenchel inequality "can be derived from the Brunn-Minkowski inequality, as was already shown by Minkowski himself [15, p. 261]. However, this approach only yields special cases of Theorem 1.1 in higher dimension."
- Hence `AlexandrovFenchelStronglyIsomorphic` is equivalent to `AlexandrovFenchelStronglyIsomorphicInner`, the same statement for `2 ≤ j ≤ m − 2` only (`alexandrovFenchelStronglyIsomorphic_of_inner`, `AlexandrovFenchelStronglyIsomorphic.inner`), and `headline_of_alexandrovFenchelStronglyIsomorphicInner` gives `Headline` from it.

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
| `PosetSharedMiddle/ACPP/Defs` | ACPP v2's definitions and statements: BFT triples, Cases A–D, `p(i, j)`, `a₁, a₂, a₃, S, R`, `S`-dependent events, `q_m`, `η_D`, displacements; the four hypotheses of `headline_of_cited`, and `KSPacking`, `KSLogConcave`, `BFTCaseB`, `BFTCrossProduct`; Corollary 2.2, Lemmas 2.4, 3.1, 3.2, 4.1, 4.2, Theorem 1.3 as `Prop`s |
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
| `PosetSharedMiddle/ACPP/LogConcave` | Log-concave sequences without internal zeros (`IsLCSeq`): `mul_tail_le`, `sum_mul_le`, `le_geom`, `sum_mul_ge_of_le_geom`; tail sums `tailSum` |
| `PosetSharedMiddle/ACPP/CaseBIneq` | `exists_one_add_pow_lt` (the one-variable certificate) and `one_third_le_of_isLCSeq`, the sequence inequality behind Case B |
| `PosetSharedMiddle/ACPP/Shift` | `LinExt.exists_moveRight`: moving an element past a run of elements incomparable to it |
| `PosetSharedMiddle/ACPP/PairSeq` | `pairSeq x y i = P[f(y) − f(x) = i]`; its sums, `height_sub_eq_sum`, (2.2) `pairSeq_noGap`, `pairSeq_one_pos`, (2.4) `pairSeq_two_add_le` |
| `PosetSharedMiddle/ACPP/Promotion` | Promotion of a run of a linear extension (`PromSteps`): positions, fixed points, existence, injectivity (`PromSteps.inj`) |
| `PosetSharedMiddle/ACPP/Lemma23` | [FT93, Lemma 2.3] (`pairSeq_succ_le_add`), with `prob_promote` |
| `PosetSharedMiddle/ACPP/KSSeq` | `isLCSeq_pairSeq`: the distance sequences are `IsLCSeq`, given `KSLogConcave` |
| `PosetSharedMiddle/ACPP/PackingSeq` | `exists_isPacked`; the comparison of heights in [BFT95, Lemma 2.2], with (2.5)–(2.6) from `i = 1` (`IsPacked.seqHeight_le`, `IsPacked.seqHeight_le_of_isLCSeq`) |
| `PosetSharedMiddle/ACPP/Packing` | `ksPacking_of_logConcave` |
| `PosetSharedMiddle/ACPP/CaseB` | `caseB_height_bound`, `bftCaseB_of_logConcave` |
| `PosetSharedMiddle/ACPP/KahnLinialSeq` | `one_add_pow_le_exp_mul`, `exists_one_add_pow_le_exp_mul` (`(1 + d)^J ≤ e J d` for `J = ⌈1/d⌉`), `IsLCSeq.mul_sub_le_sq`, and `sum_le_one_sub_exp_mul`, the sequence inequality behind Lemma 2.1 |
| `PosetSharedMiddle/ACPP/KahnLinial` | `kahnLinial_of_logConcave` |
| `PosetSharedMiddle/ACPP/AlexandrovFenchel` | `IsConvexBody`; the statement `AlexandrovFenchelTwoBodies` |
| `PosetSharedMiddle/ACPP/Subdivision` | `bernstein_coeff_eq`; `subdivPoly`, `subdivCoeff`, `sum_subdivCoeff`, `subdivCoeff_zero`, `mul_le_sq_of_subdivCoeff` |
| `PosetSharedMiddle/ACPP/StronglyIsomorphic` | `vectorSpan_smul_add_smul`; `normalFace`, `normalFace_smul_add_smul`; `StronglyIsomorphic`, `stronglyIsomorphic_smul_add_smul` ([CP22, Lemma 6.18]); `IsPolytope`; relabelling coordinates (`volume_image_funCongrLeft`, `StronglyIsomorphic.image`); the hypothesis `AlexandrovFenchelStronglyIsomorphic` and its transfer `AlexandrovFenchelStronglyIsomorphic.of_fintype`; `alexandrovFenchelStronglyIsomorphic_of_twoBodies` |
| `PosetSharedMiddle/ACPP/ChainVolume` | `lowerCount`; null hyperplanes (`volume_eq_add_eq_zero`, `volume_not_injective`); `volume_chainSet` (`vol(S)^m/m!`); `measurePreserving_shear`; `volume_subtype_prod` |
| `PosetSharedMiddle/ACPP/OrderSlice` | `orderPolytope`, `sliceExt`, `orderSlice`; compactness, convexity, nonemptiness; `orderSlice_minkowski` |
| `PosetSharedMiddle/ACPP/SliceVolume` | The cells `sliceCell`, `sliceCell_eq_preimage`, `volume_sliceCell`; `volume_orderSlice` |
| `PosetSharedMiddle/ACPP/SlicePolytope` | `exists_levelShift_mem`, `orderSlice_eq_convexHull`, `isPolytope_orderSlice`, `interior_orderSlice_nonempty`, `stronglyIsomorphic_orderSlice`, `smul_orderSlice_add_smul` |
| `PosetSharedMiddle/ACPP/KahnSaks` | `slice_sum_eq_bernstein`, `volume_smul_orderSlice_add_smul`, `pairSeq_mul_le_sq`, `ksLogConcave_of_alexandrovFenchelStronglyIsomorphic`, `ksLogConcave_of_alexandrovFenchel` |
| `PosetSharedMiddle/ACPP/PrekopaLeindler` | `brunnMinkowski_line_of_isCompact`, `brunnMinkowski_line`; `lintegral_eq_lintegral_volume_lt`, `prekopaLeindler_line_normalized`, `prekopaLeindler_line` |
| `PosetSharedMiddle/ACPP/BrunnMinkowski` | `brunnMinkowski_mul`, `brunnMinkowski`, `brunnMinkowski_add`, `brunnMinkowski_plane` |
| `PosetSharedMiddle/ACPP/MinkowskiQuadratic` | `binomPoly`, `nonneg_of_binomPoly_nonneg`, `binomPoly_mul_le_sq`; `minkowskiQuadratic`, `minkowskiQuadratic_symm`, `mul_le_sq_of_first_or_last`, `mul_le_sq_of_le_three`; the hypothesis `AlexandrovFenchelStronglyIsomorphicInner`, `alexandrovFenchelStronglyIsomorphic_of_inner`, `AlexandrovFenchelStronglyIsomorphic.inner` |
| `PosetSharedMiddle/Main` | `components`, `headline_of_acppParametric`, `headline_of_cited`, `citedInputs_of_bft`, `headline_of_bft`, `bftCaseDIneq`, `headline_of_kahnLinial_packing_caseB`, `headline_of_kahnLinial_packing_logConcave`, `headline_of_kahnLinial_logConcave`, `headline_of_logConcave`, `headline_of_alexandrovFenchelStronglyIsomorphic`, `headline_of_alexandrovFenchel`, `headline_of_alexandrovFenchelStronglyIsomorphicInner`, `headline_bound_lt_half` |

## The exact remaining gap

`Headline` follows from one statement (`headline_of_alexandrovFenchelStronglyIsomorphicInner`), stated in `ACPP/MinkowskiQuadratic.lean`:

- `AlexandrovFenchelStronglyIsomorphicInner` (the Alexandrov–Fenchel inequality [CP22, Thm 6.2] for two strongly isomorphic polytopes with nonempty interior, for the inner indices): for every `m ≥ 1`, all polytopes `K, L ⊆ ℝ^m` with nonempty interior such that `dim F(K, u) = dim F(L, u)` for every `u ≠ 0`, and all reals `V_0, …, V_m` with `vol(aK + bL) = ∑_j C(m, j) a^{m−j} b^j V_j` for all `a, b > 0`, `V_{j−1} V_{j+1} ≤ V_j²` for `2 ≤ j ≤ m − 2`.

For `m ≤ 3` there is no such `j`. It is `AlexandrovFenchelStronglyIsomorphic` without the indices `j = 1` and `j = m − 1`, which Lean proves for any two convex bodies with nonempty interior (Minkowski's quadratic inequality, `mul_le_sq_of_first_or_last`); so the two are equivalent (`alexandrovFenchelStronglyIsomorphic_of_inner`, `AlexandrovFenchelStronglyIsomorphic.inner`), and the previous remaining hypothesis is also sufficient (`headline_of_alexandrovFenchelStronglyIsomorphic`, stated in `ACPP/StronglyIsomorphic.lean`):

- `AlexandrovFenchelStronglyIsomorphic` (the Alexandrov–Fenchel inequality [CP22, Thm 6.2] for two strongly isomorphic polytopes with nonempty interior): for every `m ≥ 1`, all polytopes `K, L ⊆ ℝ^m` with nonempty interior such that `dim F(K, u) = dim F(L, u)` for every `u ≠ 0`, and all reals `V_0, …, V_m` with `vol(aK + bL) = ∑_j C(m, j) a^{m−j} b^j V_j` for all `a, b > 0`, `V_{j−1} V_{j+1} ≤ V_j²` for `1 ≤ j ≤ m − 1`.

It follows from the hypothesis before it (`alexandrovFenchelStronglyIsomorphic_of_twoBodies`), which is therefore also sufficient (`headline_of_alexandrovFenchel`):

- `AlexandrovFenchelTwoBodies` (Minkowski's theorem on mixed volumes and the Alexandrov–Fenchel inequality, for two convex bodies, [CP22, Thms 6.1, 6.2]): for every `m ≥ 1` and all convex bodies `K, L ⊆ ℝ^m`, there are reals `V_0, …, V_m` with `vol(aK + bL) = ∑_j C(m, j) a^{m−j} b^j V_j` for all `a, b > 0` and `V_{j−1} V_{j+1} ≤ V_j²` for `1 ≤ j ≤ m − 1`.

`AlexandrovFenchelStronglyIsomorphic` implies the hypothesis of `headline_of_logConcave` (`ksLogConcave_of_alexandrovFenchelStronglyIsomorphic`):

- `KSLogConcave` (the Kahn–Saks inequality, [KS84], as [FT93, Thm 2.4] states it): for incomparable `x, y` and every `i ≥ 1`, `a_i a_{i+2} ≤ a_{i+1}²` and `b_i b_{i+2} ≤ b_{i+1}²`, where `a_i = P[f(y) − f(x) = i]` and `b_i = P[f(x) − f(y) = i]`.

The earlier forms remain proved: `headline_of_logConcave` from `KSLogConcave`, `headline_of_kahnLinial_logConcave` from `KahnLinial` and `KSLogConcave`, `headline_of_kahnLinial_packing_caseB` from `KahnLinial`, `KSPacking` and `BFTCaseB`, and `headline_of_bft`, which also takes `BFTCrossProduct`. In them:

- `KahnLinial` (ACPP Lemma 2.1, cited from [KL91], [AK25a]): for distinct `x, y` with `h(x) ≤ h(y)`, `P[f(y) < f(x)] ≤ 1 − e⁻¹`. Proved from `KSLogConcave` (`kahnLinial_of_logConcave`).

- `KSPacking` (the packing lemma of Kahn and Saks, [KS84, §3]; [BFT95, Lemmas 2.1–2.2]), for posets, in the form in which ACPP's (A.5) applies it: for incomparable `x, y` with `B = P[f(y) < f(x)] ≤ 67/242`, some packed pair with parameters `B` and `ε = P[f(x) = f(y) + 1]/B` has height at most `h(y) − h(x)`. Proved from `KSLogConcave` (`ksPacking_of_logConcave`).
- `BFTCaseB` ([BFT95, Thm 4.2]): a BFT triple in Case B has `P[f(y) < f(x)] ≥ 1/3`. Proved from `KSLogConcave` (`bftCaseB_of_logConcave`).
- `BFTCrossProduct` ([BFT95, Thm 3.2]: `p(1,1) p(2,2) ≤ p(1,2) p(2,1)` for distinct `x, y, z`). Proved (`bftCrossProduct`).

These are results from the literature that the proofs of the four statements of `headline_of_cited` cite. Compared with those four:

- `KahnLinial` is proved from `KSLogConcave`.
- `BFTCasesAB` is proved from `KSLogConcave`: Case A outright, Case B from `KSLogConcave`.
- `BFTCaseDIneq` is proved (`bftCaseDIneq`).
- `ACPPLemma23` is proved from `KahnLinial` and `KSPacking` (`acppLemma23_of_packing`), hence from `KSLogConcave`.

`KSLogConcave` implies `KahnLinial`, `KSPacking` and `BFTCaseB`, so as a formula it is not weaker than these, and the new statements imply the old ones; in particular `KSLogConcave` and `KahnLinial ∧ KSLogConcave`, the hypotheses of `headline_of_logConcave` and `headline_of_kahnLinial_logConcave`, are equivalent. What is smaller is the mathematics left unformalized: ACPP's Appendix A, [BFT95, §§2, 3, 5, 6, Thms 4.1 and 4.2], [BFT95, Lemma 2.2] in the corrected form, [FT93, Lemma 2.3] and ACPP's Lemma 2.1 are now kernel-checked, and only one published theorem remains. [BFT95, Thm 4.2], whose published proof is a sketch, the packing lemma, whose sequence form [BFT95, Lemma 2.2] is false as printed, and the Kahn–Linial bound are no longer hypotheses. In the same way, `AlexandrovFenchelStronglyIsomorphic` implies `KSLogConcave`, so as a formula it is not weaker; what is smaller is again the mathematics left unformalized. The argument of [KS84] is now kernel-checked: the slices of the order polytope, their Minkowski combinations and their volumes, and the passage from the slices at `0` and `1` to the slices at `ε` and `1 − ε`, which are strongly isomorphic polytopes with nonempty interior, and back by the limit `ε → 0`. `AlexandrovFenchelStronglyIsomorphic` is implied by `AlexandrovFenchelTwoBodies`, so it is not stronger as a formula, and it is a special case: it concerns only strongly isomorphic polytopes with nonempty interior, and it does not assert Minkowski's theorem, since the coefficients of the volume polynomials it is applied to are computed in Lean. What remains is one case of a classical theorem of convex geometry. In [CP22] it is the first step of the proof of Thm 6.2: Thm 6.15 for simple strongly isomorphic polytopes (the combinatorial atlas, with the mixed volumes of [CP22, §6.2] and the planar Brunn–Minkowski inequality, [CP22, §6.6]), and from there the strongly isomorphic polytopes that are not simple, by a perturbation whose details [CP22] omits. Mathlib at the pinned commit has no mixed volumes, no Alexandrov–Fenchel inequality and no Brunn–Minkowski inequality. The Brunn–Minkowski inequality is now proved here ([Ball, Lecture 5]), and with it the first and last indices of `AlexandrovFenchelStronglyIsomorphic`; what remains is `AlexandrovFenchelStronglyIsomorphicInner`, which asserts strictly less, nothing at all in dimension at most 3. For `m ≥ 4` it asks for the Alexandrov–Fenchel inequality `V(K, L, C)² ≥ V(K, K, C) V(L, L, C)` with `C` made of `m − j − 1 ≥ 1` copies of `K` and `j − 1 ≥ 1` copies of `L`, which in [CP22] come from the induction on the dimension in Thm 6.15, through the hyperbolicity of mixed volume matrices, from Lemma 6.17. No proof of the Kahn–Saks inequality that avoids the Alexandrov–Fenchel inequality is known to us ([CP22, §7.2]; [vHYZ, §1]).

### Checking the transcriptions

If a hypothesis were stated more strongly than its source, the conditional theorems could be vacuous. `KahnLinial` and the four statements of `headline_of_cited` are checked against ACPP v2, read verbatim (arXiv PDF, SHA-256 `0ef795da…0890332`; `VERIFY-318.md` Part II). `KSPacking`, `BFTCaseB` and `BFTCrossProduct` are checked against the published [BFT95] (`VERIFY-318.md` Part III), and `BFTCrossProduct`, Fishburn's inequality and Lemma 3.5 again before they were proved (Part IV). `KSLogConcave` and [FT93, Lemma 2.3] are checked against [FT93, §2], read on the scanned pages; [KS84] itself was not consulted (`VERIFY-318.md` Part V). `KahnLinial` and `KSLogConcave` were checked again, against ACPP v2, Lemma 2.1 and [FT93, Thm 2.4], before `kahnLinial_of_logConcave` was proved (`VERIFY-318.md` Part VI). A brute-force check over all naturally labelled posets on 2–4 elements and 1,500 random posets on 5–7 elements found no counterexample to `KSLogConcave` (143,462 instances, in exact integer arithmetic) or `KahnLinial` (26,427 instances, in floating point) (`VERIFY-318.md` §V.9). `AlexandrovFenchelTwoBodies` is checked against [CP22, §6.1, Thms 6.1, 6.2] (arXiv:2203.01533v1, SHA-256 `0a72f940…ef502921`), with convex bodies as defined in [SvH22, §1.1] (Shenfeld–van Handel, arXiv:2011.04059v2); the construction of `K`, `L` and the volume identity against [vHYZ, §3.1, Def. 3.1, Lemma 3.2] (arXiv:2309.13434v2, SHA-256 `ca6292be…11cd0e16`) (`VERIFY-318.md` Part VII). `AlexandrovFenchelStronglyIsomorphic` and its definitions are checked against [CP22, §6.2, Lemma 6.18, proof of Thm 6.2], [SvH19, §5] (Shenfeld–van Handel, arXiv:1811.08710v4, SHA-256 `26771ca4…1bcfb781`), [SvH22, §2.1.1, (2.2)] and [vHYZ, §4] (`VERIFY-318.md` Part VIII). `AlexandrovFenchelStronglyIsomorphicInner` is `AlexandrovFenchelStronglyIsomorphic` with the index range `2 ≤ j ≤ m − 2` in place of `1 ≤ j ≤ m − 1`. The Brunn–Minkowski and Prékopa–Leindler statements are checked against [Ball, Lecture 5, Thms 5.2, 5.4, (5.1) and the proof of Thm 5.4] (SHA-256 `e39f47bc…5456a101`) and [CP22, Thm 6.16], and Minkowski's quadratic inequality against [CP22, proof of Lemma 6.17], [SvH19, §1, proof of Thm 5.2] and [SvH22, §14] (`VERIFY-318.md` Part IX).

[BFT95, Lemma 2.2], read literally, is false. A pair of sequences satisfies (2.1)–(2.6) as printed, with `B = 1/4` and `ε = 1/2`, and has height `0`, below the height `47/32` of the packed pair with these parameters (`VERIFY-318.md` Part III). Conditions (2.5) and (2.6) are printed for `i ≥ 2` only, and the counterexample violates the log-concavity (2.6) at `i = 1`. Requiring (2.6) also at `i = 1` is not enough: `a = (1/4, 1/2)`, `b = (1/4)` satisfies (2.1)–(2.6) as printed and (2.6) at `i = 1`, with `B = 1/4` and `ε = 1`, and has height `1 < H(1/4, 1) = 9/8`; it violates (2.5) at `i = 1`. For the sequences of a poset, (2.5) and (2.6) hold from `i = 1` ([FT93, Lemma 2.3, Thm 2.4], after [KS84]), which excludes both examples. So `KSPacking` is stated for posets, as ACPP's (A.5) and [BFT95, §6] apply it, and not for sequences; and for `B ≤ 67/242`, the range of Appendix A, where [BFT95] allow `B ≤ 1/3`. With (2.5) and (2.6) required from `i = 1`, Lemma 2.2 holds for finitely supported sequences with `B(1 + 2ε) ≤ 1`, for instance with `B ≤ 1/3` (`exists_isPacked`, `IsPacked.seqHeight_le_of_isLCSeq`), which settles the question left open in `VERIFY-318.md` Part III. When `B(1 + 2ε) > 1` no packed pair exists, since a packed pair has `1 − B = ∑ a_i ≥ a₁ + a₂ ≥ 2Bε`. `KSPacking` follows from it and `KSLogConcave` (`ksPacking_of_logConcave`).

## Finite regressions

`research/reports/2026-12-07-poset-shared-middle-budget/replay.py` checks finitely many instances of the proved theorems, and Lean proves each one in general:

- `F · #{a ≺ b ≺ c} ≥ #ext`, for every feasible triple of each of the 5228 naturally labelled posets on 3–6 elements (every isomorphism type occurs), is `shared_middle_count`, which holds for all finite posets.
- The block conditions `A ∩ B = ∅` and `|A ∪ B| ≤ D` are the budget `n₁ + o₁ ≤ π(b)` in `chain_count`.
- The 5,151 inequalities `C(d+s, s) C(2d−s, d−s) ≤ F(d)` for `d ≤ 100` are `f_mul_le_F`, for all `d`.
- The rational constants serve `margin_case_C` and `margin_correction`. Their √5 bounds are `sqrt_five_gt` (`2236/1000`, the replay's `559/250`) and `sqrt_five_lt` (`7/3`, in place of the replay's `9/4`).

No separate finite certificate is needed.
