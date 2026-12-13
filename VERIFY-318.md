# VERIFY-318: bounded-range poset balance, shared middle-anchor budget

PR #318, "Strengthen the bounded-range poset balance margin". Branch: `brian/poset-shared-middle-budget-20261207`. Report: `research/reports/2026-12-07-poset-shared-middle-budget/`.

## Verdict history

| Date | Lane | Head examined | Verdict |
|---|---|---|---|
| 2026-12-09 | `math-verify-318` | `3c244ca7e` | **FAIL headline bar.** The lane brief of `math-formalize-318` summarizes the result as: "3 Lean files hold numerical ingredients only, no poset margin statement; builds/axioms/PDF passed." That lane's own report was never committed: no `VERIFY-318.md` existed on any ref on 2026-12-10. So this one-line summary is the only record of it, and it is kept here unchanged. |
| 2026-12-10 | `math-formalize-318` | `3aa0c35ea`; the Lean sources are final as of `45714a532` | **PARTIAL.** The definitions and the headline statement are in Lean. All four new ingredients of the PR are kernel-checked: the shared middle-anchor budget, the marked-path bound, the first-vertex bound and the margin arithmetic. So is the reduction `ACPPParametric → Headline`. The headline itself is **not** proved: it rests on `ACPPParametric`, the unformalized argument of Aires–Chan–Pak–Panova v2, §§2–4, stated in Lean as an explicit hypothesis (§I.13). Report: Part I. |
| 2026-12-10 | `math-formalize2-318` | `bf755a81c` (Lean sources final; the report commit follows) | **PARTIAL.** Master is merged in (`7f1aef190`) and CI is green. The argument of ACPP v2, §§2–4 is now formalized: `ACPPParametric` is proved from four explicit statements, `CitedInputs` (Lemma 2.1, [BFT95, Thms 4.1, 4.2], and the Case D inequalities (2.1)–(2.2), all cited by ACPP without proof) and `ACPPLemma23` (ACPP's Lemma 2.3, proved in its Appendix A). This hypothesis is strictly smaller than `ACPPParametric`, and `Headline` is proved from it (`headline_of_cited`). `Headline` itself is still **not** proved. Report: Part II. |
| 2026-12-10 | `math-formalize3-318` | `760278068` (Lean sources final; the report commit follows) | **PARTIAL.** Master is merged in again (`dabf5c365`). Three of the four hypotheses of `headline_of_cited` are now proved from results that their proofs in the literature cite: `ACPPLemma23` from Lemma 2.1 and the packing lemma of Kahn and Saks (ACPP's Appendix A, with [BFT95, §§2, 6]); Case A of `BFTCasesAB` outright ([BFT95, Thm 4.1]); and `BFTCaseDIneq` from [BFT95, Thm 3.2] ([BFT95, §5]), of whose three inequalities two are proved outright. `Headline` follows from four results that are not formalized, `KahnLinial`, `KSPacking`, `BFTCaseB` and `BFTCrossProduct` (`headline_of_bft`). `Headline` itself is still **not** proved. [BFT95, Lemma 2.2] is false as printed; the poset form that the proofs use is not refuted (§III.3). Report: Part III. |
| 2026-12-10 | `math-formalize4-318` | `b953381e5` (Lean sources final; the report commit follows) | **PARTIAL.** [BFT95, Thm 3.2] (`BFTCrossProduct`) is proved (`bftCrossProduct`), with Fishburn's inequality ([BFT95, Thm 3.4], which BFT cite without proof), [BFT95, Lemma 3.5] and the inequality (\*\*) of [BFT95, §3]. So the Case D inequalities hold outright (`bftCaseDIneq`), and `Headline` follows from three results from the literature that are not formalized: `KahnLinial`, `KSPacking` and `BFTCaseB` (`headline_of_kahnLinial_packing_caseB`). `Headline` itself is still **not** proved. Report: Part IV. |
| 2026-12-10 | `math-formalize5-318` | `6d799c17c` (Lean sources final; the report commit follows) | **PARTIAL.** The packing lemma (`KSPacking`) and [BFT95, Thm 4.2] (`BFTCaseB`) are proved from the Kahn–Saks inequality (`KSLogConcave`, [FT93, Thm 2.4]), with a complete proof of Thm 4.2 in place of the published sketch. [FT93, Lemma 2.3] and the comparison of heights in [BFT95, Lemma 2.2], for finitely supported sequences under the conditions that hold for posets, are proved outright. `Headline` follows from two published theorems that are not formalized, `KahnLinial` and `KSLogConcave` (`headline_of_kahnLinial_logConcave`). Since `KSLogConcave` implies `KSPacking` and `BFTCaseB`, this hypothesis is not weaker as a formula; what is smaller is the unformalized mathematics (§V.11). `Headline` itself is still **not** proved. Report: Part V. |
| 2026-12-10 | `math-formalize6-318` | `d42e6c560` (Lean sources final; the report commit follows) | **PARTIAL.** Lemma 2.1 of ACPP, the Kahn–Linial bound (`KahnLinial`), is proved from the Kahn–Saks inequality (`kahnLinial_of_logConcave`), by an argument on the distance sequences of a pair; the bound `1 − e⁻¹` for log-concave sequences that it rests on is proved outright. `Headline` follows from one published theorem that is not formalized, `KSLogConcave` (`headline_of_logConcave`). As a formula this hypothesis is equivalent to the pair `KahnLinial`, `KSLogConcave` of Part V; what is smaller is the unformalized mathematics, one published theorem instead of two (§VI.11). `Headline` itself is still **not** proved. Report: Part VI. |
| 2026-12-10 | `math-formalize7-318` | `a273e816f` (Lean sources final; the report commit follows) | **PARTIAL.** The Kahn–Saks inequality (`KSLogConcave`) is proved from Minkowski's theorem on mixed volumes and the Alexandrov–Fenchel inequality for two convex bodies (`AlexandrovFenchelTwoBodies`, [CP22, Thms 6.1, 6.2]; `ksLogConcave_of_alexandrovFenchel`), following the account of the proof of [KS84] in [vHYZ, §3.1]. The slices of the order polytope, their Minkowski combinations and their volumes, from which [vHYZ, Lemma 3.2] follows, are proved outright. `Headline` follows from `AlexandrovFenchelTwoBodies` alone (`headline_of_alexandrovFenchel`). As a formula this hypothesis is not weaker than `KSLogConcave`, which it implies; what is smaller is the unformalized mathematics, two classical theorems of convex geometry for two bodies in place of the Kahn–Saks inequality (§VII.11). `Headline` itself is still **not** proved. Report: Part VII. |
| 2026-12-10 | `math-formalize8-318` | `83b6816aa` (Lean sources final; the report commit follows) | **PARTIAL.** The Kahn–Saks inequality is proved from the Alexandrov–Fenchel inequality for two strongly isomorphic polytopes with nonempty interior (`AlexandrovFenchelStronglyIsomorphic`, a case of [CP22, Thm 6.2] stated for given coefficients; `ksLogConcave_of_alexandrovFenchelStronglyIsomorphic`). It is applied to the slices of the order polytope at `ε` and `1 − ε`, which are proved to be such polytopes (with [CP22, Lemma 6.18]), and the limit `ε → 0` gives the inequality for the slices at `0` and `1`. `Headline` follows from `AlexandrovFenchelStronglyIsomorphic` alone (`headline_of_alexandrovFenchelStronglyIsomorphic`). This hypothesis is implied by `AlexandrovFenchelTwoBodies` (`alexandrovFenchelStronglyIsomorphic_of_twoBodies`) and asserts strictly less: polytopes in place of convex bodies, and not Minkowski's theorem (§VIII.11). `Headline` itself is still **not** proved. Report: Part VIII. |
| 2026-12-10 | `math-formalize9-318` | `8bcdc440b` (Lean sources final; the report commit follows) | **PARTIAL.** The Brunn–Minkowski inequality is proved in `ℝⁿ` by Ball's proof, through the one-dimensional Prékopa–Leindler inequality (`brunnMinkowski`, `prekopaLeindler_line`), and from it Minkowski's quadratic inequality for the coefficients of `vol(aK + bL)`, for any two convex bodies with nonempty interior (`minkowskiQuadratic`, `minkowskiQuadratic_symm`). These are the inequalities of `AlexandrovFenchelStronglyIsomorphic` for the first and last indices, so it is equivalent to its inequalities for `2 ≤ i ≤ n − 2`, `AlexandrovFenchelStronglyIsomorphicInner`, which asserts strictly less, and nothing in dimension at most 3 (§IX.11). `Headline` follows from `AlexandrovFenchelStronglyIsomorphicInner` alone (`headline_of_alexandrovFenchelStronglyIsomorphicInner`). `Headline` itself is still **not** proved. Report: Part IX. |
| 2026-12-10 | `math-formalize10-318` | `9106a068b` (Lean sources final; the report commit follows) | **PARTIAL.** Minkowski's theorem is proved for two polytopes (`minkowski_volume_smul_add_smul`), with nonnegative mixed-volume coefficients determined by the volumes (`mixedVolume`, `mixedVolume_unique`, `mixedVolume_unique_of_interior`) and `V(K, …, K) = vol(K)` (`mixedVolume_self`). The proof is by induction on the dimension, through finite faces and a decomposition into pyramids. `Headline` follows from the inner-index Alexandrov–Fenchel inequality for these mixed volumes (`headline_of_alexandrovFenchelMixedVolumeInner`). This hypothesis is equivalent to Part IX's `AlexandrovFenchelStronglyIsomorphicInner`; the unformalized mathematics is strictly smaller because the existence and identification of the coefficients are now proved (§X.11). `Headline` itself is still **not** proved. Report: Part X. |
| 2026-12-11 | `math-formalize11-318` | `f2cdf33df` (Lean sources final; the report commit follows) | **PARTIAL.** Mixed volumes are symmetric (`mixedVolume_symm`): exchanging the polytopes reflects the index. Lean uses this to prove that the inner-index Alexandrov–Fenchel inequality is equivalent to its lower half, `AlexandrovFenchelMixedVolumeInnerLower`, with `2 ≤ i` and `2i ≤ n` (`alexandrovFenchelMixedVolumeInner_of_lower`, `AlexandrovFenchelMixedVolumeInner.lower`). This asserts strictly less: it omits the upper inner indices in dimension at least 5. `Headline` follows from the lower half alone (`headline_of_alexandrovFenchelMixedVolumeInnerLower`). `Headline` itself is still **not** proved. Report: Part XI. |
| 2026-12-11 | `math-formalize12-318` | `a8e4560da` (Lean sources final; the report commit follows) | **PARTIAL.** Mixed volumes are translation invariant (`mixedVolume_add_singleton`), as are normal-face dimensions and strong isomorphism (`normalFace_add_singleton`, `StronglyIsomorphic.add_singleton`). Lean uses these to prove that the lower-half inner-index Alexandrov–Fenchel hypothesis is equivalent to its restriction `AlexandrovFenchelMixedVolumeInnerLowerCentered` to polytopes with `0` in their interiors (`alexandrovFenchelMixedVolumeInnerLower_of_centered`, `AlexandrovFenchelMixedVolumeInnerLower.centered`). This is a strictly smaller class of geometric instances. `Headline` follows from the centered lower half alone (`headline_of_alexandrovFenchelMixedVolumeInnerLowerCentered`). `Headline` itself is still **not** proved. Report: Part XII. |
| 2026-12-11 | `math-formalize13-318` | `2546981be` (Lean sources final as of `285bb452c`; the report commit follows) | **PARTIAL.** Mixed volumes are homogeneous (`mixedVolume_smul`): scaling the two polytopes multiplies `V(K[n − i], L[i])` by `r^{n−i} s^i`. Lean uses this to prove that the centered lower-half hypothesis is equivalent to its restriction `AlexandrovFenchelMixedVolumeInnerLowerUnitVolume` to polytopes of volume one (`alexandrovFenchelMixedVolumeInnerLowerCentered_of_unitVolume`, `AlexandrovFenchelMixedVolumeInnerLowerCentered.unitVolume`). This asserts strictly less: it adds that both polytopes have volume one. `Headline` follows from the volume-one hypothesis (`headline_of_alexandrovFenchelMixedVolumeInnerLowerUnitVolume`). The hypothesis was not discharged. As the increment that needs no mixed volumes, `ACPP/Hyperbolic.lean` proves the algebraic engine of the proof in [CP22]: hyperbolic matrices, with the three equivalent conditions of [CP22, Lem 3.5] and [SvH19, Lem 2.9]; the induction step of the local–global principle [CP22, Thm 3.4] for a vertex whose out-neighbors are sinks; and the two Perron–Frobenius facts that proof cites, which Mathlib does not have. It is not applied to mixed volumes and is on no route to `Headline`: the mixed volume matrix of [CP22, §6.3] and the perturbation and limit of [CP22, §6.5] are not formalized. 60 modules fresh-built and replayed, 256 axiom reports standard only, CI success ×3, paper 39 pages. `Headline` itself is still **not** proved. Report: Part XIII. |
| 2026-12-11 | `math-formalize14-318` | `9986f963d` (Lean sources final as of `94cbfb5b4`; the report commit follows) | **PARTIAL.** The hypothesis `AlexandrovFenchelMixedVolumeInnerLowerUnitVolume` was neither discharged nor reduced: the restriction that the proof of [CP22] would suggest, to simple polytopes, is justified there only by a perturbation and a limit whose details it omits, which is not formalized, and no other proved reduction was found. As the largest proved increment, three new modules formalize the part of [CP22, §6.2] that concerns faces: the support function (`ACPP/Support.lean`); the face of a face, the faces of strongly isomorphic polytopes ([CP22, Lemma 6.5]), projections, interiors and the existence of facets (`ACPP/Faces.lean`); and, for two polytopes, the mixed volumes through those of their faces ([CP22, Lemma 6.8], `mixedVolume_eq_sum_binomLift`) and the positivity of mixed volumes ([CP22, Lemma 6.3], `mixedVolume_pos_of_stronglyIsomorphic`, by induction on the dimension, not by monotonicity) (`ACPP/MixedVolumeRecursion.lean`). The induction step of Minkowski's theorem is factored into `minkowski_succ_decomposition` to this end; its statement is unchanged. None of this is connected to the inequality: the mixed volume matrix of [CP22, §6.3] is not formalized, so no new Alexandrov–Fenchel case is proved. 63 modules fresh-built and replayed, 305 axiom reports standard only, CI success ×3, paper 43 pages. `Headline` itself is still **not** proved. Report: Part XIV. |
| 2026-12-12 | `math-formalize15-318` | `2aa1f044e` (Lean sources final; the report commit follows) | **PARTIAL.** The hypothesis `AlexandrovFenchelMixedVolumeInnerLowerUnitVolume` was neither discharged nor reduced: the alternative route of the brief, through the perturbation passage of [CP22, §6.5], yields no smaller gap that is proved (§XIV.11), and no other proved reduction was found. As the largest proved increment, a new module `ACPP/Ridges.lean` formalizes the facts about ridges, the faces shared by two facets, on which the mixed volume matrix of [CP22, §6.3] is indexed: Lemma 6.6 of [CP22], the support of a facet toward a ridge (`support_normalFace_sub_smul`, `support_normalFace_eq_of_mem`); the fact that a ridge lies in exactly two facets, for any polytope with nonempty interior and without simplicity (`exists_second_facet`, `normalFace_eq_or_eq_of_subset_ridge`), which is the index set of the matrix; and that mixed volumes scale as volumes under a linear change of coordinates (`mixedVolume_image`, `mixedVolume_comp_smul_volume`). None of this is connected to the inequality: the matrix itself is not formalized, so no new Alexandrov–Fenchel case is proved. 64 modules fresh-built and replayed, 324 axiom reports standard only, CI success ×3 on the final sources, paper 46 pages. `Headline` itself is still **not** proved. Report: Part XV. |
| 2026-12-13 | `math-formalize16r-318` | `40e229dd0` (Lean sources final as of `666716c03`; the report commit follows) | **PARTIAL (Lean / mathematical bar: PASS — `Headline` proved unconditionally; sole remaining mechanical step: regenerate `paper.pdf` from updated `paper.tex` on a TeX-equipped host).** Discharges `AlexandrovFenchelMixedVolumeInnerLowerUnitVolume` completely and proves **`PosetSharedMiddle.headline : Headline` unconditionally** via seven new modules (`ACPP/MultiMixedVolume`, `SubspaceMixedVolume`, `FacetSystem`, `FacetRecursion`, `SimplePolytope`, `MixedVolumeMatrix`, `SimpleApproximation`): multi-polytope Minkowski's theorem & multilinear mixed volumes, frame-independent subspace mixed volumes, canonical unit facet normals & H-representations ([CP22, Lemma 6.7]), distinguished-polytope facet recursion & positivity ([CP22, Lemmas 6.3, 6.6, 6.8]) and proved facet-graph connectivity (`facetGraph_connected`), simple polytopes & open support perturbations ([CP22, Lemmas 6.4, 6.5]), the mixed volume matrix & hyperbolicity induction ([CP22, §6.3, Lemmas 6.9–6.14, 6.17, Thm 6.15], feeding `ACPP/Hyperbolic`), and generic H-representation simple refinement with simultaneous Minkowski smoothing (`exists_simple_refinement`, `tendsto_mixedVolume_add_smul`). All 71 modules fresh-built (`-DwarningAsError=true`) and independently replayed with `leanchecker` (exit 0; nonexistent-module control exit 1), 1,219 `#print axioms` reports (and 1,230 environment-wide `collectAxioms` checks) standard axioms `[propext, Classical.choice, Quot.sound]` only, zero forbidden constructs across all 71 files, zero new root or `open PosetSharedMiddle` name clashes across 994 public declarations, CI green (including two complete 71/71 from-scratch CI builds). `paper.tex` updated and all 401 `\lean{...}` names verified against fresh oleans; committed 46-page `paper.pdf` (`9a04ff1a…`) preserved as historical because `dominic` lacks LaTeX/Tectonic and standing rules prohibit unauthorized fresh installs. Report: Part XVI. |
| 2026-12-13 | `math-formalize16r-318` (resume, independent re-verification) | `1c8dcf34e` (PR #318 head, merged into `master` as `bf871a338`; Lean sources byte-identical to `666716c03` and to `master` `26614aa2e`) | **PASS.** `PosetSharedMiddle.headline : Headline` is unconditional. All 71 modules of the import closure of `Main.lean` were rebuilt in a new empty directory (`-DwarningAsError=true`, all exit 0) and replayed by `leanchecker` (71/71 exit 0; control exit 1). `#print axioms PosetSharedMiddle.headline` gives `[propext, Classical.choice, Quot.sound]`; an environment sweep of 1,312 `PosetSharedMiddle.*`/`PosetPairShuffle.*` declarations found 0 nonstandard axioms. `Headline` is checked by `rfl` against the `master` statement, which is unchanged since `212e94b78`. 0 forbidden constructs. All 401 `\lean{...}` names in the paper check out. The paper PDF is 49 pages (SHA-256 `9f9f893f…`), built from the tranche-16 `paper.tex`. This closes the only Part XVI gap, so the Part XVI PARTIAL becomes PASS. `CONTENTS.md` no longer calls the PDF historical. Report: Part XVII. |
| 2026-12-13 | `math-formalize16r-318` (resume) | `4dc02b4da` | **PASS.** Part XVIII reconciles the original audit with all 1,226 distinct `#print axioms` requests, including seven names ending in a prime. The headline, proof sources, and 49-page paper are unchanged. |

The 2026-12-09 FAIL concerned the state before this lane: three standalone files of scalar binomial lemmas, and no poset statement. Part I supersedes it where they differ. The PR's dated evidence ledger (`README.md`, `VERIFICATION.md`, pinned in `SHA256SUMS`) is left byte for byte. Its line "no new Lean certificate" describes 2026-12-07.

Part II supersedes Part I where they differ. In particular, the remaining gap of §I.13 is now the smaller one of §II.11, and §II.2 replaces the reading notes of §I.1.

Part III supersedes Part II where they differ. In particular, the remaining gap of §II.11 is now that of §III.11, and §III.2 adds the reading of [BFT95] and [FT93].

Part IV supersedes Part III where they differ. In particular, the remaining gap of §III.11 is now that of §IV.10, and §IV.2 adds the reading of [BFT95, §3].

Part V supersedes Part IV where they differ. In particular, the remaining gap of §IV.10 is now that of §V.11, §V.2 adds the reading of [FT93, §§2, 4, 6], §V.3 settles the question about [BFT95, Lemma 2.2] left open in §III.3, and §V.10 corrects §IV.9 on the TeX warnings.

Part VI supersedes Part V where they differ. In particular, the remaining gap of §V.11 is now that of §VI.11, and §VI.2 reads Lemma 2.1 of ACPP and [FT93, Thm 2.4] again.

Part VII supersedes Part VI where they differ. In particular, the remaining gap of §VI.11 is now that of §VII.11, and §VII.2 reads [CP22, §6.1], [SvH22, §§1.1, 2.1.1] and [vHYZ, §§1, 3.1].

Part VIII supersedes Part VII where they differ. In particular, the remaining gap of §VII.11 is now that of §VIII.11, and §VIII.2 reads [CP22, §§6.2, 6.5], [SvH19, §5], [SvH22, §2.1] and [vHYZ, §4].

Part IX supersedes Part VIII where they differ. In particular, the remaining gap of §VIII.11 is now that of §IX.11, and §IX.2 reads [Ball, Lecture 5], [CP22, §6.5], [SvH19, §1] and [SvH22, §14].

Part X supersedes Part IX where they differ. In particular, the remaining unformalized gap of §IX.11 is now that of §X.11, and §X.2 reads [CP22, §§6.1, 6.2, 6.5] again for Minkowski's theorem, mixed volumes and the remaining Alexandrov–Fenchel inequality.

Part XI supersedes Part X where they differ. In particular, the remaining gap of §X.11 is now the strictly smaller lower-half hypothesis of §XI.11, and §XI.2 checks the symmetry and index reflection against [CP22, §§6.1, 6.2].

Part XII supersedes Part XI where they differ. In particular, the remaining gap of §XI.11 is now the strictly smaller centered lower-half hypothesis of §XII.11, and §XII.2 checks translation invariance and the centering argument against [CP22, §§6.1, 6.2].

Part XIII supersedes Part XII where they differ. In particular, the remaining gap of §XII.11 is now the strictly smaller hypothesis of §XIII.11, restricted to polytopes of volume one, and §XIII.2 reads [CP22, §§3.2–3.4, 6.1, 6.3] and [SvH19, Lemma 2.9].

Part XIV supersedes Part XIII where they differ. In particular, the remaining gap of §XIII.11 is unchanged, and §XIV.2 reads [CP22, §6.2] and the end of its §6.5.

Part XV supersedes Part XIV where they differ. In particular, the remaining gap of §XIV.11 is unchanged, §XV.2 reads [CP22, Lemmas 6.6 and 6.8] and §6.3 again, and §XV.6 adds a second declaration-name check, under `open PosetSharedMiddle`, and records a clash that it found and that was removed.

Part XVI supersedes Part XV where they differ. In particular, `AlexandrovFenchelMixedVolumeInnerLowerUnitVolume` is now proved unconditionally, `PosetSharedMiddle.headline : Headline` is proved unconditionally with zero mathematical or Lean gap, and the sole remaining mechanical step is regenerating `paper.pdf` from the updated `paper.tex` on a TeX-equipped host.

Part XVII supersedes Part XVI where they differ. In particular, the PDF step of §XVI.11 is done (coordinator build, 49 pages), and an independent fresh build, replay and axiom audit confirm the Part XVI Lean result, so the verdict is PASS.

# Part I: formalization lane `math-formalize-318` (nibbles), 2026-12-10

- **Brief.** Formalize the headline in Lean, in this priority order:
  1. faithful definitions and the headline statement exactly as the PR claims it;
  2. Lean-checked components: the shared middle-anchor budget, the margin derivation from the merged directional bound (#122), and the marked-path extension;
  3. exact finite regressions as kernel-checked certificates, where feasible.

  Import the new modules into the default build target. If the full headline is infeasible, do the largest faithful increment, name the exact remaining gap, and report PARTIAL.
- **Start.** PR #318 at head `3c244ca7e9c34b3a249ff00818b144166966a4fd`, fetched and confirmed (draft, open, base `master`). Worktree `worktrees/math-formalize-318`, detached at that commit.
- **Lane commits.**
  - `212e94b78`: the Lean development and its import, and the move of #122's file.
  - `7f5625702`: this report, `lean/docs/poset-shared-middle-budget.md`, the preprint and the `CONTENTS.md` entry.
  - `45714a532` tidies `Chain.lean` and `Imposed.lean` without changing any statement or proof step:
    - `variable [Fintype α] in` replaces an `omit`/`variable` pair;
    - one docstring cited a nonexistent lemma name;
    - one docstring's indexing now matches the statement.

    The audit and replay numbers below are for these final sources.
  - `3aa0c35ea` rewords one sentence of the paper's abstract so that the margin reads as conditional from the start, and rebuilds the PDF (§I.12). It makes no Lean change.
  - A last commit records the CI runs (§I.8). It also states the sources exactly, here and in `lean/docs/poset-shared-middle-budget.md`: how the replay enumerates posets, and which parts of ACPP v2 were read verbatim. It changes no Lean source and not the paper.
- **Toolchain.** `lean/lean-toolchain` is `leanprover/lean4:v4.35.0`; the binary reports `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`. Mathlib is at `56a005855ea17e0b0958f73ec801ae140b0a1679`, per `lean/lake-manifest.json`. Nothing was installed and no pin was changed. Modules were built one at a time under `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0`; the largest RSS was 3.40 GB.

## Verdict: PARTIAL

**Proved in Lean** (namespace `PosetSharedMiddle`, `lean/MathProofs/PosetSharedMiddle/`):

| Statement (`Statement.lean`) | Content | Proof |
|---|---|---|
| `SharedMiddleBound` | `P[a ≺ b ≺ c] ≥ 1/F(D)` for every feasible three-mark order in a finite poset of range at most `D` (the PR's Theorem A) | `sharedMiddleBound` |
| `MarkedPathBound` | a feasible event determined by the relative order of `S` has probability `≥ ∏_{x∈S} H(π(x))^{-1/2}`, with `H(d) = C(2d, d)` | `markedPathBound` |
| `FirstVertexBound` | a vertex of least expected height that is incomparable with some element has `d₁ ≥ 1/(D+1)` | `firstVertexBound` |
| `MarginArithmetic` | for `D ≥ 4` and `η = 1/(12F(D))`: `c₀ + η < 67/242`, `(5+3√5)η < 1/F(D)`, and `η < M/6` whenever `M ≥ 1/(D+1)` | `marginArithmetic` |
| `ACPPParametric → Headline` | the headline, from the four rows above and the parametric form of ACPP v2 | `headline_of_acppParametric` |

`components` bundles the first four rows. Every theorem listed in §I.4 depends only on `propext`, `Classical.choice` and `Quot.sound`; `F_four` depends on no axioms. The development contains no `sorry`, `admit`, `native_decide`, `axiom`, `opaque`, `implemented_by` or `extern` (§I.5).

**Not proved:** `Headline`, i.e. `δ(P) > (5−√5)/10 + 1/(12F(D))` for every finite non-chain poset of range at most `D ≥ 4`. The exact gap is `ACPPParametric` (§I.13).

## I.1 Statement fidelity

### Definitions (`Statement.lean`, plain Mathlib)

- `LinExt α := {r : α ≃ Fin (Fintype.card α) // StrictMono r}`. This is definitionally `PosetFiber.RankLinearExtension α` of #122 (`Extension.lean`: `linExt_eq_rankLinearExtension : … := rfl`).
- `L.Before x y := L.1 x < L.1 y`.
- `prob E := #{L // E L} / #LinExt` (as reals): the uniform distribution on linear extensions.
- `Incomp x y := ¬ x ≤ y ∧ ¬ y ≤ x`; `incompDeg x := Nat.card {y // Incomp x y}`, which is `π(x)`. `IsThin α D := ∀ x, incompDeg x ≤ D` is the PR's "incomparability degree at most D", ACPP's `π(P) ≤ D`, and "D-thin".
- `balance α := ⨆ p : {p : α × α // p.1 ≠ p.2}, min (P[p.1 ≺ p.2]) (P[p.2 ≺ p.1])`, which is `δ(P)`.
- `expBefore v := ∑_w P[w ≺ v]`. This equals `h(v) − 1` for ACPP's expected height `h` (§4.1), so `d₁ = expBefore v₁`.
- `f D s := C(D+s, s)`, `F D := f D (D/2) * f D (D − D/2)` (`⌊D/2⌋` and `⌈D/2⌉`), `H d := C(2d, d)`, `c0 := (5 − √5)/10`.
- `DependsOn S E`: two extensions that order every pair of `S` the same way agree on `E`.

`Balance.lean` checks that the definitions behave as intended:

- `prob_add_prob_not`: `P[E] + P[¬E] = 1`;
- `prob_before_add`: `P[x≺y] + P[y≺x] = 1` for `x ≠ y`;
- `exists_before` and `prob_before_pos`: both orders of an incomparable pair are feasible and have positive probability;
- `le_balance`, `balance_le_half` and `balance_pos`: `min(P[x≺y], P[y≺x]) ≤ δ(P) ≤ 1/2`, and `δ(P) > 0` for a non-chain;
- `headline_bound_lt_half` (in `Main.lean`): the bound claimed by the headline is below `1/2`, so `balance_le_half` does not already refute `Headline`.

### Claims of the PR versus Lean

Quotes are from `research/reports/2026-12-07-poset-shared-middle-budget/README.md` (R) and `marked-path/README.md` (M).

| Claim (quote) | Lean | Status |
|---|---|---|
| R: "Fix a finite poset P of incomparability degree at most D and any feasible three-mark order a<b<c … Then Pr(a<b<c) >= 1/F(D)." | `SharedMiddleBound`, `shared_middle` | proved |
| R: "Both blocks are subsets of I_P(b). They are disjoint … Hence s+t≤D" | `chain_count` (budget `n₁ + o₁ ≤ π(b)`), `Imposed.incompDeg_up_b_add_le` | proved |
| R: "The ratio f(k+1)/f(k)=1+D/(k+1) decreases with k, so exchange … This gives F(D)." | `f_exchange`, `f_mul_le_G`, `G_monotone`, `f_mul_le_F` | proved |
| R: "one can therefore use max over s+t≤D of binom(D−1+s,s)binom(D+t,t), but F(D) will suffice below" | — | not formalized (not used) |
| M: "If a relative-order event on S is feasible, its probability is at least prod_i H(d_i)^(-1/2). In particular for D-thin P the lower bound is H(D)^(-m/2)." | `MarkedPathBound`, `marked_path`, `marked_path_thin` (as `P[E]² ≥ H(D)^{-m}`) | proved |
| M: "For D>=1 and **even** m this uniform bound is sharp" | — | not formalized |
| M: "This improves the generic positive marked-event estimate in [ACPP v2, Lemma 3.1]" | `marked_path_ge_acpp`: the bound implies `P[E] ≥ (D+1)^{-m(D+1)}` | proved |
| R: "the first expected-height vertex v₁ is minimal … There is another minimal z … Thus Pr(z<v₁)≥1/(D+1), so M≥d₁≥1/(D+1)" | `minimal_of_expBefore_le`, `minimal_pair`, `first_vertex`, `FirstVertexBound` | proved; the hypothesis "in a nontrivial connected component" is replaced by "`v` is incomparable with some element" (§I.1 note) |
| R: "Since F(D)≥F(4)=225, c0+η<2764/10000+1/2700<67/242" | `F_four`, `F_ge_225`, `margin_case_C` | proved |
| R: "Their corrections R are bounded by (5+3√5)η<q3" | `margin_correction` | proved (arithmetic part) |
| R: "Lemma 4.2 gives delta≥c0+M/6>c0+η" | `margin_first_vertex` (`η < M/6`) | proved (arithmetic part) |
| R: "Thus for D≥4, delta(P)>c0+1/[12 F(D)]." | `Headline` | **stated, not proved**; `headline_of_acppParametric` proves it from `ACPPParametric` |
| R: "Stirling gives F(D)=Theta((27/4)^D/D), versus the published denominator 12(D+1)^(3(D+1))" | `F_le_eight_pow`, `F_lt_acpp`, `acpp_margin_lt` | the comparison is proved; the asymptotic is not formalized |
| R: "Distinct incomparability components are ordinally arranged, so choosing any nontrivial component gives the result for P." | part of `ACPPParametric` | not formalized |
| R: "For D≤6 the stronger known 1/3 bound follows from range ≤6 (cited by ACPP)." | — | cited only |

*Note on `FirstVertexBound`.* In a connected incomparability graph with at least two vertices, every vertex is incomparable with some element, so the Lean hypothesis is what §4.3 uses. Lean proves the bound for every finite poset, connected or not.

### ACPP v2 references

arXiv:2609.30888v2, "Breaking the Infinite Barrier in the 1/3–2/3 Conjecture" (M. Aires, S. H. Chan, I. Pak, G. Panova), revised 2026-10-28. These were read verbatim on 2026-12-10:

- Theorem 1.3: "For an integer D≥2, let P=(X,<) be a finite poset that is not a chain, such that π(P)≤D. Then: δ(P) > (5−√5)/10 + η_D where η_D := (D+1)^{−3(D+1)}/12."
- Lemma 2.3, which gives `67/242` for Case C.
- Lemma 2.4, eq. (2.5).

The following were read only through a model-extracted summary of the HTML page, not verbatim: Lemma 3.1 (`q_m = (D+1)^{-m(D+1)}`), Lemma 3.2(iii) and its two events, the correction bound (3.7), Lemmas 4.1–4.2, and the bound `d₁ ≥ q₂` of §4.3. That summary agrees with the PR's own description in R. These items are used only to describe `ACPPParametric`, in its docstring and in the paper's §10. No Lean statement depends on them.

## I.2 Proof architecture

`lean/docs/poset-shared-middle-budget.md` has the module table. In brief:

- `PosetPairShuffle` is #122, moved byte-identical (SHA-256 `00b4895d…53ed`).
- `Extension` restates #122 as `card_le_before_mul_choose`.
- `Imposed` adds one comparison `a ≺ b` and closes it transitively: `z ≤_Q w ↔ z ≤ w ∨ (z ≤ a ∧ b ≤ w)`. Its linear extensions are exactly those of `α` with `a` before `b` (`card_imposed_eq`), and it creates no incomparability.
- `Chain` (`chain_count`) imposes a feasible chain of anchors from left to right and applies #122 at each step, charging the step's two groups to its two anchors, with `nᵢ + oᵢ ≤ π(aᵢ)`.
- `SharedMiddle` is the chain bound for `[a, b, c]` plus the exchange lemma.
- `MarkedPath` sorts `S` by a feasible extension, applies the chain bound, and uses `C(s+t, s)² ≤ H(s)H(t)` (Vandermonde and Cauchy–Schwarz) and `H(s)H(t) ≤ H(s+t)`.
- `FirstVertex` uses #122 with a singleton group.
- `Margin` is real arithmetic.
- `Main` holds the reduction.

#122 was not in the library on any branch; it lived only in `research/dossiers/poset-pair-shuffle/`. To import it without keeping two copies, the file was moved with `git mv`, unchanged, and the dossier README says where it went and gives its SHA-256. On `master`, `VERIFY-331.md` and `VERIFY-340.md` cite the old path with the same SHA-256, so the move breaks no recorded hash.

## I.3 Fresh build (repository pin, empty output directory)

Each module was compiled one at a time, in dependency order, into an empty directory, with warnings as errors. The command, run from `lean/`:

```
LEAN_PATH=<toolchain lib>:<pinned Mathlib and dependency oleans>:$FRESH \
  lean -DwarningAsError=true -R . -o $FRESH/<M>.olean -i $FRESH/<M>.ilean <M>.lean
```

| Module | exit | wall | max RSS | source SHA-256 (prefix) |
|---|---|---|---|---|
| `MathProofs/PosetPairShuffle` | 0 | 13.63 s | 3.39 GB | `00b4895d1f46c3ff` |
| `PosetSharedMiddle/Statement` | 0 | 0.92 s | 2.13 GB | `95ef323ddb1c4031` |
| `PosetSharedMiddle/Extension` | 0 | 1.18 s | 3.39 GB | `6aaeafaba8286c13` |
| `PosetSharedMiddle/Imposed` | 0 | 1.28 s | 3.38 GB | `cbda6f0724a27dbb` |
| `PosetSharedMiddle/Chain` | 0 | 1.68 s | 3.40 GB | `85f9ab35613e2537` |
| `PosetSharedMiddle/Binomial` | 0 | 1.23 s | 2.23 GB | `98e46d8e4a20641b` |
| `PosetSharedMiddle/SharedMiddle` | 0 | 1.21 s | 3.37 GB | `bf455cee747e1ace` |
| `PosetSharedMiddle/MarkedPath` | 0 | 1.30 s | 3.40 GB | `cbd24ec039422490` |
| `PosetSharedMiddle/FirstVertex` | 0 | 1.16 s | 3.38 GB | `805184897e068ea1` |
| `PosetSharedMiddle/Margin` | 0 | 0.96 s | 2.22 GB | `142e6d9d1300d0d0` |
| `PosetSharedMiddle/Balance` | 0 | 1.18 s | 3.39 GB | `c37db6d06b264720` |
| `PosetSharedMiddle/Main` | 0 | 1.15 s | 3.37 GB | `63af53fd38f96032` |

No module printed any message. The first run took 13.6 s instead of about 1 s because the cache was cold on a shared machine. The sources at `212e94b78` gave the same result: every module exited 0, with the same RSS range. The aggregate root `lean/Mathproofs.lean` changed by one import line (§I.9). It was not rebuilt locally, because that would rebuild the whole library; CI builds it (§I.8).

## I.4 Axiom audit

The driver `Audit318.lean` (Appendix A, SHA-256 `ffd414d6…c9fc`) imports `MathProofs.PosetSharedMiddle.Main`. Output, exit 0:

```
'PosetSharedMiddle.components' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_acppParametric' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.sharedMiddleBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.markedPathBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.firstVertexBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.marginArithmetic' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.shared_middle' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.shared_middle_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.chain_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.marked_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.marked_path_thin' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.marked_path_ge_acpp' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.first_vertex' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.minimal_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.f_mul_le_F' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.choose_sq_le_H' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.H_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.F_four' does not depend on any axioms
'PosetSharedMiddle.F_ge_225' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.F_lt_acpp' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.acpp_margin_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_bound_lt_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.balance_le_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.balance_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.prob_before_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetFiber.choose_bound_for_rank_extensions' depends on axioms: [propext, Classical.choice, Quot.sound]
PosetSharedMiddle.headline_of_acppParametric : PosetSharedMiddle.ACPPParametric → PosetSharedMiddle.Headline
PosetSharedMiddle.components : PosetSharedMiddle.SharedMiddleBound ∧
  PosetSharedMiddle.MarkedPathBound ∧ PosetSharedMiddle.FirstVertexBound ∧ PosetSharedMiddle.MarginArithmetic
```

The driver also prints `Headline` and `ACPPParametric` with `#print`. Their elaborated forms match `Statement.lean`.

## I.5 Source scan (forbidden constructs)

```
grep -nE "\bsorry\b|\badmit\b|native_decide|^\s*axiom\b|\baxiom\s|implemented_by|@\[extern|\bunsafe\b|\bopaque\b|csimp|ofReduceBool|skipKernelTC|decide\s*:=\s*true|Classical\.ofNonempty|debug\." \
  lean/MathProofs/PosetSharedMiddle/*.lean lean/MathProofs/PosetPairShuffle.lean
```

No matches (grep exit 1). Finite facts use `decide` (`F_four`), `omega` or `norm_num`.

## I.6 Independent kernel replay (`leanchecker`)

```
PATH=$TC/bin:$PATH LEAN_PATH=<toolchain lib>:<dependency oleans>:$FRESH \
  systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 timeout 600 leanchecker <Module>
```

| Module | exit | wall | max RSS |
|---|---|---|---|
| `MathProofs.PosetPairShuffle` | 0 | 1.81 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.Statement` | 0 | 0.97 s | 1.83 GB |
| `MathProofs.PosetSharedMiddle.Extension` | 0 | 1.23 s | 2.96 GB |
| `MathProofs.PosetSharedMiddle.Imposed` | 0 | 1.24 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.Chain` | 0 | 1.25 s | 2.98 GB |
| `MathProofs.PosetSharedMiddle.Binomial` | 0 | 1.11 s | 1.88 GB |
| `MathProofs.PosetSharedMiddle.SharedMiddle` | 0 | 1.23 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.MarkedPath` | 0 | 1.22 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.FirstVertex` | 0 | 1.21 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.Margin` | 0 | 1.00 s | 1.88 GB |
| `MathProofs.PosetSharedMiddle.Balance` | 0 | 1.21 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.Main` | 0 | 1.22 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.NoSuchModule` (control) | 1 | 0.52 s | 0.13 GB |

The control prints `uncaught exception: Could not find any oleans for: MathProofs.PosetSharedMiddle.NoSuchModule`.

## I.7 Negative controls

`Neg318.lean` (Appendix B) imports the development and checks that the audit can detect the forbidden constructs. Output, exit 0:

```
Neg318.lean:3:8: warning: declaration uses `sorry`
'neg_sorry' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'neg_native' depends on axioms: [neg_native._native.native_decide.ax_1_1]
'neg_headline' depends on axioms: [neg_axiom, propext, Classical.choice, Quot.sound]
```

So `sorry`, `native_decide` and a postulated `ACPPParametric` each show up in `#print axioms`, while the theorems of §I.4 show only the standard three.

## I.8 Continuous integration

`.github/workflows/lean_action_ci.yml` runs `leanprover/lean-action@v1` in `lean/`. That runs `lake build`, which builds the default target `mathproofs` (`Main` → `Mathproofs` → `MathProofs.PosetSharedMiddle.Main`). Every lane commit passed, on both the push and the pull_request event:

| Commit | Event | Run | Conclusion | Created → updated (UTC, 2026-12-10) |
|---|---|---|---|---|
| `212e94b78` | push | [48536951969](https://github.com/derekblair/math-proofs/actions/runs/48536951969) | success | 11:35:39 → 11:48:44 |
| `212e94b78` | pull_request | [48536961033](https://github.com/derekblair/math-proofs/actions/runs/48536961033) | success | 11:35:42 → 11:58:06 |
| `7f5625702` | push | [48538913031](https://github.com/derekblair/math-proofs/actions/runs/48538913031) | success | 11:47:21 → 12:04:43 |
| `7f5625702` | pull_request | [48538920461](https://github.com/derekblair/math-proofs/actions/runs/48538920461) | success | 11:47:24 → 12:10:17 |
| `45714a532` | push | [48539333574](https://github.com/derekblair/math-proofs/actions/runs/48539333574) | success | 11:49:55 → 11:52:18 |
| `45714a532` | pull_request | [48539338887](https://github.com/derekblair/math-proofs/actions/runs/48539338887) | success | 11:49:57 → 12:03:29 |
| `3aa0c35ea` | push | [48539487222](https://github.com/derekblair/math-proofs/actions/runs/48539487222) | success | 11:50:48 → 11:53:10 |
| `3aa0c35ea` | pull_request | [48539494513](https://github.com/derekblair/math-proofs/actions/runs/48539494513) | success | 11:50:50 → 12:04:56 |

The logs of runs 48536951969 (first lane commit) and 48539494513 (last commit with a Lean or paper change) were downloaded with `gh run view <id> --log` and checked:

- Each built all twelve modules: `Built MathProofs.PosetPairShuffle` and `Built MathProofs.PosetSharedMiddle.<M>` for each of the eleven `<M>`.
- Each ended with `Build completed successfully (18362 jobs)`.
- Neither contains `declaration uses 'sorry'`.
- The only messages on these files are two kinds:
  - Lake's notice that an import "is designed for use with the module system". Lake prints it for 50 files in the repository, including files this lane does not touch, such as `Mathproofs/JacobiStirling/Basic.lean`.
  - The two `#print axioms` lines that #122 already contains (`PosetPairShuffle.lean:474–475`), each giving `[propext, Classical.choice, Quot.sound]`.

The run times vary because the runners were shared. Runs whose cache was warm finish in about 2.5 minutes.

The commit that adds this table changes only two Markdown files: this file and `lean/docs/poset-shared-middle-budget.md`. Its own CI runs are therefore not listed here.

## I.9 Import placement and merge check

`lean/Mathproofs.lean` gains one line, `import MathProofs.PosetSharedMiddle.Main`, before `import MathProofs.SeamB.C049_A372556`. `master` changes this file only at its end, so the line is placed away from that change. `git merge-tree --write-tree origin/master 212e94b78` exits 0 with tree `306b1646…` (no conflicts).

## I.10 The PR's standalone scalar Lean files

`marked-path/AntichainTriple.lean`, `ComparableTriple.lean` and `MarkedPathTransfer.lean` are unchanged and not in the default target. They are the "numerical ingredients" of the 2026-12-09 verdict. Each still compiles standalone with `-DwarningAsError=true` (exit 0), and none is used by the new development.

## I.11 Finite regressions

`replay.py` (log: "5228 posets; 309334 feasible oriented triples (157830 both conditional steps nontrivial); 5,151 split inequalities; Case C and correction constants passed") checks instances of theorems that Lean proves for all inputs:

| Replay assertion (`replay.py`) | General Lean theorem |
|---|---|
| l. 53, `F*v>=len(le)`. It is checked for every feasible ordered triple of each of the 5228 posets on `{0,…,n−1}`, `n = 3..6`, whose order extends the natural order (naturally labelled posets: every isomorphism type occurs). Here `F = F(D)` for that poset's range `D`. | `shared_middle_count`: `#ext ≤ #{a≺b≺c} · F(D)` for every finite poset of range `≤ D` |
| l. 57, `not A&B and len(A\|B)<=D` (the two blocks charged to the middle element) | the budget `n₁ + o₁ ≤ π(b)` in `chain_count` |
| l. 62, `comb(d+s,s)*comb(d+d-s,d-s)<=comb(d+k,k)*comb(d+ell,ell)` for `d ≤ 100`, `s ≤ d` (the 5,151 split inequalities) | `f_mul_le_F`: `f(D,s) f(D,t) ≤ F(D)` whenever `s + t ≤ D`, for every `D` |
| ll. 64–65, `Q(559,250)**2<5`, `Q(2764,10000)+Q(1,2700)<Q(67,242)`, `5+3*Q(9,4)<12`, `Q(9,4)**2>5` | `margin_case_C` and `margin_correction`. Their √5 bounds are `sqrt_five_gt` (`2236/1000 < √5`, the replay's `559/250`) and `sqrt_five_lt` (`√5 < 7/3`, in place of the replay's `9/4`). |

A separate kernel certificate for the finite instances would add nothing, so none was written (brief item 3, "where feasible": subsumed).

## I.12 Paper

- **Location.** `preprints/poset-shared-middle-budget/paper.tex` and `paper.pdf` (new; this mirrors `preprints/<slug>/`).
- **What it claims.** It proves the four components and states Lean's role for each. It calls the margin **conditional** throughout: in the abstract, in §1 "What Lean proves", in Definition 10.1 and Theorem 10.2, and in §12 "What is not claimed". It lists the PR claims that are not formalized: sharpness of the marked-path bound, the `a ∥ c` refinement, and the Stirling asymptotic.
- **Build.** Tectonic 0.17.0, offline cache only (no install or download), run in the preprint folder:
  ```
  SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --untrusted paper.tex
  ```
  Exit 0. The TeX log has no warnings: no overfull or underfull boxes and no undefined references. Building again in a scratch directory gave a byte-identical PDF.
  - `paper.tex` SHA-256: `297bd1c0805f429d7adc3879c79c7621841b60a6efd4b527f3115e727d665fdb`
  - `paper.pdf` SHA-256: `7b974ecfb6e02105b6685e8d8041e3dfc1803ebe1d0d67038a33fbf74c668339`
  - 8 pages, US letter.
- **Visual check.** All 8 pages were rendered with `pdftoppm -r 70` and inspected: title page and abstract, results list, proofs, the Lean table on page 7, references. Earlier drafts had an overfull line and a loosely set bibliography entry; both were fixed before the final build. The final abstract was rendered and checked again after its rewording.

## I.13 The exact remaining gap, and what would close it

`ACPPParametric` (in `Statement.lean`) takes `D ≥ 2` and reals `q, m, η`. Its hypotheses:

- every feasible `a ≺ b ≺ c` in every finite poset of range `≤ D` has probability `≥ q`;
- every vertex of least expected height that is incomparable with some element has `d₁ ≥ m`;
- `η > 0`, `c₀ + η < 67/242`, `(5+3√5)η < q` and `η < m/6`.

Its conclusion: every finite non-chain poset of range `≤ D` has `δ(P) > c₀ + η`.

It packages exactly the parts of ACPP v2 that are not formalized:

- Lemmas 2.1, 2.3 and 2.4: the Brightwell–Felsner–Trotter case analysis, including Appendix A's `67/242`;
- Lemma 3.2, with `q₃` replaced by `q` in (iii);
- Lemmas 4.1 and 4.2;
- §4.3, with `d₁ ≥ q₂` replaced by `d₁ ≥ m`;
- the reduction to a connected incomparability graph.

PR #318 reads ACPP v2 as proving this. That reading was checked by hand against the parts of ACPP v2 read verbatim (§I.1). Lean does not assert it.

Closing the gap means formalizing that argument, mainly the BFT case analysis. That is a much larger project than this lane, and it was not attempted.

## I.14 Files changed by this lane

- `lean/MathProofs/PosetPairShuffle.lean`, moved unchanged from `research/dossiers/poset-pair-shuffle/`; the dossier `README.md` notes the move.
- `lean/MathProofs/PosetSharedMiddle/` (new): `Statement`, `Extension`, `Imposed`, `Chain`, `Binomial`, `SharedMiddle`, `MarkedPath`, `FirstVertex`, `Margin`, `Balance`, `Main`.
- `lean/Mathproofs.lean`: one import line.
- `lean/docs/poset-shared-middle-budget.md` (new).
- `preprints/poset-shared-middle-budget/paper.tex`, `paper.pdf` (new).
- `CONTENTS.md`: one entry under "Additional preprints".
- `VERIFY-318.md` (this file).

## Appendix A: `Audit318.lean` (SHA-256 `ffd414d6fe0174ab8e3e99caf5fcf5d5ac6c04492c24d8c53d165f727bb3c9fc`)

```lean
import MathProofs.PosetSharedMiddle.Main

#print axioms PosetSharedMiddle.components
#print axioms PosetSharedMiddle.headline_of_acppParametric
#print axioms PosetSharedMiddle.sharedMiddleBound
#print axioms PosetSharedMiddle.markedPathBound
#print axioms PosetSharedMiddle.firstVertexBound
#print axioms PosetSharedMiddle.marginArithmetic
#print axioms PosetSharedMiddle.shared_middle
#print axioms PosetSharedMiddle.shared_middle_count
#print axioms PosetSharedMiddle.chain_count
#print axioms PosetSharedMiddle.marked_path
#print axioms PosetSharedMiddle.marked_path_thin
#print axioms PosetSharedMiddle.marked_path_ge_acpp
#print axioms PosetSharedMiddle.first_vertex
#print axioms PosetSharedMiddle.minimal_pair
#print axioms PosetSharedMiddle.f_mul_le_F
#print axioms PosetSharedMiddle.choose_sq_le_H
#print axioms PosetSharedMiddle.H_mul_le
#print axioms PosetSharedMiddle.F_four
#print axioms PosetSharedMiddle.F_ge_225
#print axioms PosetSharedMiddle.F_lt_acpp
#print axioms PosetSharedMiddle.acpp_margin_lt
#print axioms PosetSharedMiddle.headline_bound_lt_half
#print axioms PosetSharedMiddle.balance_le_half
#print axioms PosetSharedMiddle.balance_pos
#print axioms PosetSharedMiddle.prob_before_add
#print axioms PosetFiber.choose_bound_for_rank_extensions
#check @PosetSharedMiddle.headline_of_acppParametric
#check @PosetSharedMiddle.components
#print PosetSharedMiddle.Headline
#print PosetSharedMiddle.ACPPParametric
```

## Appendix B: `Neg318.lean` (SHA-256 `91bf720e58b24fad54c8d104ac239c5751910d47a066c73de87cd635d7a8c667`)

```lean
import MathProofs.PosetSharedMiddle.Main

theorem neg_sorry : PosetSharedMiddle.Headline := by sorry
#print axioms neg_sorry
theorem neg_native : PosetSharedMiddle.F 4 = 225 := by native_decide
#print axioms neg_native
axiom neg_axiom : PosetSharedMiddle.ACPPParametric
theorem neg_headline : PosetSharedMiddle.Headline :=
  PosetSharedMiddle.headline_of_acppParametric neg_axiom
#print axioms neg_headline
```

# Part II: formalization lane `math-formalize2-318` (nibbles), 2026-12-10

- **Brief.** Tranche 2, after Part I's PARTIAL verdict. In order:
  1. merge current `master` into the branch, resolving conflicts by union, push, and confirm CI green and mergeable, with no statement weakened;
  2. formalize `ACPPParametric` incrementally, largest faithful increment first: the reduction to a connected incomparability graph, then ACPP Lemmas 2.1, 2.3 and 2.4 (the Brightwell–Felsner–Trotter case analysis, including Appendix A's `67/242`), Lemma 3.2, Lemmas 4.1 and 4.2, and §4.3, reading ACPP v2 verbatim for every part formalized and stating each lemma exactly as ACPP states it;
  3. if the whole of `ACPPParametric` is out of reach, deliver the largest proved increment, restate the remaining gap as a strictly smaller explicit hypothesis, and report PARTIAL, without weakening `Headline` or `ACPPParametric`.
- **Start.** PR #318 at `d61a5117c45099f8afbbe5881018d35a9b7e7705`, draft, open, and DIRTY against `master` (`197cc5db3`, after #291 and #301 merged). Same worktree, detached HEAD; pushes are fast-forward.
- **Lane commits.**
  - `7f1aef190`: merge of `origin/master` (§II.1).
  - `d26e51fc3`: `ACPP/Expect`, `Defs`, `Swap`, `Component`, `CaseD`, `Dual`, `Structure`, `ChooseTriple`; the connected reduction, Corollary 2.2, Lemmas 2.4, 3.1, 3.2 and 4.1.
  - `4a469de1e`: `ACPP/Displacement`, `ACPP/Theorem13`; Lemma 4.2, §4.3, Theorem 1.3, `ACPPParametric` and `Headline` from the inputs.
  - `bf755a81c`: Lemma 2.3 becomes a hypothesis of its own, separate from `CitedInputs`. ACPP v2 proves it (Appendix A), so it does not belong among the results ACPP cites without proof. Two docstrings now name the right lemma (`bftR_nonneg`). The Lean sources are final as of this commit.
  - A last commit adds this Part II, updates `lean/docs/poset-shared-middle-budget.md`, and rebuilds the paper (§II.10). It makes no Lean change.
- **Toolchain.** Unchanged from Part I: Lean 4.35.0, Mathlib `56a005855ea1`; `master` changed neither. Nothing was installed. Modules were built one at a time under `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0`; the largest RSS was 3.63 GB. Free disk stayed above 500 GB.

## Verdict: PARTIAL

**Proved in Lean** (namespace `PosetSharedMiddle`, new directory `lean/MathProofs/PosetSharedMiddle/ACPP/`), with only the standard axioms:

| ACPP v2 | Lean statement (`ACPP/Defs.lean`) | Proof | Hypotheses |
|---|---|---|---|
| §4, reduction to a connected `G(P)` | `ACPPParametricConnected → ACPPParametric` | `acppParametric_of_connected` | none |
| Corollary 2.2 | `ACPPCorollary22` | `acppCorollary22` | Lemma 2.1 |
| Lemma 2.4, (2.5) and (2.6) | `ACPPLemma24` | `acppLemma24` | Lemma 2.1; the Case D inequalities |
| (2.1), first inequality `2a₁ + a₂ ≤ S` | `0 ≤ bftR x y z` | `bftR_nonneg` | none |
| Lemma 3.1 | `ACPPLemma31` | `acppLemma31` | none |
| Lemma 3.2 (i)–(v) | `ACPPLemma32` | `acppLemma32`; parametric form `bft_structure` | `CitedInputs`, Lemma 2.3 |
| Lemma 4.1 | `ACPPLemma41` | `acppLemma41` | none |
| Lemma 4.2, with Claims 4.3 and 4.4 | `ACPPLemma42` | `acppLemma42`; parametric form `lemma42_param` | `CitedInputs`, Lemma 2.3 |
| Theorem 1.3 | `ACPPTheorem13` | `acppTheorem13` | `CitedInputs`, Lemma 2.3 |
| §§2–4, parametric (`Statement.lean`) | `ACPPParametric` | `acppParametric_of_cited` | `CitedInputs`, Lemma 2.3 |
| PR #318's headline (`Statement.lean`) | `Headline` | `headline_of_cited` | `CitedInputs`, Lemma 2.3 |

`Headline` and `ACPPParametric` are unchanged from Part I. `Headline` is **not** proved: it rests on `CitedInputs` and `ACPPLemma23` (§II.11).

## II.1 Merging `master`

`git merge origin/master` at `197cc5db3` gave one conflict, in `CONTENTS.md` under "Additional preprints". It was resolved by union: master's #301 entry and this PR's #318 entry are both kept, in PR order. `lean/Mathproofs.lean` merged cleanly, so master's import list is intact and this PR still adds exactly one line, `import MathProofs.PosetSharedMiddle.Main`. No module on `master` uses the `PosetFiber` or `PosetSharedMiddle` namespaces. The merge commit `7f1aef190` was pushed. Its CI passed (§II.9), and GitHub then reported the PR as MERGEABLE and CLEAN. At the end of the lane `master` is still `197cc5db3`; `git merge-tree --write-tree origin/master HEAD` exits 0.

## II.2 Reading ACPP v2

The arXiv PDF of arXiv:2609.30888v2 (SHA-256 `0ef795dad5b3f1835118c735549991d679db9437fd8bca0488416aea70890332`) was converted with `pdftotext -layout`. Sections 2, 3 and 4 and Appendix A were read verbatim from that text. This replaces the note in §I.1 that Lemmas 3.1, 3.2(iii), 4.1 and 4.2 and the bound `d₁ ≥ q₂` had been read only through a summary. The reading agrees with how Part I described them.

Each docstring in `ACPP/Defs.lean` quotes the ACPP sentence it transcribes. The choices the transcription makes:

- **Positions.** ACPP numbers positions from 1. `L.1 x : Fin n` numbers them from 0, so `f(x) = L.1 x + 1`, and `height x = E[L.1 x] + 1` is ACPP's `h(x)`. Enumerations `v : Fin n ≃ α` are numbered from 0, so `v ⟨i, _⟩` is ACPP's `v_{i+1}`.
- **BFT triples and Cases A–D** are transcribed literally. ACPP treats each case "up to the dual" (reversing the order and the triple). Lean proves the dual cases by applying the same statements to the dual poset (`ACPP/Dual.lean`).
- **Lemma 3.2 (iv)** ("`xy` and `yz` are bridges of `G(P)`") is transcribed with Mathlib's `SimpleGraph.IsBridge` on the incomparability graph `incompGraph`.
- **Lemma 4.1** quantifies over every enumeration in nondecreasing order of height ("breaking ties arbitrarily"), and **Lemma 4.2** over every `k` that Lemma 4.1 could return.
- **Parametric forms.** `bft_structure` and `lemma42_param` prove Lemmas 3.2 and 4.2 with `q₃`, `η_D` replaced by any `q`, `η` such that `q` bounds every feasible three-element chain event, `c₀ + η < 67/242` and `(5 + 3√5)η < q`. These are the only properties of `q₃` and `η_D` that ACPP's proofs use. The exact lemmas follow from Lemma 3.1 and (3.1).
- **The Case D inequalities.** ACPP (2.1)–(2.2) quotes four inequalities from [BFT95]. Lean proves the first, `2a₁ + a₂ ≤ S`, from the exchange identities `p(−1, j) = p(1, j−1)` and `p(j, −1) = p(j−1, 1)`, so `BFTCaseDIneq` contains only the other three.

Where the formal proof is organized differently from ACPP's text:

- **Connected components.** ACPP: "comparison probabilities within a component are unchanged". Lean proves it for any convex block `K` (every element outside `K` is above all of `K` or below all of it): restriction to `K` maps the linear extensions of `α` onto those of `K`, with fibres of equal size (`prob_blockRestrict`). A connected component of `G(P)` is such a block.
- **Claim 4.3.** ACPP factors `e(P) = e(P[L′]) e(P[U′]) (1 + r + s)`. Lean counts on the event `A = {x ≺ y ≺ z}` instead. Let `X` be the event that `x` follows all of `L`, and `Z` the event that `z` precedes all of `U`.
  - Exchanging the parts above `y` of two extensions in `A` gives `P[A∩X∩Z] P[A] = P[A∩X] P[A∩Z]` (`prob_independent`).
  - Adjacent exchanges give `P[A∩X] = p` and `P[A∩Z] = p′`, so `t = P[A∩X∩Z]` satisfies `t(1 − p − p′) = pp′`.
  - The union bound gives `α ≥ 1 − P[X] = 1 − 2p − t ≥ V(a)` (`alpha_ge`, `vfun_le`), and `β` likewise.
- **`x = v_m`.** ACPP: "every element of `L` occurs before `x` in that order". Lean proves that the elements below `y` are exactly the first `k` of the height order (`TripleShape.card_lt_y`).

## II.3 Proof architecture

`lean/docs/poset-shared-middle-budget.md` has the module table. The ten new modules, in import order:

- `Expect`: expectations, `height`, `pairBalance`.
- `Defs`: the transcriptions.
- `Swap`: adjacent exchanges.
- `Component`: blocks and the connected reduction.
- `CaseD`: numeric bounds on `√5`, `e⁻¹` and `c₀`; Corollary 2.2; Lemma 2.4.
- `Dual`: the dual poset.
- `Structure`: Lemmas 3.1 and 3.2.
- `ChooseTriple`: Lemma 4.1.
- `Displacement`: Lemma 4.2.
- `Theorem13`: §4.3 and the final assembly.

`Main` imports `ACPP/Theorem13` and proves `headline_of_cited`, so the default target builds all of them.

## II.4 Fresh build (final sources, empty output directory, warnings as errors)

Every module was compiled with `lean -DwarningAsError=true -R . -o … -i …`, one at a time, into a new empty directory, in dependency order:

| Module | exit | wall | max RSS | source SHA-256 (prefix) |
|---|---|---|---|---|
| `MathProofs/PosetPairShuffle` | 0 | 1.81 s | 3.43 GB | `00b4895d1f46c3ff` |
| `PosetSharedMiddle/Statement` | 0 | 0.84 s | 2.14 GB | `95ef323ddb1c4031` |
| `PosetSharedMiddle/Extension` | 0 | 1.24 s | 3.38 GB | `6aaeafaba8286c13` |
| `PosetSharedMiddle/Imposed` | 0 | 1.28 s | 3.38 GB | `cbda6f0724a27dbb` |
| `PosetSharedMiddle/Chain` | 0 | 1.71 s | 3.40 GB | `85f9ab35613e2537` |
| `PosetSharedMiddle/Binomial` | 0 | 1.28 s | 2.23 GB | `98e46d8e4a20641b` |
| `PosetSharedMiddle/SharedMiddle` | 0 | 1.23 s | 3.37 GB | `bf455cee747e1ace` |
| `PosetSharedMiddle/MarkedPath` | 0 | 1.33 s | 3.40 GB | `cbd24ec039422490` |
| `PosetSharedMiddle/FirstVertex` | 0 | 1.18 s | 3.38 GB | `805184897e068ea1` |
| `PosetSharedMiddle/Margin` | 0 | 0.95 s | 2.22 GB | `142e6d9d1300d0d0` |
| `PosetSharedMiddle/Balance` | 0 | 1.21 s | 3.39 GB | `c37db6d06b264720` |
| `PosetSharedMiddle/ACPP/Expect` | 0 | 1.33 s | 3.42 GB | `e04515ecdc026605` |
| `PosetSharedMiddle/ACPP/Defs` | 0 | 1.23 s | 3.40 GB | `231f9defeee89fd4` |
| `PosetSharedMiddle/ACPP/Swap` | 0 | 1.41 s | 3.41 GB | `20b1aaf585add4db` |
| `PosetSharedMiddle/ACPP/Component` | 0 | 1.45 s | 3.45 GB | `415ba7c1ef187eb4` |
| `PosetSharedMiddle/ACPP/CaseD` | 0 | 3.57 s | 3.60 GB | `acccbef50f230734` |
| `PosetSharedMiddle/ACPP/Dual` | 0 | 1.29 s | 3.41 GB | `77c58f96f790df77` |
| `PosetSharedMiddle/ACPP/Structure` | 0 | 1.56 s | 3.56 GB | `c3cd5f3d62fc2d27` |
| `PosetSharedMiddle/ACPP/ChooseTriple` | 0 | 2.06 s | 3.53 GB | `9f7e232b4117ff5b` |
| `PosetSharedMiddle/ACPP/Displacement` | 0 | 2.60 s | 3.63 GB | `068807fd3d6bb45b` |
| `PosetSharedMiddle/ACPP/Theorem13` | 0 | 1.38 s | 3.53 GB | `2709f0fcdaee4019` |
| `PosetSharedMiddle/Main` | 0 | 1.19 s | 3.49 GB | `9b2843b99a4e2aba` |

The eleven Part I modules other than `Main` have the same hashes as in §I.3.

## II.5 Axiom audit

The driver `Audit318b.lean` (Appendix C, SHA-256 `b89a3fb1…b76d`) imports `MathProofs.PosetSharedMiddle.Main` and prints the axioms of every new headline lemma, plus the final statements. Output, exit 0:

```
'PosetSharedMiddle.headline_of_cited' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.acppParametric_of_cited' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.acppParametricConnected_of_cited' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.acppTheorem13' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.acppParametric_of_connected' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.acppCorollary22' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.acppLemma24' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftR_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftR_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.acppLemma31' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bft_structure' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.acppLemma32' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.acppLemma41' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.lemma42_param' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.acppLemma42' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.TripleShape.prob_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.TripleShape.alpha_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.TripleShape.beta_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.TripleShape.height_x' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.TripleShape.height_z' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.claim44' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.le_maxDisp_of_first' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.q2_le_expBefore' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.prob_blockRestrict' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.balance_le_of_isBlock' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.isBFTTriple_toDual' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pairBalance_eq_half_of_card_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_acppParametric' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.components' depends on axioms: [propext, Classical.choice, Quot.sound]
headline_of_cited : CitedInputs → ACPPLemma23 → Headline
acppTheorem13 : CitedInputs → ACPPLemma23 → ACPPTheorem13
acppParametric_of_cited : CitedInputs → ACPPLemma23 → ACPPParametric
def PosetSharedMiddle.CitedInputs : Prop :=
KahnLinial ∧ BFTCasesAB ∧ BFTCaseDIneq
def PosetSharedMiddle.ACPPLemma23 : Prop :=
∀ (β : Type) [inst : PartialOrder β] [inst_1 : Fintype β] (x y z : β),
  IsBFTTriple x y z → CaseC x y z → 67 / 242 < max (pairBalance x y) (pairBalance y z)
```

## II.6 Source scan (forbidden constructs)

The command of §I.5, extended to `lean/MathProofs/PosetSharedMiddle/ACPP/*.lean`, finds no matches (grep exit 1).

## II.7 Independent kernel replay (`leanchecker`)

The same command as §I.6, run against the oleans of §II.4:

| Module | exit | wall | max RSS |
|---|---|---|---|
| `MathProofs.PosetSharedMiddle.ACPP.Expect` | 0 | 1.50 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Defs` | 0 | 1.25 s | 2.99 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Swap` | 0 | 1.29 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Component` | 0 | 1.35 s | 2.99 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseD` | 0 | 1.46 s | 3.09 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Dual` | 0 | 1.25 s | 2.99 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Structure` | 0 | 1.33 s | 3.08 GB |
| `MathProofs.PosetSharedMiddle.ACPP.ChooseTriple` | 0 | 1.36 s | 3.08 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Displacement` | 0 | 1.47 s | 3.09 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Theorem13` | 0 | 1.30 s | 3.09 GB |
| `MathProofs.PosetSharedMiddle.Main` | 0 | 1.26 s | 3.08 GB |
| `MathProofs.PosetSharedMiddle.NoSuchModule` | 1 | 0.55 s | 0.13 GB |

The control prints `uncaught exception: Could not find any oleans for: MathProofs.PosetSharedMiddle.NoSuchModule`.

## II.8 Negative controls

`Neg318b.lean` (Appendix D, SHA-256 `a9fcf8a5…0c59`) postulates `ACPPLemma23` and proves `CitedInputs` with `sorry`. Output, exit 0:

```
Neg318b.lean:5:8: warning: declaration uses `sorry`
'neg_headline_23' depends on axioms: [neg_lemma23, propext, Classical.choice, Quot.sound]
'neg_headline_sorry' depends on axioms: [neg_lemma23, propext, sorryAx, Classical.choice, Quot.sound]
```

So a postulated or `sorry`-proved input shows up in `#print axioms`, while the theorems of §II.5 show only the standard three.

## II.9 Continuous integration

The same workflow as §I.8. Every commit of the PR since Part I passed, on both events:

| Commit | Event | Run | Conclusion | Created → updated (UTC, 2026-12-10) |
|---|---|---|---|---|
| `d61a5117c` (Part I's last) | push | [48543592435](https://github.com/derekblair/math-proofs/actions/runs/48543592435) | success | 12:14:54 → 12:17:17 |
| `d61a5117c` | pull_request | [48543604821](https://github.com/derekblair/math-proofs/actions/runs/48543604821) | success | 12:14:59 → 12:20:34 |
| `7f1aef190` (merge) | push | [48545786329](https://github.com/derekblair/math-proofs/actions/runs/48545786329) | success | 12:27:36 → 12:34:44 |
| `7f1aef190` | pull_request | [48545795831](https://github.com/derekblair/math-proofs/actions/runs/48545795831) | success | 12:27:40 → 12:31:39 |
| `d26e51fc3` | push | [48553363889](https://github.com/derekblair/math-proofs/actions/runs/48553363889) | success | 13:10:41 → 13:13:42 |
| `d26e51fc3` | pull_request | [48553370118](https://github.com/derekblair/math-proofs/actions/runs/48553370118) | success | 13:10:43 → 13:13:50 |
| `4a469de1e` | push | [48555914979](https://github.com/derekblair/math-proofs/actions/runs/48555914979) | success | 13:24:27 → 13:27:18 |
| `4a469de1e` | pull_request | [48555925807](https://github.com/derekblair/math-proofs/actions/runs/48555925807) | success | 13:24:31 → 13:27:32 |
| `bf755a81c` | push | [48557128209](https://github.com/derekblair/math-proofs/actions/runs/48557128209) | success | 13:30:55 → 13:33:39 |
| `bf755a81c` | pull_request | [48557140411](https://github.com/derekblair/math-proofs/actions/runs/48557140411) | success | 13:30:59 → 13:33:41 |

The log of run 48557128209 (final Lean sources) was downloaded with `gh run view 48557128209 --log` and checked:

- It ends with `Build completed successfully (18470 jobs)`.
- It builds `MathProofs.PosetSharedMiddle.Main` and the eight ACPP modules downstream of the files changed since the previous run, and replays the rest from Lake's cache.
- It contains no `declaration uses 'sorry'`.
- Apart from Lake's repository-wide module-system notice (§I.8), it shows no warning or error on these files.

The commit that adds this Part II changes no Lean file, so its own CI runs are not listed.

## II.10 Paper

- **What it claims now.** The abstract, §1 and §13 say that the margin is proved only conditionally, from the four inputs. New: §11, "The argument of Aires, Chan, Pak and Panova", with:
  - Definition 11.1: the four inputs, with sources;
  - Theorem 11.2: `acppParametric_of_cited`;
  - Corollary 11.3: `headline_of_cited` and `acppTheorem13`;
  - a proof outline that records where the formal proof is organized differently (§II.2).

  The Lean table in §12 gains eight rows. §13 adds that the inputs are transcribed from ACPP and were not compared with [BFT95] or [KL91]. [KL91] is added to the references.
- **Build.** As in §I.12, in the preprint folder:
  ```
  SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --untrusted paper.tex
  ```
  Exit 0. The TeX log has no warnings, overfull or underfull boxes, or undefined references. A second build in a scratch directory gave a byte-identical PDF.
  - `paper.tex` SHA-256: `33ed3a8961682977cca366af1709632e9e088f8b9199c8e47efcd871fe1f5207`
  - `paper.pdf` SHA-256: `8cedcd29b8668ff1162667320ab1636ed5f3831ae0cfed7c54d2c1bf5d5672f6`
  - 9 pages, US letter.
- **Visual check.** All 9 pages were rendered with `pdftoppm -r 60` and inspected; the changed pages (1, 2, 7, 8, 9) were read in full.

## II.11 The exact remaining gap

`headline_of_cited : CitedInputs → ACPPLemma23 → Headline`. The hypotheses, as transcribed in `ACPP/Defs.lean` with ACPP's wording:

- `KahnLinial` (ACPP Lemma 2.1, cited from [KL91, p. 365] and [AK25a, Cor. 5.1(b)]): for distinct `x, y` with `h(x) ≤ h(y)`, `P[f(y) < f(x)] ≤ 1 − e⁻¹`.
- `BFTCasesAB` ([BFT95, Thms 4.1, 4.2]): a BFT triple in Case A or B has `P[f(y) < f(x)] ≥ 1/3`.
- `BFTCaseDIneq` ([BFT95, (5.2), (5.5), (5.7)–(5.8)], as quoted in ACPP (2.1)–(2.2)): a BFT triple in Case D has `2a₂ + 2a₃ ≤ S`, `4a₁a₃ ≤ a₂²` and `7 ≤ 9S + 7a₁ + 3a₂ + 3a₃`.
- `ACPPLemma23` (ACPP Lemma 2.3): a BFT triple in Case C has `max{δ(P; x, y), δ(P; y, z)} > 67/242`.

`CitedInputs` is the conjunction of the first three. These four statements are exactly what ACPP v2's proof of Theorem 1.3 uses and §§2–4 do not prove.

This gap is smaller than Part I's. `acppParametric_of_cited` derives `ACPPParametric` from it, so what remains unformalized is four specific statements about BFT triples and pairs, in place of the whole argument of §§2–4.

Of the brief's target list, two items are not formalized:

- Lemma 2.1 is the Kahn–Linial bound, which [KL91] proves with the Brunn–Minkowski inequality.
- Lemma 2.3's proof in Appendix A rests on [BFT95]: Lemma 6.2 (for (A.1)), the packing lemma 2.2 (for (A.5)), the monotonicity lemma 2.3, and the formulas (2.9)–(2.10). It also rests on the packed sequences of [KS84, §3].

The two other [BFT95] inputs, Theorems 4.1 and 4.2 and the three Case D inequalities, are cited by ACPP without proof.

Closing the gap means formalizing those results. If any of the four transcriptions were stronger than the source, the conditional theorems could be vacuous. They were checked by hand against ACPP v2, but not against [BFT95] or [KL91].

## II.12 Files changed by this lane

- Merge of `master` (`7f1aef190`): `CONTENTS.md` (conflict, union), plus master's own changes.
- `lean/MathProofs/PosetSharedMiddle/ACPP/` (new): `Expect`, `Defs`, `Swap`, `Component`, `CaseD`, `Dual`, `Structure`, `ChooseTriple`, `Displacement`, `Theorem13`.
- `lean/MathProofs/PosetSharedMiddle/Main.lean`: imports `ACPP/Theorem13`, adds `headline_of_cited`, and updates the module docstring.
- `CONTENTS.md`: the #318 entry now names `headline_of_cited` and the four inputs.
- `lean/docs/poset-shared-middle-budget.md`, `preprints/poset-shared-middle-budget/paper.tex` and `paper.pdf`, and `VERIFY-318.md`.

## Appendix C: `Audit318b.lean` (SHA-256 `b89a3fb159fdedeb12950b2862c6cec26bec0e20550f3248a22b8032c62fb76d`)

```lean
import MathProofs.PosetSharedMiddle.Main
open PosetSharedMiddle
#print axioms headline_of_cited
#print axioms acppParametric_of_cited
#print axioms acppParametricConnected_of_cited
#print axioms acppTheorem13
#print axioms acppParametric_of_connected
#print axioms acppCorollary22
#print axioms acppLemma24
#print axioms bftR_ge
#print axioms bftR_nonneg
#print axioms acppLemma31
#print axioms bft_structure
#print axioms acppLemma32
#print axioms acppLemma41
#print axioms lemma42_param
#print axioms acppLemma42
#print axioms TripleShape.prob_independent
#print axioms TripleShape.alpha_ge
#print axioms TripleShape.beta_ge
#print axioms TripleShape.height_x
#print axioms TripleShape.height_z
#print axioms claim44
#print axioms le_maxDisp_of_first
#print axioms q2_le_expBefore
#print axioms prob_blockRestrict
#print axioms balance_le_of_isBlock
#print axioms isBFTTriple_toDual
#print axioms pairBalance_eq_half_of_card_two
#print axioms headline_of_acppParametric
#print axioms components
#check @headline_of_cited
#check @acppTheorem13
#check @acppParametric_of_cited
#print CitedInputs
#print ACPPLemma23
```

## Appendix D: `Neg318b.lean` (SHA-256 `a9fcf8a56fc30338e77eb096c35a7baa763bae73fbc769e9f5e4a5fe73390c59`)

```lean
import MathProofs.PosetSharedMiddle.Main
open PosetSharedMiddle
axiom neg_lemma23 : ACPPLemma23
theorem neg_headline_23 (h : CitedInputs) : Headline := headline_of_cited h neg_lemma23
theorem neg_sorry_cited : CitedInputs := sorry
theorem neg_headline_sorry : Headline := headline_of_cited neg_sorry_cited neg_lemma23
#print axioms neg_headline_23
#print axioms neg_headline_sorry
```

# Part III: formalization lane `math-formalize3-318` (nibbles), 2026-12-10

- **Brief.** Tranche 3, after Part II's PARTIAL verdict. In order:
  1. merge current `master` if it has moved, resolving conflicts by union; push; confirm CI green and the PR mergeable, with no statement weakened;
  2. discharge the remaining hypotheses, largest faithful increment first: `ACPPLemma23` (ACPP Lemma 2.3, proved in ACPP's Appendix A, read verbatim), then the components of `CitedInputs`: ACPP Lemma 2.1, [BFT95, Thms 4.1, 4.2] as transcribed, and the Case D inequalities (2.1)–(2.2). Each transcription is checked against its source first; a transcription stronger than its source is to be fixed and re-derived, not proved in the stronger form;
  3. if all four are infeasible, deliver the largest proved increment, restate the remaining gap as a strictly smaller explicit hypothesis, and report PARTIAL, without weakening `Headline`, `ACPPParametric`, `CitedInputs` or `ACPPLemma23`.
- **Start.** PR #318 at `a24ecc449`, draft, MERGEABLE and CLEAN, CI green on both events (§II.9 and runs 48558368631, 48558378742). `master` had moved from `197cc5db3` to `1847c25b3`. Same worktree, detached HEAD; pushes are fast-forward.
- **Lane commits.**
  - `51fb81505`: new modules `ACPP/Packed`, `PackedMono`, `CaseA`, `CaseC`, `CaseDIneq`; changes to `Expect`, `Swap`, `Defs` and `Main`, which proves `headline_of_bft`.
  - `dabf5c365`: merge of `origin/master` at `1847c25b3` (§III.1).
  - `760278068`: (5.6)–(5.8) become theorems of their own (`bftIneq56`, `bftIneq57`, `bftIneq58`), with no hypothesis; docstrings of `Main`. The Lean sources are final as of this commit.
  - A last commit adds this Part III, updates `lean/docs/poset-shared-middle-budget.md` and `CONTENTS.md`, and rebuilds the paper (§III.10). It makes no Lean change.
- **Toolchain.** Unchanged: Lean 4.35.0, Mathlib `56a005855ea1`; the merge of `master` changed neither. Nothing was installed. Modules were built one at a time under `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0`; the largest RSS was 3.65 GB. Free disk stayed at about 507 GB.

## Verdict: PARTIAL

**Proved in Lean** (namespace `PosetSharedMiddle`), with only the standard axioms:

| Source | Lean | Hypotheses |
|---|---|---|
| ACPP v2, Lemma 2.3, by the proof of its Appendix A | `acppLemma23_of_packing : KahnLinial → KSPacking → ACPPLemma23` | Lemma 2.1, the packing lemma |
| [BFT95, Lemmas 6.1, 6.2] (Appendix A cites 6.2) | `bftLemma61`, `bftLemma62` | the packing lemma |
| [BFT95, (2.7)–(2.10)] = ACPP (A.2): the height of a packed pair | `IsPacked.exists_level` | none |
| [BFT95, Lemma 2.3] for `B ≤ 67/242`: `H(B, ε)` does not increase with `ε` | `packPhi_anti` | none |
| ACPP Claims A.1, A.2 and (A.7) | `claimA1`, `claimA2`, `packPhi_one_ge_of_eq`, `packPhi_ge_of_le_vq` | none |
| [BFT95, Thm 4.1]: Case A | `bftCaseA` | none |
| ACPP's citation of [BFT95, Thms 4.1, 4.2] | `bftCasesAB_of_caseB : BFTCaseB → BFTCasesAB` | [BFT95, Thm 4.2] |
| [BFT95, (5.1), Lemma 5.1, (5.3), (5.4), (5.6)–(5.8)] | `bftIneq51`, `bftLemma51`, `bftLemma51'`, `bftIneq53`, `bftIneq54`, `bftIneq56`, `bftIneq57`, `bftIneq58` | none |
| [BFT95, (5.5)]: `4a₁a₃ ≤ a₂²` for every BFT triple | `bftIneq55` | [BFT95, Thm 3.2] |
| ACPP (2.1)–(2.2), as cited from [BFT95] | `bftCaseDIneq_of_crossProduct : BFTCrossProduct → BFTCaseDIneq` | [BFT95, Thm 3.2] |
| `CitedInputs` | `citedInputs_of_bft` | Lemma 2.1, [BFT95, Thms 3.2, 4.2] |
| PR #318's headline | `headline_of_bft : KahnLinial → KSPacking → BFTCaseB → BFTCrossProduct → Headline` | Lemma 2.1, the packing lemma, [BFT95, Thms 3.2, 4.2] |

`Headline`, `ACPPParametric`, `CitedInputs`, `ACPPLemma23`, and the components of `CitedInputs` are unchanged from Part II. `git diff a24ecc449 HEAD` removes no line from `Statement.lean`, and in `ACPP/Defs.lean` it removes only docstring lines. `Headline` is **not** proved: it rests on four results from the literature that are not formalized (§III.11).

Against the brief's list:

- `ACPPLemma23`: proved, from Lemma 2.1 and the packing lemma.
- Lemma 2.1 (`KahnLinial`): not formalized.
- [BFT95, Thms 4.1, 4.2]: Theorem 4.1 proved outright. Theorem 4.2 is not formalized (`BFTCaseB`).
- The Case D inequalities: `2a₂ + 2a₃ ≤ S` ((5.8)) and `7 ≤ 9S + 7a₁ + 3a₂ + 3a₃` ((5.7)) proved outright; `4a₁a₃ ≤ a₂²` ((5.5)) from [BFT95, Thm 3.2] (`BFTCrossProduct`).

## III.1 Merging `master`

`master` had moved from `197cc5db3` to `1847c25b3` (PR #137 and the work it merged). `git merge origin/master` gave one conflict, in `CONTENTS.md` under "Additional preprints". It was resolved by union: master's #137 entry and this PR's #318 entry are both kept, in PR order. After the merge, `git diff origin/master -- CONTENTS.md` showed exactly the #318 line added. `lean/Mathproofs.lean` merged cleanly: master's import list is intact, and this PR still adds exactly one line, `import MathProofs.PosetSharedMiddle.Main`. Master's new Lean modules (`NestedThreshold/`) use neither the `PosetFiber` nor the `PosetSharedMiddle` namespace, and master changed no toolchain, Lake or workflow file. The merge commit `dabf5c365` was pushed as a fast-forward of the PR branch (CI: §III.9).

## III.2 Reading the sources

- **ACPP v2.** The PDF of Part II (SHA-256 `0ef795da…0890332`). Appendix A was read verbatim again; the definition of packed pairs (`IsPacked`) and (A.1)–(A.7) are transcribed from it.
- **[BFT95].** G. Brightwell, S. Felsner and W. T. Trotter, *Balancing pairs and the cross product conjecture*, Order 12 (1995), 327–349.
  - The published article: scan, SHA-256 `3c42167f7774e5a3b34b4f942d5c0d9d46af8ed017d1bba6d0a22bef8eeda372`. Pages 331–332 (Lemma 2.1, the packed sequences, (2.7)–(2.10), Lemmas 2.2 and 2.3) were rendered and read.
  - A preprint text of the same paper, SHA-256 `98e3a1baebcbc16291514bcf633e98cb7ec392202ade2ddb73e118d3466b18ad`, converted with `pdftotext -layout`. It was read for §§3–6: Theorem 3.2, Theorems 4.1 and 4.2, §5 and Lemmas 6.1 and 6.2. The docstrings of `ACPP/CaseA.lean`, `CaseC.lean` and `CaseDIneq.lean` quote it.
- **[FT93].** S. Felsner and W. T. Trotter, *Balancing pairs in partially ordered sets*, in Combinatorics, Paul Erdős is Eighty, Vol. 1 (1993), 145–157; SHA-256 `b5f69acab4a4494184ea4c52c0ee85f10afa74d27d95cfe2efadf18638a4b232`. Read for Lemmas 2.1–2.3 and Theorem 2.4, the conditions on the sequences of a poset.
- [KS84] (Kahn and Saks, *Balancing poset extensions*, Order 1 (1984), 113–126) and [KL91] were not obtained. Statements attributed to [KS84] are taken from [BFT95] and [FT93].

The three new hypotheses, checked against [BFT95]:

- `BFTCaseB` is [BFT95, Thm 4.2], "If Case B holds, then Prob(x < y) ≤ 2/3", that is `P[f(y) < f(x)] ≥ 1/3`. BFT's Case B ("`y < z`, `x ∥ y` and `x ∥ z`") and the triple conditions are those of `CaseB` and `IsBFTTriple`. BFT's Case A ("`x < z` and `y < z`") omits ACPP's `x ∥ y`, which holds for every BFT triple in Case A: `x < y` would make a chain, and `y < x` would give `h(y) < h(x)`.
- `BFTCrossProduct` is [BFT95, Thm 3.2], "For any finite poset `P`, `L(1,1)L(2,2) ≤ L(1,2)L(2,1)`, and therefore `p(1,1)p(2,2) ≤ p(1,2)p(2,1)`", for distinct `x, y, z`, with BFT's `p(i, j)`, which is `bftP`.
- `KSPacking`: §III.3.

The proof of [BFT95, Thm 4.2] is a sketch: after reducing to sequences satisfying (2.1)–(2.6) and a height bound involving `b₂`, it says "It turns out that the worst case occurs in Case (ii) with `k = 3`. For this value of `k`, it may be verified that `B ≥ 0.335`". Neither step is carried out, so formalizing Theorem 4.2 needs a complete proof first. It is left as the hypothesis `BFTCaseB`.

## III.3 The packing lemma, and [BFT95, Lemma 2.2] as printed

[BFT95, Lemma 2.1] collects, from [KS84], conditions (2.1)–(2.6) on the sequences `a_i = P[f(y) − f(x) = i]` and `b_i = P[f(x) − f(y) = i]` of an incomparable pair. On the scan (p. 331), (2.5) `a_{i+1} ≤ a_i + a_{i+2}` and (2.6) `a²_{i+1} ≥ a_i a_{i+2}`, and the same for `b`, are printed "for `i ≥ 2`". [BFT95, Lemma 2.2] (p. 332), which BFT take from [KS84] without proof: "Suppose that `({a_i}, {b_i})` is any two-way sequence satisfying inequalities (2.1) through (2.6), with `∑ b_i = B`, and `b₁/B = ε`. Then there is a packed sequence with the same values of `B` and `ε`, and height no greater than that of `({a_i}, {b_i})`."

Read literally, Lemma 2.2 is false, and requiring (2.6) also at `i = 1` does not repair it. `check_lemma22.py` (Appendix H) checks two pairs in exact rational arithmetic:

1. `B = 1/4`, `ε = 1/2`: `b₁ = 1/8`, `b₂ = ⋯ = b₃₀ = 1/232`, `(a₁, a₂, a₃, a₄) = (1/8, 1/8, 1/4, 1/4)`, and all other terms `0`. It satisfies (2.1)–(2.6) as printed. Its height is `∑ i(a_i − b_i) = 17/8 − 17/8 = 0`. The packed pair with these parameters is in case (i) with `k = 3`, and by (2.9) its height is `H(1/4, 1/2) = 4 − (1/2)(3/2)⁴ = 47/32`. Both sequences fail (2.6) at `i = 1`.
2. `B = 1/4`, `ε = 1`: `a = (1/4, 1/2)`, `b = (1/4)`, and all other terms `0`. It satisfies (2.1)–(2.6) as printed, and (2.6) at `i = 1`. Its height is `1/4 + 1 − 1/4 = 1`. The packed pair is in case (ii) with `k = 1`: `a = (1/4, 3/8, 1/8)`, `b = (1/4)`, of height `H(1/4, 1) = 9/8` by (2.10). It fails (2.5) at `i = 1`: `a₂ = 1/2 > a₁ + a₃ = 1/4`.

For posets, [FT93] states both conditions from `i = 1`, after [KS84]: "Lemma 2.3. For each `i ≥ 1`, `a_{i+1} ≤ a_i + a_{i+2}` and `b_{i+1} ≤ b_i + b_{i+2}`", and "Theorem 2.4. The sequences `{a_i : i ≥ 1}` and `{b_i : i ≥ 1}` are log-concave, i.e., for each `i ≥ 1`, `a²_{i+1} ≥ a_i a_{i+2}` and `b²_{i+1} ≥ b_i b_{i+2}`." So neither pair is the pair of sequences of a poset. Neither refutes a use of Lemma 2.2 in [BFT95] or ACPP that we know of, since each applies the lemma to the sequences of a poset. The script also checks both conditions from `i = 1` on every ordered incomparable pair of the naturally labelled posets with at most 6 elements. Command and output (exit 0):

```
$ python3 -I check_lemma22.py check_hyps.py
1. (2.5), (2.6) for i >= 2, as printed
  B = 1/4  epsilon = b_1/B = 1/2
  conditions: {'2.1': True, '2.2': True, '2.3': True, '2.4': True, '2.5': True, '2.6': True}
  height = 0  packed H(B, epsilon) = 47/32 (level 3 )
  (2.5) at i = 1 for a, b: True True
  (2.6) at i = 1 for a, b: False False
  LEMMA 2.2 FAILS in this reading: height 0 < 47/32
2. (2.6) from i = 1, (2.5) for i >= 2
  B = 1/4  epsilon = b_1/B = 1
  conditions: {'2.1': True, '2.2': True, '2.3': True, '2.4': True, '2.5': True, '2.6': True}
  height = 1  packed H(B, epsilon) = 9/8 (level 0 )
  (2.5) at i = 1 for a, b: False True
  (2.6) at i = 1 for a, b: True True
  LEMMA 2.2 FAILS in this reading: height 1 < 9/8
posets with at most 6 elements, ordered incomparable pairs: 86340
  (2.5) from i = 1: OK on 427138 instances;  (2.6) from i = 1: OK on 427138 instances
wall=1.97 s maxrss=34752 KB
```

We did not settle whether Lemma 2.2 holds with (2.5) and (2.6) both required from `i = 1`. `search_lemma22.py` (Appendix J) searches for counterexamples under the three readings: it hill-climbs on `height − H(B, ε)` in floating point, over pairs of sequences satisfying (2.1)–(2.4) and `B ≤ 1/3`, with up to 21 terms in `a` and 26 in `b`. It finds the failures of the first two readings, and none for the third:

| Reading | Seed | Time | Starts | Feasible starts | Least `height − H(B, ε)` | Where | Counterexample |
|---|---|---|---|---|---|---|---|
| (2.5), (2.6) for `i ≥ 2` | 1 | 60 s | 43,754 | 5,842 | `−3.9·10⁷` | `B ≈ 2.4·10⁻¹⁸`, `ε ≈ 1.0·10⁻⁶` | yes |
| (2.6) from `i = 1` | 1 | 60 s | 2,486,077 | 15,554 | `−0.125` | the second pair above | yes |
| (2.5), (2.6) from `i = 1` | 1 | 150 s | 6,258,118 | 31,495 | `5.8·10⁻⁹` | `B ≈ 0.241`, `ε = 1` | none |
| (2.5), (2.6) from `i = 1` | 2 | 150 s | 6,693,136 | 33,624 | `9.6·10⁻⁸` | `B ≈ 0.278`, `ε = 1` | none |
| (2.5), (2.6) from `i = 1` | 3 | 150 s | 6,184,883 | 31,111 | `6.0·10⁻⁸` | `B ≈ 0.196`, `ε = 1` | none |
| (2.5), (2.6) from `i = 1` | 4 | 150 s | 6,129,375 | 30,802 | `3.8·10⁻⁸` | `B ≈ 0.300`, `ε = 1` | none |

Each row is `python3 -I search_lemma22.py MODE SECONDS SEED`, with `MODE` = `printed`, `lc1` or `both1`; all six exit 0, run in parallel. Under the third reading the least values are attained at pairs that are nearly packed (case (ii) with `k = 1`), where the difference is `0`. The search covers `ε ≥ 10⁻⁶` only (the script's docstring says why), and finding no counterexample is evidence, not a proof.

So `KSPacking` is stated for posets: [BFT95, Lemmas 2.1 and 2.2] composed, as ACPP's (A.5) and [BFT95]'s proof of Lemma 6.1 apply them, and only for `B ≤ 67/242`, the range of Appendix A ([BFT95] allows `B ≤ 1/3`). Its proof in the literature is Lemma 2.2 applied to the sequences of a poset. That needs (2.5) and (2.6) from `i = 1`, or some other property of posets, and a proof of Lemma 2.2 under it. This lane did not check such a proof and did not formalize one. A finite check found no counterexample to `KSPacking` itself (§III.11).

## III.4 Proof architecture

`lean/docs/poset-shared-middle-budget.md` has the module table. The five new modules:

- `Packed`: packed pairs (`IsPacked`), the height `seqHeight`, the levels `PackLevel`, and the height formula `packPhi` of each level; `IsPacked.exists_level` gives (A.2), with the ranges (2.7)–(2.8).
- `PackedMono`: [BFT95, Lemma 2.3] (`packPhi_anti`); Claims A.1 and A.2 and (A.7); `H(B, 1) > 2` for `B < 3/22`.
- `CaseA`: [BFT95, Thm 4.1]; `bftCasesAB_of_caseB`.
- `CaseC`: [BFT95, Lemmas 6.1 and 6.2]; ACPP Lemma 2.3.
- `CaseDIneq`: [BFT95, §5].

Three modules gain lemmas:

- `Expect`: the union bound `prob_or_le`.
- `Swap`: `prob_le_of_injective`. Two further lemmas, `prob_le_of_swap_next` and `prob_le_of_swap_prev`, bound the probability of an event by swapping an element with an incomparable neighbour chosen in each linear extension. With `LinExt.exists_incomp_between`, they give BFT's injection in Lemma 5.1.
- `Defs`: `KSPacking`, `BFTCaseB`, `BFTCrossProduct`.

`Main` adds `citedInputs_of_bft` and `headline_of_bft`.

Where the formal proof is organized differently from the sources:

- **[BFT95, Lemma 2.3].** BFT show that the derivative in `ε` is negative within each case ((2.11)–(2.14)) and use continuity across cases. Lean proves the monotonicity within each level by Bernoulli's inequality, with the sign conditions of (2.11) and (2.13). Across levels it uses the intermediate value theorem and the agreement of adjacent levels on their common boundary. It is proved only for `B ≤ 67/242`, which is all that ACPP uses ("we invoke `67/242 < 1 − 1/√2 ≈ 0.293` to use this lemma").
- **(5.1).** BFT bound `∑ (i + j) p(i, j)` from below cell by cell. Lean proves the bound pointwise, as an inequality between random variables on linear extensions (`bftIneq51_pointwise`), and takes expectations.
- **[BFT95, Lemma 6.2].** BFT bound `P[z, y, x consecutive]` by a third of `P[f(z) < f(x)]`, since three disjoint events are equally likely. Lean uses that `y, z, x` consecutive and `z, x, y` consecutive each have a gap of `2`, which gives the same bound `(2/3) · (3/22) = 1/11`.
- **Case A.** BFT's argument needs `b = P[f(y) = f(x) + 1] ≤ B`; Lean gets it from an adjacent swap, `b = P[f(x) = f(y) + 1]`.

## III.5 Fresh build (final sources, empty output directory, warnings as errors)

Every module was compiled with `lean -DwarningAsError=true -R . -o … -i …`, one at a time, into a new empty directory, in dependency order (log start `2026-12-10T15:36:25Z`, end `15:37:15Z`, 27 oleans):

| Module | exit | wall | max RSS | source SHA-256 (prefix) |
|---|---|---|---|---|
| `PosetSharedMiddle/Statement` | 0 | 0.99 s | 2.14 GB | `95ef323ddb1c4031` |
| `MathProofs/PosetPairShuffle` | 0 | 1.62 s | 3.43 GB | `00b4895d1f46c3ff` |
| `PosetSharedMiddle/Extension` | 0 | 1.22 s | 3.39 GB | `6aaeafaba8286c13` |
| `PosetSharedMiddle/Imposed` | 0 | 1.29 s | 3.39 GB | `cbda6f0724a27dbb` |
| `PosetSharedMiddle/Chain` | 0 | 1.71 s | 3.40 GB | `85f9ab35613e2537` |
| `PosetSharedMiddle/Binomial` | 0 | 1.27 s | 2.23 GB | `98e46d8e4a20641b` |
| `PosetSharedMiddle/SharedMiddle` | 0 | 1.22 s | 3.37 GB | `bf455cee747e1ace` |
| `PosetSharedMiddle/MarkedPath` | 0 | 1.34 s | 3.40 GB | `cbd24ec039422490` |
| `PosetSharedMiddle/FirstVertex` | 0 | 1.21 s | 3.38 GB | `805184897e068ea1` |
| `PosetSharedMiddle/Margin` | 0 | 1.00 s | 2.22 GB | `142e6d9d1300d0d0` |
| `PosetSharedMiddle/Balance` | 0 | 1.24 s | 3.39 GB | `c37db6d06b264720` |
| `PosetSharedMiddle/ACPP/Expect` | 0 | 1.37 s | 3.43 GB | `352335474b90415b` |
| `PosetSharedMiddle/ACPP/Packed` | 0 | 4.59 s | 2.45 GB | `5698f96a9cfbf636` |
| `PosetSharedMiddle/ACPP/Defs` | 0 | 1.30 s | 3.41 GB | `107a15aa4b412c6b` |
| `PosetSharedMiddle/ACPP/Swap` | 0 | 1.51 s | 3.42 GB | `91ab1980747bd741` |
| `PosetSharedMiddle/ACPP/Component` | 0 | 1.48 s | 3.45 GB | `415ba7c1ef187eb4` |
| `PosetSharedMiddle/ACPP/CaseD` | 0 | 3.60 s | 3.62 GB | `acccbef50f230734` |
| `PosetSharedMiddle/ACPP/Dual` | 0 | 1.29 s | 3.42 GB | `77c58f96f790df77` |
| `PosetSharedMiddle/ACPP/Structure` | 0 | 1.55 s | 3.56 GB | `c3cd5f3d62fc2d27` |
| `PosetSharedMiddle/ACPP/ChooseTriple` | 0 | 2.07 s | 3.54 GB | `9f7e232b4117ff5b` |
| `PosetSharedMiddle/ACPP/Displacement` | 0 | 2.51 s | 3.62 GB | `068807fd3d6bb45b` |
| `PosetSharedMiddle/ACPP/Theorem13` | 0 | 1.41 s | 3.53 GB | `2709f0fcdaee4019` |
| `PosetSharedMiddle/ACPP/CaseA` | 0 | 1.57 s | 3.42 GB | `3d56f2723700bdfa` |
| `PosetSharedMiddle/ACPP/PackedMono` | 0 | 3.39 s | 2.93 GB | `f17ce9447b202c70` |
| `PosetSharedMiddle/ACPP/CaseC` | 0 | 2.54 s | 3.58 GB | `314888e10879bc36` |
| `PosetSharedMiddle/ACPP/CaseDIneq` | 0 | 3.88 s | 3.65 GB | `b6269e0281fda5fa` |
| `PosetSharedMiddle/Main` | 0 | 1.21 s | 3.50 GB | `6bd68ee3481aab22` |

The 18 modules that this lane did not change have the same hashes as in §II.4. An earlier fresh build of `51fb81505`'s sources, into another empty directory, also passed for all 27 modules.

## III.6 Axiom audit

The driver `Audit318c.lean` (Appendix E, SHA-256 `6b41d0b6…e8c3`) imports `MathProofs.PosetSharedMiddle.Main`, prints the axioms of every new headline lemma, and prints the new statements. It was run against the oleans of §III.5. Output, exit 0:

```
'PosetSharedMiddle.headline_of_bft' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.citedInputs_of_bft' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.acppLemma23_of_packing' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftLemma62' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftLemma61' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.packing_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.prob_before_le_of_pairBalance_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftCaseA' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftCasesAB_of_caseB' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftCaseDIneq_of_crossProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftIneq51' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftIneq51_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftLemma51' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftLemma51'' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftIneq53' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftIneq54' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftIneq55' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftIneq56' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftIneq57' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftIneq58' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsPacked.exists_level' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.packPhi_anti' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.five_sub_le_packPhi_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.two_lt_packPhi_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.packPhi_one_ge_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.claimA1' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.claimA2' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.packPhi_ge_of_le_vq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.prob_le_of_swap_next' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.prob_le_of_swap_prev' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.LinExt.exists_incomp_between' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.prob_le_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.prob_or_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_cited' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.components' depends on axioms: [propext, Classical.choice, Quot.sound]
headline_of_bft : KahnLinial → KSPacking → BFTCaseB → BFTCrossProduct → Headline
citedInputs_of_bft : KahnLinial → BFTCaseB → BFTCrossProduct → CitedInputs
acppLemma23_of_packing : KahnLinial → KSPacking → ACPPLemma23
bftCasesAB_of_caseB : BFTCaseB → BFTCasesAB
bftCaseDIneq_of_crossProduct : BFTCrossProduct → BFTCaseDIneq
@bftIneq57 : ∀ {α : Type u_1} [inst : PartialOrder α] [inst_1 : Fintype α] {x y z : α},
  IsBFTTriple x y z → CaseD x y z → 7 ≤ 9 * bftS x y z + 7 * bftA1 x y z + 3 * bftA2 x y z + 3 * bftA3 x y z
@bftIneq58 : ∀ {α : Type u_1} [inst : PartialOrder α] [inst_1 : Fintype α] {x y z : α},
  IsBFTTriple x y z → CaseD x y z → 2 * bftA2 x y z + 2 * bftA3 x y z ≤ bftS x y z
def PosetSharedMiddle.KSPacking : Prop :=
∀ (β : Type) [inst : PartialOrder β] [inst_1 : Fintype β] (x y : β),
  Incomp x y →
    (prob fun L => L.Before y x) ≤ 67 / 242 →
      ∃ a b,
        IsPacked (prob fun L => L.Before y x) ((prob fun L => ↑(↑L x) = ↑(↑L y) + 1) / prob fun L => L.Before y x) a b ∧
          seqHeight a b ≤ height y - height x
def PosetSharedMiddle.BFTCaseB : Prop :=
∀ (β : Type) [inst : PartialOrder β] [inst_1 : Fintype β] (x y z : β),
  IsBFTTriple x y z → CaseB x y z → 1 / 3 ≤ prob fun L => L.Before y x
def PosetSharedMiddle.BFTCrossProduct : Prop :=
∀ (β : Type) [inst : PartialOrder β] [inst_1 : Fintype β] (x y z : β),
  x ≠ y → x ≠ z → y ≠ z → bftP x y z 1 1 * bftP x y z 2 2 ≤ bftP x y z 1 2 * bftP x y z 2 1
```

All 35 lemmas depend only on `propext`, `Classical.choice` and `Quot.sound`.

## III.7 Source scan (forbidden constructs)

`grep -rnw "sorry\|admit\|native_decide" lean/MathProofs/PosetSharedMiddle/` finds no match (exit 1), and `grep -rnE "^\s*(axiom|unsafe|@\[implemented_by|@\[extern)"` on the same directory finds none (exit 1). Two docstrings in `Swap.lean` that used the English word "admit" were reworded before the lane's first commit, so that the word scan is clean.

## III.8 Independent kernel replay (`leanchecker`)

The command of §I.6 (`MemoryMax=4G`, `timeout 600`), against the oleans of §III.5, for all 27 modules:

| Module | exit | wall | max RSS |
|---|---|---|---|
| `MathProofs.PosetSharedMiddle.Statement` | 0 | 1.19 s | 1.83 GB |
| `MathProofs.PosetPairShuffle` | 0 | 1.45 s | 2.98 GB |
| `MathProofs.PosetSharedMiddle.Extension` | 0 | 1.25 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.Imposed` | 0 | 1.27 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.Chain` | 0 | 1.31 s | 2.98 GB |
| `MathProofs.PosetSharedMiddle.Binomial` | 0 | 1.15 s | 1.88 GB |
| `MathProofs.PosetSharedMiddle.SharedMiddle` | 0 | 1.27 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.MarkedPath` | 0 | 1.27 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.FirstVertex` | 0 | 1.24 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.Margin` | 0 | 1.03 s | 1.88 GB |
| `MathProofs.PosetSharedMiddle.Balance` | 0 | 1.26 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Expect` | 0 | 1.27 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Packed` | 0 | 1.21 s | 2.05 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Defs` | 0 | 1.26 s | 2.99 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Swap` | 0 | 1.34 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Component` | 0 | 1.36 s | 3.00 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseD` | 0 | 1.49 s | 3.10 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Dual` | 0 | 1.28 s | 3.00 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Structure` | 0 | 1.33 s | 3.08 GB |
| `MathProofs.PosetSharedMiddle.ACPP.ChooseTriple` | 0 | 1.37 s | 3.08 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Displacement` | 0 | 1.51 s | 3.09 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Theorem13` | 0 | 1.28 s | 3.09 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseA` | 0 | 1.31 s | 2.99 GB |
| `MathProofs.PosetSharedMiddle.ACPP.PackedMono` | 0 | 1.40 s | 2.41 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseC` | 0 | 1.41 s | 3.09 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseDIneq` | 0 | 2.26 s | 3.09 GB |
| `MathProofs.PosetSharedMiddle.Main` | 0 | 1.30 s | 3.08 GB |
| `MathProofs.PosetSharedMiddle.NoSuchModule` | 1 | 0.52 s | 0.13 GB |

The control prints `uncaught exception: Could not find any oleans for: MathProofs.PosetSharedMiddle.NoSuchModule`.

## III.9 Negative controls and continuous integration

`Neg318c.lean` (Appendix F, SHA-256 `b610e304…b9231`) postulates the packing lemma and proves `BFTCaseB` with `sorry`. Output, exit 0:

```
Neg318c.lean:4:8: warning: declaration uses `sorry`
'neg_lemma23' depends on axioms: [neg_packing, propext, Classical.choice, Quot.sound]
'neg_headline' depends on axioms: [neg_packing, propext, sorryAx, Classical.choice, Quot.sound]
```

So a postulated or `sorry`-proved hypothesis shows up in `#print axioms`.

**Continuous integration.** The same workflow as §I.8. Every push of this lane passed, on both events. `51fb81505` was pushed together with the merge `dabf5c365`, so CI ran on the merge only.

| Commit | Event | Run | Conclusion | Created → updated (UTC, 2026-12-10) |
|---|---|---|---|---|
| `a24ecc449` (Part II's last) | push | [48558368631](https://github.com/derekblair/math-proofs/actions/runs/48558368631) | success | 13:37:34 → 13:39:46 |
| `a24ecc449` | pull_request | [48558378742](https://github.com/derekblair/math-proofs/actions/runs/48558378742) | success | 13:37:37 → 13:40:19 |
| `dabf5c365` (merge) | push | [48580406389](https://github.com/derekblair/math-proofs/actions/runs/48580406389) | success | 15:26:46 → 15:49:25 |
| `dabf5c365` | pull_request | [48580428057](https://github.com/derekblair/math-proofs/actions/runs/48580428057) | success | 15:26:52 → 15:43:58 |
| `760278068` (final Lean sources) | push | [48583463552](https://github.com/derekblair/math-proofs/actions/runs/48583463552) | success | 15:41:18 → 15:59:23 |
| `760278068` | pull_request | [48583480340](https://github.com/derekblair/math-proofs/actions/runs/48583480340) | success | 15:41:22 → 15:59:28 |

The log of run 48583463552 (final Lean sources) was downloaded with `gh run view 48583463552 --log` and checked:

- It ends with `Build completed successfully (18494 jobs)`.
- It builds all 27 modules of the PR, `MathProofs.PosetPairShuffle` and the 26 `MathProofs.PosetSharedMiddle` modules.
- It contains no `declaration uses 'sorry'` and no `error:`.
- On these files it shows only Lake's repository-wide module-system notice (§I.8), and the `info:` lines of the two `#print axioms` commands in `PosetPairShuffle.lean` (PR #122), which list `[propext, Classical.choice, Quot.sound]`.

Two `gh run watch` watchers exited with errors while the GitHub API was returning HTTP 503 and 504; the conclusions above were read afterwards with `gh run view`.

The commit that adds this Part III changes no Lean file, so its own CI runs are not listed.

## III.10 Paper

- **What it claims now.**
  - The abstract and §1: the margin is proved only conditionally, from four results from the literature: Lemma 2.1, the packing lemma, and [BFT95, Thms 3.2, 4.2]. The abstract also reports that [BFT95, Lemma 2.2] is false as printed.
  - New §12, "Three of the inputs from the results they cite":
    - packed pairs;
    - Definition 12.1, the three cited results;
    - Theorem 12.2: `acppLemma23_of_packing`, `bftCaseA` and `bftCaseDIneq_of_crossProduct`, with (5.7)–(5.8) outright;
    - Corollary 12.3: `headline_of_bft`;
    - a proof outline;
    - Remark 12.4: the two counterexamples of §III.3, and the conditions (2.5)–(2.6) from `i = 1` that hold for posets.
  - The Lean table in §13 gains six rows and is now a float. §14 says which inputs were compared with which source. [KS84] and [FT93] are added to the references.
- **Build.** As in §I.12, in the preprint folder:
  ```
  SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --untrusted paper.tex
  ```
  Exit 0. The TeX log has no warnings, overfull or underfull boxes, or undefined references. A second build in a scratch directory gave a byte-identical PDF.
  - `paper.tex` SHA-256: `f0a2beefdb9d5c28739f04cc47a1fcc315ed6d22e6b3656314498cb078bd893d`
  - `paper.pdf` SHA-256: `76d2ce810b1422ff0e15491b5be03649a05b8aebf77d03e01e37c567e3af6af8`
  - 11 pages, US letter.
- **Visual check.** All 11 pages were rendered with `pdftoppm -r 70` and inspected. On the first render the Lean table, set in a `center` block, did not fit on page 9 and left half of that page blank; it is now a `table` float (page 10). After the last change, to the abstract and Remark 12.4, pages 1, 9 and 11 were inspected again; the text of the other pages is unchanged.

## III.11 The exact remaining gap

`headline_of_bft : KahnLinial → KSPacking → BFTCaseB → BFTCrossProduct → Headline`. The hypotheses, in `ACPP/Defs.lean`:

- `KahnLinial` (ACPP Lemma 2.1, cited from [KL91, p. 365] and [AK25a, Cor. 5.1(b)]): for distinct `x, y` with `h(x) ≤ h(y)`, `P[f(y) < f(x)] ≤ 1 − e⁻¹`. Unchanged.
- `KSPacking` (the packing lemma of Kahn and Saks, [KS84, §3]; [BFT95, Lemmas 2.1–2.2]), for posets, as ACPP's (A.5) applies it: for incomparable `x, y` with `B = P[f(y) < f(x)] ≤ 67/242`, some packed pair with parameters `B` and `ε = P[f(x) = f(y) + 1]/B` has height at most `h(y) − h(x)`.
- `BFTCaseB` ([BFT95, Thm 4.2]): a BFT triple in Case B has `P[f(y) < f(x)] ≥ 1/3`.
- `BFTCrossProduct` ([BFT95, Thm 3.2]): `p(1,1) p(2,2) ≤ p(1,2) p(2,1)` for distinct `x, y, z`.

These are the results from the literature that the proofs of `ACPPLemma23`, `BFTCasesAB` and `BFTCaseDIneq` cite. Compared with the hypotheses of `headline_of_cited` (§II.11):

- `KahnLinial` is unchanged.
- `BFTCaseB` is the Case B half of `BFTCasesAB`; Case A is proved.
- `BFTCrossProduct` replaces `BFTCaseDIneq`. Of the latter's three inequalities, two are proved outright, and only `4a₁a₃ ≤ a₂²` uses `BFTCrossProduct` (`bftIneq55`).
- `KSPacking` replaces `ACPPLemma23`, which ACPP's Appendix A derives from it and `KahnLinial`.

The new hypotheses imply the old ones (`citedInputs_of_bft`, `acppLemma23_of_packing`), so as formulas they are not weaker. `KSPacking` in particular is not a weakening of `ACPPLemma23`, and `BFTCrossProduct` concerns all triples of distinct elements. The gap is smaller in what remains unformalized: ACPP's Appendix A, [BFT95, Thm 4.1, §§5–6], and the height formulas and monotonicity lemma of [BFT95, §2] are now kernel-checked. What remains are four results that these arguments cite. Closing the gap means formalizing:

- the Kahn–Linial bound, which [KL91] prove with the Brunn–Minkowski inequality;
- the packing lemma, for posets. This needs (2.5) and (2.6) from `i = 1` for the sequences of a poset ([FT93, Lemma 2.3, Thm 2.4], after [KS84]; the proof of (2.6) uses the Aleksandrov–Fenchel inequalities), and a proof of [BFT95, Lemma 2.2] under these conditions (§III.3);
- [BFT95, Thm 4.2], whose published proof is a sketch (§III.2);
- [BFT95, Thm 3.2], which BFT prove with the Ahlswede–Daykin four functions theorem. That theorem is in Mathlib as `four_functions_theorem` (checked in the pinned Mathlib).

**Finite checks of the four hypotheses.** `check_hyps.py` (Appendix G) tests the four hypotheses, and Cases A–D, in exact rational arithmetic. It covers all 5,230 naturally labelled posets on 2–6 elements and 420 random posets on 7 and 8 elements (seed 318). Command and last lines of output, exit 0, 51 s:

```
$ python3 -I check_hyps.py
n = 8 random {'posets': 5650, 'ks': 25184, 'ks_min_slack': 0.0, 'cp': 704622, 'caseA': 763, 'caseB': 1219, 'caseB_min': 0.38461538461538464, 'caseC': 36988, 'caseC_min': 0.3333333333333333, 'caseD': 8046, 'kl': 55467, 'kl_max': 0.5238095238095238}
ALL CHECKS PASSED
```

So, with no failure:

- `KSPacking` holds on 25,184 incomparable pairs with `B ≤ 1/3`, a wider range than the hypothesis's `67/242`. The least slack `h(y) − h(x) − H(B, ε)` is exactly `0`, so the bound is attained.
- `BFTCrossProduct` holds on 704,622 ordered triples.
- `BFTCaseB` holds on 1,219 Case B triples, with least value `5/13`.
- `KahnLinial` holds on 55,467 pairs, with largest value `11/21`.

`check_analysis.py` (Appendix I; exit 0, 16 s) is a floating-point scan of the analytic claims of `PackedMono` made before they were proved. Lean now proves them all.

## III.12 Files changed by this lane

- Merge of `master` (`dabf5c365`): `CONTENTS.md` (conflict, union), plus master's own changes.
- `lean/MathProofs/PosetSharedMiddle/ACPP/` (new): `Packed`, `PackedMono`, `CaseA`, `CaseC`, `CaseDIneq`.
- `lean/MathProofs/PosetSharedMiddle/ACPP/Expect.lean`, `Swap.lean`, `Defs.lean` (new lemmas and hypotheses; docstrings).
- `lean/MathProofs/PosetSharedMiddle/Main.lean`: imports `ACPP/CaseA`, `CaseC`, `CaseDIneq`; adds `citedInputs_of_bft` and `headline_of_bft`; updates the module docstring.
- `CONTENTS.md`: the #318 entry now names `headline_of_bft` and the four results.
- `lean/docs/poset-shared-middle-budget.md`, `preprints/poset-shared-middle-budget/paper.tex` and `paper.pdf`, and `VERIFY-318.md`.

## Appendix E: `Audit318c.lean` (SHA-256 `6b41d0b6790fd4e26309a00ea59eb0f80f75511df16ea5612c464521835fe8c3`)

```lean
import MathProofs.PosetSharedMiddle.Main
open PosetSharedMiddle
#print axioms headline_of_bft
#print axioms citedInputs_of_bft
#print axioms acppLemma23_of_packing
#print axioms bftLemma62
#print axioms bftLemma61
#print axioms packing_bound
#print axioms prob_before_le_of_pairBalance_le
#print axioms bftCaseA
#print axioms bftCasesAB_of_caseB
#print axioms bftCaseDIneq_of_crossProduct
#print axioms bftIneq51
#print axioms bftIneq51_pointwise
#print axioms bftLemma51
#print axioms bftLemma51'
#print axioms bftIneq53
#print axioms bftIneq54
#print axioms bftIneq55
#print axioms bftIneq56
#print axioms bftIneq57
#print axioms bftIneq58
#print axioms IsPacked.exists_level
#print axioms packPhi_anti
#print axioms five_sub_le_packPhi_one
#print axioms two_lt_packPhi_one
#print axioms packPhi_one_ge_of_eq
#print axioms claimA1
#print axioms claimA2
#print axioms packPhi_ge_of_le_vq
#print axioms prob_le_of_swap_next
#print axioms prob_le_of_swap_prev
#print axioms LinExt.exists_incomp_between
#print axioms prob_le_of_injective
#print axioms prob_or_le
#print axioms headline_of_cited
#print axioms components
#check @headline_of_bft
#check @citedInputs_of_bft
#check @acppLemma23_of_packing
#check @bftCasesAB_of_caseB
#check @bftCaseDIneq_of_crossProduct
#check @bftIneq57
#check @bftIneq58
#print KSPacking
#print BFTCaseB
#print BFTCrossProduct
```

## Appendix F: `Neg318c.lean` (SHA-256 `b610e304f943cedc8b4bc5245370059b389a43f8795ee633b3b887d27a6b9231`)

```lean
import MathProofs.PosetSharedMiddle.Main
open PosetSharedMiddle
axiom neg_packing : KSPacking
theorem neg_caseB : BFTCaseB := sorry
theorem neg_lemma23 (h : KahnLinial) : ACPPLemma23 := acppLemma23_of_packing h neg_packing
theorem neg_headline (h1 : KahnLinial) (h2 : BFTCrossProduct) : Headline :=
  headline_of_bft h1 neg_packing neg_caseB h2
#print axioms neg_lemma23
#print axioms neg_headline
```

## Appendix G: `check_hyps.py` (SHA-256 `0e74538e0a99d09273f68e36abf3aa572f7356721d83fa8b36483bc0e18a6225`)

```python
"""Sanity checks of the BFT/KS statements used as hypotheses, on small posets.
Naturally labelled posets (i < j in P implies i < j) on n <= 6 points, exhaustively,
plus random posets on 7..8 points. Exact rational arithmetic."""
import sys, itertools, random, math
from fractions import Fraction as Fr

def closures(n):
    # all transitively closed relations R subset of {(i,j): i<j}
    pairs = [(i, j) for i in range(n) for j in range(i+1, n)]
    res = []
    def rec(k, rel):
        if k == len(pairs):
            res.append(frozenset(rel)); return
        i, j = pairs[k]
        # option: not related (must stay consistent with transitivity later; we check at end)
        rec(k+1, rel)
        rel.add((i, j)); rec(k+1, rel); rel.discard((i, j))
    rec(0, set())
    out = []
    for R in res:
        ok = True
        for (a, b) in R:
            for (c, d) in R:
                if b == c and (a, d) not in R:
                    ok = False; break
            if not ok: break
        if ok: out.append(R)
    return out

def linexts(n, R):
    below = [0]*n
    for (a, b) in R: below[b] |= 1 << a
    exts = []
    def rec(placed, seq):
        if len(seq) == n:
            exts.append(tuple(seq)); return
        for v in range(n):
            if not (placed >> v) & 1 and (below[v] & ~placed) == 0:
                seq.append(v); rec(placed | (1 << v), seq); seq.pop()
    rec(0, [])
    pos = []
    for s in exts:
        p = [0]*n
        for k, v in enumerate(s): p[v] = k + 1
        pos.append(p)
    return pos

def lam(l, u):
    m = l // 2
    return (1+u)**m * ((1 + 2*u) if l % 2 == 0 else (1 + 2*u + 2*u*u))

def Phi(l, q, u):
    m = l // 2
    if l % 2 == 0:
        return m + Fr(5, 2) - q*(1+u)**m*(4*u*u + 5*u + 2)/(2*u)
    return m + 3 - q*(1+u)**(m+3)/u

def H(q, u):
    vals = []
    for l in range(0, 400):
        if q*lam(l, u) <= 1 <= q*lam(l+1, u):
            vals.append((l, Phi(l, q, u)))
    assert vals, (q, u)
    hs = set(v for _, v in vals)
    assert len(hs) == 1, vals
    return vals[0][1], [l for l, _ in vals]

stats = dict(posets=0, ks=0, ks_min_slack=None, cp=0, caseA=0, caseB=0, caseB_min=None,
             caseC=0, caseC_min=None, caseD=0, kl=0, kl_max=None)
def check(n, R):
    stats['posets'] += 1
    P = linexts(n, R)
    N = len(P)
    rel = set(R)
    def lt(a, b): return (a, b) in rel
    def inc(a, b): return a != b and not lt(a, b) and not lt(b, a)
    h = [Fr(sum(p[v] for p in P), N) for v in range(n)]
    def pr(f): return Fr(sum(1 for p in P if f(p)), N)
    # KL and KSPacking
    for x in range(n):
        for y in range(n):
            if not inc(x, y): continue
            B = pr(lambda p: p[y] < p[x])
            if h[x] <= h[y]:
                stats['kl'] += 1
                assert float(B) <= 1 - math.exp(-1) + 1e-12, ('KL', n, R, x, y)
                stats['kl_max'] = max(stats['kl_max'] or 0, float(B))
            if B <= Fr(1, 3):
                b1 = pr(lambda p: p[x] == p[y] + 1)
                e = b1 / B
                assert 0 < e <= 1
                Hv, ls = H(B, e)
                slack = (h[y] - h[x]) - Hv
                stats['ks'] += 1
                if stats['ks_min_slack'] is None or slack < stats['ks_min_slack']:
                    stats['ks_min_slack'] = slack
                assert slack >= 0, ('KS', n, sorted(R), x, y, B, e, h[y]-h[x], Hv)
    for x, y, z in itertools.permutations(range(n), 3):
        L = {}
        for (i, j) in [(1, 1), (1, 2), (2, 1), (2, 2)]:
            L[(i, j)] = sum(1 for p in P if p[y]-p[x] == i and p[z]-p[y] == j)
        stats['cp'] += 1
        assert L[(1, 1)]*L[(2, 2)] <= L[(1, 2)]*L[(2, 1)], ('CP', n, R, x, y, z)
        # BFT triple?
        if not (h[x] <= h[y] <= h[z] <= h[x] + 2): continue
        if not (inc(x, y) or inc(x, z) or inc(y, z)): continue
        caseA = lt(x, z) and lt(y, z) and inc(x, y)
        caseB = lt(y, z) and inc(x, y) and inc(x, z)
        caseC = inc(x, y) and inc(x, z) and inc(y, z)
        caseD = lt(x, z) and inc(x, y) and inc(y, z)
        B = pr(lambda p: p[y] < p[x])
        if caseA:
            stats['caseA'] += 1; assert B >= Fr(1, 3), ('A', n, R, x, y, z)
        if caseB:
            stats['caseB'] += 1; assert B >= Fr(1, 3), ('B', n, R, x, y, z)
            stats['caseB_min'] = min(stats['caseB_min'] or 1, B)
        if caseC:
            d1 = min(B, 1 - B); Bp = pr(lambda p: p[z] < p[y]); d2 = min(Bp, 1 - Bp)
            stats['caseC'] += 1
            assert max(d1, d2) > Fr(67, 242), ('C', n, R, x, y, z)
            stats['caseC_min'] = min(stats['caseC_min'] or 1, max(d1, d2))
        if caseD:
            stats['caseD'] += 1
            pij = lambda i, j: pr(lambda p: p[y]-p[x] == i and p[z]-p[y] == j)
            a1 = pij(1, 1); a2 = pij(1, 2) + pij(2, 1); a3 = pij(2, 2)
            S = B + pr(lambda p: p[z] < p[y])
            assert 2*a1 + a2 <= S and 2*a2 + 2*a3 <= S and 4*a1*a3 <= a2*a2 and 7 <= 9*S + 7*a1 + 3*a2 + 3*a3, ('D', n, R, x, y, z)

for n in range(2, 7):
    Rs = closures(n)
    for R in Rs:
        check(n, R)
    print('n =', n, 'naturally labelled posets:', len(Rs), dict((k, (float(v) if isinstance(v, Fr) else v)) for k, v in stats.items()), flush=True)
random.seed(318)
for n in (7, 8):
    for t in range(300 if n == 7 else 120):
        dens = random.choice([0.15, 0.25, 0.35, 0.5])
        R = set((i, j) for i in range(n) for j in range(i+1, n) if random.random() < dens)
        changed = True
        while changed:
            changed = False
            for (a, b) in list(R):
                for (c, d) in list(R):
                    if b == c and (a, d) not in R:
                        R.add((a, d)); changed = True
        check(n, frozenset(R))
    print('n =', n, 'random', dict((k, (float(v) if isinstance(v, Fr) else v)) for k, v in stats.items()), flush=True)
print('ALL CHECKS PASSED')
```

## Appendix H: `check_lemma22.py` (SHA-256 `ab64c05c3e660c5dc31a099355d3636191a391d7206f4952a0a42033f15a13b0`)

```python
"""[BFT95, Lemma 2.2] for sequences, in exact rational arithmetic (Order 12 (1995), p. 331-332).
  1. As printed, with (2.5) and (2.6) only for i >= 2: a pair of sequences satisfying
     (2.1)-(2.6) whose height is below that of the packed pair with the same B and epsilon.
  2. With (2.6) also at i = 1, but (2.5) only for i >= 2: a second such pair. It fails (2.5)
     at i = 1.
For the sequences of a poset, (2.5) and (2.6) hold from i = 1 ([FT93, Lemma 2.3, Thm 2.4],
after [KS84]), which excludes both pairs. This is checked on all naturally labelled posets
with at most 6 elements, with the enumeration of check_hyps.py.
Usage: python3 -I check_lemma22.py check_hyps.py"""
from fractions import Fraction as Fr
import sys, types


def lam(l, u):
    m = l // 2
    return (1+u)**m * ((1 + 2*u) if l % 2 == 0 else (1 + 2*u + 2*u*u))


def Phi(l, q, u):
    m = l // 2
    if l % 2 == 0:
        return m + Fr(5, 2) - q*(1+u)**m*(4*u*u + 5*u + 2)/(2*u)
    return m + 3 - q*(1+u)**(m+3)/u


def H(q, u):
    for l in range(400):
        if q*lam(l, u) <= 1 <= q*lam(l+1, u):
            return l, Phi(l, q, u)
    raise ValueError


def conditions(a, b, ch_from, lc_from):
    """(2.1)-(2.6) for a[1..], b[1..] (index 0 unused, zero-padded); (2.5) is required
    from i = ch_from and (2.6) from i = lc_from."""
    L = len(a) - 2
    return {
        '2.1': a[1] == b[1],
        '2.2': all(not (s[i] == 0 and s[i+1] != 0) for s in (a, b) for i in range(2, L)),
        '2.3': sum(a[1:]) + sum(b[1:]) == 1,
        '2.4': a[2] + b[2] <= a[1] + b[1],
        '2.5': all(s[i+1] <= s[i] + s[i+2] for s in (a, b) for i in range(ch_from, L)),
        '2.6': all(s[i+1]**2 >= s[i]*s[i+2] for s in (a, b) for i in range(lc_from, L)),
    }


def counterexample(name, a, b, ch_from, lc_from):
    assert len(a) == len(b)
    B = sum(b[1:])
    th = b[1]/B
    ok = conditions(a, b, ch_from, lc_from)
    h = sum(i*a[i] for i in range(1, len(a))) - sum(i*b[i] for i in range(1, len(b)))
    lev, Hp = H(B, th)
    print(name)
    print('  B =', B, ' epsilon = b_1/B =', th)
    print('  conditions:', ok)
    print('  height =', h, ' packed H(B, epsilon) =', Hp, '(level', lev, ')')
    print('  (2.5) at i = 1 for a, b:', a[2] <= a[1] + a[3], b[2] <= b[1] + b[3])
    print('  (2.6) at i = 1 for a, b:', a[2]**2 >= a[1]*a[3], b[2]**2 >= b[1]*b[3])
    assert all(ok.values()) and h < Hp
    print('  LEMMA 2.2 FAILS in this reading: height', h, '<', Hp)


# 1. As printed: (2.5) and (2.6) for i >= 2.
B, th, N = Fr(1, 4), Fr(1, 2), 30
c = B*(1 - th)/(N - 1)
M = (1 - B - 2*B*th)/2
b = [None, B*th] + [c]*(N - 1) + [Fr(0)]*4           # b_1..b_N, then zeros
a = [None, B*th, B*th, M, M] + [Fr(0)]*(len(b) - 5)   # a_1..a_4, then zeros
counterexample('1. (2.5), (2.6) for i >= 2, as printed', a, b, 2, 2)

# 2. (2.6) from i = 1, (2.5) for i >= 2.
a = [None, Fr(1, 4), Fr(1, 2)] + [Fr(0)]*4
b = [None, Fr(1, 4)] + [Fr(0)]*5
counterexample('2. (2.6) from i = 1, (2.5) for i >= 2', a, b, 2, 1)

# For posets, (2.5) and (2.6) hold from i = 1. Use the enumeration of check_hyps.py,
# without running its checks.
ch = types.ModuleType('ch')
src = open(sys.argv[1]).read().split('stats = dict(')[0]
exec(compile(src, sys.argv[1], 'exec'), ch.__dict__)
pairs = c5 = c6 = 0
for n in range(2, 7):
    for R in ch.closures(n):
        P = ch.linexts(n, R)
        Nn = len(P)
        rel = set(R)
        for x in range(n):
            for y in range(n):
                if x == y or (x, y) in rel or (y, x) in rel:
                    continue
                pairs += 1
                # s_i = P[f(y) - f(x) = i]: a for the pair (x, y), b for the pair (y, x)
                s = [Fr(sum(1 for p in P if p[y] - p[x] == i), Nn) for i in range(0, n + 2)]
                for i in range(1, n):
                    assert s[i+1] <= s[i] + s[i+2], ('2.5', n, R, x, y, i)
                    assert s[i+1]**2 >= s[i]*s[i+2], ('2.6', n, R, x, y, i)
                    c5 += 1
                    c6 += 1
print('posets with at most 6 elements, ordered incomparable pairs:', pairs)
print('  (2.5) from i = 1: OK on', c5, 'instances;  (2.6) from i = 1: OK on', c6, 'instances')
```

## Appendix I: `check_analysis.py` (SHA-256 `5933e669a3a32b3458aae9fa393028f5da592bcc85c5d051e49cdce1486577e3`)

```python
"""Float scan of the analytic claims used in the formal proof of ACPP Lemma 2.3."""
import math
def lam(l, u):
    m = l // 2
    return (1+u)**m * ((1 + 2*u) if l % 2 == 0 else (1 + 2*u + 2*u*u))
def Phi(l, q, u):
    m = l // 2
    if l % 2 == 0:
        return m + 2.5 - q*(1+u)**m*(4*u*u + 5*u + 2)/(2*u)
    return m + 3 - q*(1+u)**(m+3)/u
def level(q, u):
    for l in range(0, 100000):
        if q*lam(l, u) <= 1 <= q*lam(l+1, u):
            return l
    raise Exception
qmax = 67/242
worst = 0
for qi in range(1, 400):
    q = qmax*qi/399
    prev = None
    for ui in range(2000, 0, -1):   # u decreasing from 1
        u = ui/2000
        l = level(q, u)
        v = Phi(l, q, u)
        if prev is not None and v < prev - 1e-12:
            worst = min(worst, v - prev); print('NOT monotone', q, u, l, v, prev)
        prev = v
    # Claim A.1
    h1 = Phi(level(q, 1.0), q, 1.0)
    assert h1 >= (5 - 11*q)/2 - 1e-12, (q, h1)
print('monotone scan ok; worst', worst)
# sign conditions: odd level 2m+1 (k = m+2): need k*u >= 1 on region
for l in range(0, 60):
    for qi in range(1, 300):
        q = qmax*qi/299
        for ui in range(1, 3000):
            u = ui/3000
            if q*lam(l, u) <= 1 <= q*lam(l+1, u):
                m = l // 2
                if l % 2 == 1:
                    assert (m+2)*u >= 1, ('odd', l, q, u)
                else:
                    if m == 0:
                        assert u*u >= 0.5, ('l0', q, u)
                    else:
                        c = 4*(m+1)*u**3 + (5*m+4)*u**2 + 2*(m-1)*u - 2
                        assert c >= 0, ('even', l, q, u, c)
print('sign conditions ok')
# thresholds: m=1: tau=0.45 ; m=2 tau=1/3 ; m>=3 tau=1/(m+1)
def c(m, t): return 4*(m+1)*t**3 + (5*m+4)*t**2 + 2*(m-1)*t - 2
for m, t in [(1, 0.45), (2, 1/3)] + [(m, 1/(m+1)) for m in range(3, 200)]:
    assert c(m, t) > 0, (m, t)
    assert (1+t)**m*(1+2*t+2*t*t) < 242/67, (m, t, (1+t)**m*(1+2*t+2*t*t))
print('thresholds ok')
for k in range(2, 400):
    assert (1+1/k)**(k-1)*(1+2/k) < 242/67
print('odd thresholds ok')
```

## Appendix J: `search_lemma22.py` (SHA-256 `fd0e4af9a44e9b9d0b5edd99d53ff46e31a02da259f9740048ce82e36a5d45c3`)

```python
"""Randomized search for counterexamples to [BFT95, Lemma 2.2] for sequences, under three
readings of (2.5)-(2.6):
  printed : (2.5) and (2.6) for i >= 2, as printed in [BFT95] (Order 12 (1995), p. 331);
  lc1     : (2.6) from i = 1, (2.5) for i >= 2;
  both1   : (2.5) and (2.6) from i = 1, as [FT93, Lemma 2.3, Thm 2.4] state them for posets.
(2.1)-(2.4) are imposed as printed, and B <= 1/3. The search hill-climbs on
height - H(B, eps) in floating point; a negative value is a candidate counterexample,
to be confirmed in exact arithmetic. Only eps >= 1e-6 is searched: H(B, eps) grows without
bound as eps -> 0, and floating point cannot evaluate it once 1 + eps rounds to 1.
Usage: python3 -I search_lemma22.py MODE SECONDS SEED"""
import sys, math, random, time

MODE, SECS, SEED = sys.argv[1], float(sys.argv[2]), int(sys.argv[3])
assert MODE in ('printed', 'lc1', 'both1')
LC_FROM = 1 if MODE in ('lc1', 'both1') else 2      # first i (1-indexed) for (2.6)
CH_FROM = 1 if MODE == 'both1' else 2               # first i (1-indexed) for (2.5)
EPS_MIN = 1e-6


def lam(l, u):
    m = l // 2
    return (1 + u) ** m * ((1 + 2 * u) if l % 2 == 0 else (1 + 2 * u + 2 * u * u))


def phi(l, q, u):
    m = l // 2
    if l % 2 == 0:
        return m + 2.5 - q * (1 + u) ** m * (4 * u * u + 5 * u + 2) / (2 * u)
    return m + 3 - q * (1 + u) ** (m + 3) / u


def H(q, u):
    # lam is increasing in l; find l with q lam(l) <= 1 <= q lam(l + 1) by bisection
    lo, hi = 0, 1
    while q * lam(hi, u) < 1:
        hi *= 2
    assert q * lam(lo, u) <= 1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if q * lam(mid, u) <= 1:
            lo = mid
        else:
            hi = mid
    return phi(lo, q, u)


def build(da, db):
    # sequences from log-ratios d_i = log(s_{i+1}/s_i), with a_1 = b_1 (2.1)
    a, b = [1.0], [1.0]
    for d in da:
        a.append(a[-1] * math.exp(d))
    for d in db:
        b.append(b[-1] * math.exp(d))
    tot = sum(a) + sum(b)                              # (2.3)
    return [x / tot for x in a], [x / tot for x in b]


def feasible(a, b, tol=1e-12):
    A, Bs = a + [0.0, 0.0], b + [0.0, 0.0]
    if A[1] + Bs[1] > A[0] + Bs[0] + tol:              # (2.4)
        return False
    for s in (A, Bs):
        for i in range(CH_FROM - 1, len(s) - 2):       # (2.5): s_{i+1} <= s_i + s_{i+2}
            if s[i + 1] > s[i] + s[i + 2] + tol:
                return False
        for i in range(LC_FROM - 1, len(s) - 2):       # (2.6): s_{i+1}^2 >= s_i s_{i+2}
            if s[i + 1] ** 2 < s[i] * s[i + 2] - tol:
                return False
    return sum(b) <= 1 / 3 and b[0] / sum(b) >= EPS_MIN


def gap(a, b):
    B = sum(b)
    eps = b[0] / B
    h = sum((i + 1) * x for i, x in enumerate(a)) - sum((i + 1) * x for i, x in enumerate(b))
    return h - H(B, eps)


def shape(ds):
    # log-concave from i = LC_FROM: the log-ratios from index LC_FROM - 1 on are non-increasing
    k = LC_FROM - 1
    return ds[:k] + sorted(ds[k:], reverse=True)


def main():
    random.seed(SEED)
    t0 = time.time()
    starts = feas = 0
    best = (float('inf'), None)
    while time.time() - t0 < SECS:
        da = shape([random.uniform(-4, 2) for _ in range(random.randint(0, 20))])
        db = shape([random.uniform(-4, 2) for _ in range(random.randint(0, 25))])
        a, b = build(da, db)
        starts += 1
        if not feasible(a, b):
            continue
        feas += 1
        g = gap(a, b)
        step = 0.3
        for it in range(400):
            da2 = shape([d + random.gauss(0, step) for d in da])
            db2 = shape([d + random.gauss(0, step) for d in db])
            a2, b2 = build(da2, db2)
            if feasible(a2, b2):
                g2 = gap(a2, b2)
                if g2 < g:
                    da, db, a, b, g = da2, db2, a2, b2, g2
            if it % 100 == 99:
                step /= 2
        if g < best[0]:
            best = (g, (a, b))
    print('mode', MODE, 'seed', SEED, 'starts', starts, 'feasible starts', feas)
    g, (a, b) = best
    B = sum(b)
    print('least height - H(B, eps) = %.6g at B = %.6g, eps = %.6g' % (g, B, b[0] / B))
    print('  a =', ['%.6g' % x for x in a])
    print('  b =', ['%.6g' % x for x in b])
    print('CANDIDATE COUNTEREXAMPLE' if g < -1e-9 else 'no counterexample found')


main()
```

# Part IV: formalization lane `math-formalize4-318` (nibbles), 2026-12-10

- **Brief.** Tranche 4, after Part III's PARTIAL verdict. In order:
  1. merge current `master` if it has moved, resolving conflicts by union; push fast-forward; confirm CI green;
  2. discharge the four hypotheses of `headline_of_bft`, largest faithful increment first, each transcription checked against its source verbatim before proving: `BFTCrossProduct` ([BFT95, Thm 3.2]), `KahnLinial` (ACPP Lemma 2.1), `KSPacking` (the packing lemma for posets, with its conditions from `i = 1`) and `BFTCaseB` ([BFT95, Thm 4.2], whose published proof is a sketch, so that a complete proof must be derived and checked, not assumed). If all four are infeasible, deliver the largest proved increment and restate the gap as a strictly smaller explicit hypothesis, PARTIAL. Never weaken `Headline` or the earlier hypotheses;
  3. update the paper to claim exactly what Lean proves, and the `CONTENTS.md` entry.
- **Start.** PR #318 at `529024e38`, draft, MERGEABLE and CLEAN, CI green on both events (§IV.8). `master` at `1847c25b3`, already merged (§III.1). Same worktree, detached HEAD; pushes are fast-forward.
- **Lane commits.**
  - `0f3d07b1c`: new modules `ACPP/ListExt`, `Fishburn`, `Positions`, `LinExtList` and `CrossProduct`; `Main` proves `headline_of_kahnLinial_packing_caseB`; docstrings of `Defs` and `Main`.
  - `a22f02bb1`: `Main` states the Case D inequalities as a theorem with no hypothesis (`bftCaseDIneq`).
  - `b953381e5`: the docstring of `Fishburn.lean` no longer calls the proof "the standard one". It says that [BFT95] state Theorem 3.4 without proof, and that the Lean proof was not compared with the proofs they cite (§IV.2). The Lean sources are final as of this commit.
  - A last commit adds this Part IV, updates `lean/docs/poset-shared-middle-budget.md` and `CONTENTS.md`, and rebuilds the paper (§IV.9). It makes no Lean change.
- **Toolchain.** Unchanged: Lean 4.35.0, Mathlib `56a005855ea1`. Nothing was installed. Modules were built one at a time under `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0`; the largest RSS was 3.64 GB. Free disk stayed at about 507 GB.

## Verdict: PARTIAL

**Proved in Lean** (namespace `PosetSharedMiddle`), with only the standard axioms:

| Source | Lean | Hypotheses |
|---|---|---|
| [BFT95, Thm 3.4], Fishburn's inequality, multiplied out | `fishburn`, `fishburn_weak` | none |
| [BFT95, Lemma 3.5], multiplied out | `posCount_ratio_mono` | none |
| (\*\*) of [BFT95, §3], and its dual | `posCount_cross`, `rposCount_cross` | none |
| [BFT95, proof of Thm 3.2]: `L(i, j)` as a sum over the elements before `y` | `card_filter_listExts_split`, `card_bftEvent_eq` | none |
| [BFT95, Thm 3.2], in counts and in probabilities | `crossCount_mul_le`, `bftCrossProduct : BFTCrossProduct` | none |
| ACPP (2.1)–(2.2), as cited from [BFT95] | `bftCaseDIneq : BFTCaseDIneq` | none |
| PR #318's headline | `headline_of_kahnLinial_packing_caseB : KahnLinial → KSPacking → BFTCaseB → Headline` | Lemma 2.1, the packing lemma, [BFT95, Thm 4.2] |

`Headline`, `ACPPParametric`, `CitedInputs`, `ACPPLemma23`, the components of `CitedInputs`, and the four hypotheses of `headline_of_bft` are unchanged from Part III. `git diff 529024e38 b953381e5` changes no line of `Statement.lean`, and in `ACPP/Defs.lean` and `Main.lean` it removes only docstring lines. The definitions of `KSPacking`, `BFTCaseB` and `BFTCrossProduct` printed in §IV.5 are word for word those printed in §III.6. `headline_of_kahnLinial_packing_caseB` is `headline_of_bft` applied to `bftCrossProduct`. `Headline` is **not** proved: it rests on three results from the literature that are not formalized (§IV.10).

Against the brief's list:

- `BFTCrossProduct`: proved (`bftCrossProduct`), with Fishburn's inequality, which [BFT95] cite without proof.
- `KahnLinial`: not formalized.
- `KSPacking`: not formalized.
- `BFTCaseB`: not formalized; no complete proof was derived (§IV.10).

## IV.1 Merging `master`

`git fetch origin master` gave `1847c25b3`, the commit merged in §III.1 and an ancestor of `529024e38`, so there was nothing to merge; it was fetched again before each push, with the same result. Before each push, `git merge-base --is-ancestor origin/brian/poset-shared-middle-budget-20261207 HEAD` succeeded. The three pushes were fast-forwards: `529024e38..0f3d07b1c`, `0f3d07b1c..a22f02bb1` and `a22f02bb1..b953381e5`.

## IV.2 Reading the sources

[BFT95, §3] was read on the scan of the published article (SHA-256 `3c42167f…a372`, §III.2), pages 335–338, rendered at 110 dpi. Each statement below was checked against the scan before it was proved.

- **Theorem 3.2** (p. 335): "For any finite poset P, L(1, 1)L(2, 2) ≤ L(1, 2)L(2, 1), and therefore p(1, 1)p(2, 2) ≤ p(1, 2)p(2, 1)". For distinct `x, y, z` and `i, j ≥ 1`, `L(i, j)` is "the number of linear extensions λ of P in which h_λ(y) − h_λ(x) = i and h_λ(z) − h_λ(y) = j", and `p(i, j) = L(i, j)/L(P)`. This is `BFTCrossProduct`, unchanged since Part III. Its `bftP x y z i j` is the probability that `f(y) − f(x) = i` and `f(z) − f(y) = j`; positions in `LinExt` are counted from `0`, which leaves the differences unchanged.
- **Theorem 3.4** (p. 336): "Let P be a finite poset, and suppose that V and W are two up-sets in P. Then L(V)L(W)/(L(V ∪ W)L(V ∩ W)) ≤ |V|!|W|!/(|V ∪ W|!|V ∩ W|!) ≤ 1". Here `L(X)` is the number of linear extensions of the subposet on `X`.
  - BFT do not prove it: "This result was first proved by Fishburn [7], and a simpler proof, based on an inequality of Shepp [19], was supplied by Brightwell [2]." They use only "that, with V and W as above, L(V)L(W) ≤ L(V ∪ W)L(V ∩ W)".
  - `fishburn` is the first inequality multiplied out, and `fishburn_weak` is the weak form.
  - Both are stated for subsets `V, W` of an ambient finite poset that are up-sets of `V ∪ W`. This is Theorem 3.4 for the subposet on `V ∪ W`, and it includes up-sets of the ambient poset. The proof of Lemma 3.5 applies it to `V = Z \ {x}` and `W = Y \ {v, x}`, up-sets of the subposet on `Y \ {x}`.
- **Lemma 3.5** (p. 336): "Suppose x is a minimal element in a poset Y, and Z is an up-set of Y containing x. Then S₂(Z; x)/S₁(Z; x) ≤ S₂(Y; x)/S₁(Y; x)". Here `S_i(P; x)` is "the number of linear extensions λ of P in which h_λ(x) = i". `posCount_ratio_mono` is this inequality multiplied out, with `S_i(C; x) = posCount C x (i − 1)`.
- **(\*\*)** (p. 337): "f₁(A)f₂(B) ≤ f₂(A ∪ B)f₁(A ∩ B)". Here `f_j(A)` is the number "of linear extensions μ of U ∪ A in which h_μ(z) = j", for up-sets `A, B` of the set `I` of elements incomparable to `y`; `posCount_cross` states it for up-sets of the poset, such as `U ∪ A`. On p. 338, "the analogous inequality for the g_j follows by symmetry"; that is `rposCount_cross`, for down-sets, through the dual order.

The proof of Theorem 3.2 says "Our aim is to apply the Four Functions Inequality, Theorem 3.2, to the lattice 𝒰". The Four Functions Theorem is BFT's Theorem 3.3, so "Theorem 3.2" there is a misprint. It does not affect the proof.

The bibliography entries added to the paper for Fishburn and for Ahlswede and Daykin match BFT's references 7 and 1 (pp. 348–349). Fishburn's paper and Brightwell's proof were not obtained.

## IV.3 Proof architecture

`lean/docs/poset-shared-middle-budget.md` has the module table. The five new modules, in dependency order:

- `ListExt`: linear extensions of a finite subposet `C` as lists (`listExts`, `extCount`).
  - Counting by the first element (`card_filter_listExts`), and `L(C) = ∑_{w minimal} L(C \ {w})` (`extCount_eq_sum`).
  - Reversal and the dual order (`card_filter_listExts_toDual`).
  - Splitting at an element `y` (`splits`, `card_filter_listExts_split`). The splits are closed under `∩` and `∪`.
- `Fishburn`: [BFT95, Thm 3.4].
  - Let `N_M(Y)` count the strictly order-preserving maps from `Y` to `{0, …, M − 1}` (`strictMaps`). Then `N_M(V) N_M(W) ≤ N_M(V ∩ W) N_M(V ∪ W)` (`card_strictMaps_mul_le`), by Mathlib's four functions theorem for set families (`Finset.le_card_infs_mul_card_sups`).
  - `L(Y) C(M, |Y|) ≤ N_M(Y) ≤ L(Y) C(M + |Y| − 1, |Y|)` (`extCount_mul_choose_le`, `card_strictMaps_le`).
  - The theorem follows as `M → ∞`.
- `Positions`: `S_i` (`posCount`) and positions from the end (`rposCount`); [BFT95, Lemma 3.5] and (\*\*), by BFT's proofs. (\*\*) is trivial if `f₁(A) = 0` or `f₂(B) = 0`. If `B` has an element below `z`, it follows from Fishburn's inequality; if `z` is minimal in `B`, from Lemma 3.5 and Fishburn's inequality.
- `LinExtList`: the linear extensions of `Statement.lean` (`LinExt`, strictly monotone bijections to `Fin n`) as lists (`linExtEquiv`, `natCard_linExt_eq`); positions as list indices.
- `CrossProduct`: [BFT95, Thm 3.2].
  - A linear extension splits at `y` into a linear extension of the set `S` of elements before `y` (a split), then `y`, then a linear extension of `T(S) = X \ (S ∪ {y})`.
  - So `L(i + 1, j + 1) = ∑_S g(S) f(T(S))` (`crossCount`, `card_bftEvent_eq`).
  - Mathlib's `four_functions_theorem`, with (\*\*), gives `crossCount_mul_le`.
  - `bftCrossProduct` divides by `L(P)²`.

`Main` adds `bftCaseDIneq := bftCaseDIneq_of_crossProduct bftCrossProduct` and `headline_of_kahnLinial_packing_caseB`, and imports `ACPP/CrossProduct`. `Defs` changes in docstrings only. `lean/Mathproofs.lean`, the lakefile, the toolchain, the manifest and the workflow are unchanged. The lakefile builds every submodule of `MathProofs`, so it picks up the new modules.

Where the formal proof is organized differently from the source:

- **Theorem 3.4.** [BFT95] cite it, so the Lean proof is not BFT's. It was not compared with the proofs of Fishburn or Brightwell.
- **The reduction in Theorem 3.2.** BFT first "suppose that x < y < z in P, since we are counting only linear extensions where these relations are satisfied", and that `y` is the only element between `x` and `z`, "since otherwise L(1, 1) = 0". Lean does not reduce. In the decomposition, `g(S) = 0` unless `x ∈ S`, and `f(T) = 0` unless `z ∈ T`, so `crossCount_mul_le` holds for all `x, y, z`.
- **The lattice.** BFT apply the four functions theorem to the up-sets `A` of `I`, with `U ∪ A` the elements after `y` and `D ∪ Aᶜ` those before. Lean sums over the sets `S = D ∪ Aᶜ` of elements before `y`, in the lattice of all subsets of the poset, with the summands set to `0` off the splits. Complementation exchanges `∩` and `∪`, so BFT's condition `α(A) β(B) ≤ γ(A ∪ B) δ(A ∩ B)` becomes `α(S) β(S') ≤ γ(S ∩ S') δ(S ∪ S')`.

## IV.4 Fresh build (final sources, empty output directory, warnings as errors)

Every module was compiled with `lean -DwarningAsError=true -R . -o … -i …`, one at a time, into a new empty directory, in dependency order, at `b953381e5` (log start `2026-12-10T17:36:15Z`, end `17:37:11Z`, 32 oleans):

| Module | exit | wall | max RSS | source SHA-256 (prefix) |
|---|---|---|---|---|
| `PosetSharedMiddle/Statement` | 0 | 1.05 s | 2.14 GB | `95ef323ddb1c4031` |
| `MathProofs/PosetPairShuffle` | 0 | 1.63 s | 3.43 GB | `00b4895d1f46c3ff` |
| `PosetSharedMiddle/Extension` | 0 | 1.24 s | 3.39 GB | `6aaeafaba8286c13` |
| `PosetSharedMiddle/Imposed` | 0 | 1.29 s | 3.39 GB | `cbda6f0724a27dbb` |
| `PosetSharedMiddle/Chain` | 0 | 1.64 s | 3.41 GB | `85f9ab35613e2537` |
| `PosetSharedMiddle/Binomial` | 0 | 1.26 s | 2.23 GB | `98e46d8e4a20641b` |
| `PosetSharedMiddle/SharedMiddle` | 0 | 1.24 s | 3.38 GB | `bf455cee747e1ace` |
| `PosetSharedMiddle/MarkedPath` | 0 | 1.35 s | 3.40 GB | `cbd24ec039422490` |
| `PosetSharedMiddle/FirstVertex` | 0 | 1.20 s | 3.38 GB | `805184897e068ea1` |
| `PosetSharedMiddle/Margin` | 0 | 0.94 s | 2.22 GB | `142e6d9d1300d0d0` |
| `PosetSharedMiddle/Balance` | 0 | 1.25 s | 3.39 GB | `c37db6d06b264720` |
| `PosetSharedMiddle/ACPP/Expect` | 0 | 1.36 s | 3.42 GB | `352335474b90415b` |
| `PosetSharedMiddle/ACPP/Packed` | 0 | 4.57 s | 2.45 GB | `5698f96a9cfbf636` |
| `PosetSharedMiddle/ACPP/Defs` | 0 | 1.28 s | 3.41 GB | `f3d11b0652f6d337` |
| `PosetSharedMiddle/ACPP/Swap` | 0 | 1.53 s | 3.42 GB | `91ab1980747bd741` |
| `PosetSharedMiddle/ACPP/Component` | 0 | 1.46 s | 3.45 GB | `415ba7c1ef187eb4` |
| `PosetSharedMiddle/ACPP/CaseD` | 0 | 3.59 s | 3.61 GB | `acccbef50f230734` |
| `PosetSharedMiddle/ACPP/Dual` | 0 | 1.30 s | 3.42 GB | `77c58f96f790df77` |
| `PosetSharedMiddle/ACPP/Structure` | 0 | 1.55 s | 3.56 GB | `c3cd5f3d62fc2d27` |
| `PosetSharedMiddle/ACPP/ChooseTriple` | 0 | 2.12 s | 3.54 GB | `9f7e232b4117ff5b` |
| `PosetSharedMiddle/ACPP/Displacement` | 0 | 2.53 s | 3.63 GB | `068807fd3d6bb45b` |
| `PosetSharedMiddle/ACPP/Theorem13` | 0 | 1.39 s | 3.53 GB | `2709f0fcdaee4019` |
| `PosetSharedMiddle/ACPP/CaseA` | 0 | 1.58 s | 3.43 GB | `3d56f2723700bdfa` |
| `PosetSharedMiddle/ACPP/PackedMono` | 0 | 3.43 s | 2.94 GB | `f17ce9447b202c70` |
| `PosetSharedMiddle/ACPP/CaseC` | 0 | 2.49 s | 3.58 GB | `314888e10879bc36` |
| `PosetSharedMiddle/ACPP/CaseDIneq` | 0 | 3.91 s | 3.64 GB | `b6269e0281fda5fa` |
| `PosetSharedMiddle/ACPP/ListExt` | 0 | 0.87 s | 1.74 GB | `06c88e37df7ede77` |
| `PosetSharedMiddle/ACPP/Fishburn` | 0 | 1.95 s | 2.32 GB | `9c65ab0077009109` |
| `PosetSharedMiddle/ACPP/Positions` | 0 | 1.12 s | 2.31 GB | `248fa533df60cca1` |
| `PosetSharedMiddle/ACPP/LinExtList` | 0 | 0.97 s | 2.15 GB | `2400d6f33bad58d5` |
| `PosetSharedMiddle/ACPP/CrossProduct` | 0 | 1.52 s | 3.43 GB | `c6d348ca9a7ac7eb` |
| `PosetSharedMiddle/Main` | 0 | 1.26 s | 3.51 GB | `76c951658467ffbc` |

All 32 sources are byte-identical to the blobs of `b953381e5` (`git show b953381e5:<path> | sha256sum`). The 25 modules that this lane did not change have the same hashes as in §III.5; `Defs` and `Main` changed as described in §IV.3, and the other five are new. The per-module logs contain no warning or error; the only output is that of the two `#print axioms` commands in `PosetPairShuffle.lean` (PR #122), which list `[propext, Classical.choice, Quot.sound]`. An earlier fresh build of `a22f02bb1`'s sources, into another empty directory, also passed for all 32 modules, and so did `leanchecker` and the axiom audit against it.

## IV.5 Axiom audit

The driver `Audit318d.lean` (Appendix K, SHA-256 `9401a172…41d9`) imports `MathProofs.PosetSharedMiddle.Main`. It prints the axioms of the main new lemmas of this lane and of three earlier theorems, the new statements, and the definitions that the hypotheses use. `#print axioms` follows dependencies transitively, so the line for `headline_of_kahnLinial_packing_caseB` covers every lemma that it uses. It was run against the oleans of §IV.4:

```
$ systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 \
    env LEAN_PATH=<toolchain lib>:<Mathlib and its dependencies>:<oleans of §IV.4> lean Audit318d.lean
```

Exit 0 (1.22 s, 3.50 GB). Output:

```
'PosetSharedMiddle.headline_of_kahnLinial_packing_caseB' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_bft' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftCaseDIneq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftCrossProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.crossCount_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.card_bftEvent_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.card_filter_listExts_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.inter_mem_splits' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.union_mem_splits' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.upClosed_of_mem_splits' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.linExtEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.natCard_linExt_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.LinExt.reverse_take_getElem?' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.LinExt.drop_getElem?' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.posCount_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.rposCount_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.rposCount_eq_posCount_toDual' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.posCount_ratio_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.posCount_zero_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.posCount_one_of_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.posCount_one_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.posCount_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.posCount_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.fishburn' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.fishburn_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.card_strictMaps_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.extCount_mul_choose_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.card_strictMaps_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.extCount_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.extCount_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.card_filter_listExts' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.card_filter_listExts_toDual' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_cited' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.components' depends on axioms: [propext, Classical.choice, Quot.sound]
headline_of_kahnLinial_packing_caseB : KahnLinial → KSPacking → BFTCaseB → Headline
headline_of_bft : KahnLinial → KSPacking → BFTCaseB → BFTCrossProduct → Headline
bftCaseDIneq : BFTCaseDIneq
bftCrossProduct : BFTCrossProduct
@crossCount_mul_le : ∀ {β : Type} [inst : PartialOrder β] [inst_1 : Fintype β] [inst_2 : DecidableEq β]
  [inst_3 : DecidableLT β] (x y z : β),
  crossCount x y z 0 0 * crossCount x y z 1 1 ≤ crossCount x y z 0 1 * crossCount x y z 1 0
@fishburn : ∀ {Q : Type u_1} [inst : PartialOrder Q] [inst_1 : DecidableEq Q] [inst_2 : DecidableLT Q] [Fintype Q]
  {V W : Finset Q},
  (∀ a ∈ V, ∀ b ∈ W, a < b → b ∈ V) →
    (∀ a ∈ W, ∀ b ∈ V, a < b → b ∈ W) →
      extCount V * extCount W * ((V ∩ W).card.factorial * (V ∪ W).card.factorial) ≤
        extCount (V ∩ W) * extCount (V ∪ W) * (V.card.factorial * W.card.factorial)
@fishburn_weak : ∀ {Q : Type u_1} [inst : PartialOrder Q] [inst_1 : DecidableEq Q] [inst_2 : DecidableLT Q] [Fintype Q]
  {V W : Finset Q},
  (∀ a ∈ V, ∀ b ∈ W, a < b → b ∈ V) →
    (∀ a ∈ W, ∀ b ∈ V, a < b → b ∈ W) → extCount V * extCount W ≤ extCount (V ∩ W) * extCount (V ∪ W)
@posCount_ratio_mono : ∀ {Q : Type u_1} [inst : PartialOrder Q] [inst_1 : DecidableEq Q] [inst_2 : DecidableLT Q]
  [Fintype Q] {Y Z : Finset Q} {z : Q},
  Z ⊆ Y →
    z ∈ Z →
      z ∈ minElts Y →
        (∀ a ∈ Z, ∀ b ∈ Y, a < b → b ∈ Z) → posCount Z z 1 * posCount Y z 0 ≤ posCount Y z 1 * posCount Z z 0
@posCount_cross : ∀ {Q : Type u_1} [inst : PartialOrder Q] [inst_1 : DecidableEq Q] [inst_2 : DecidableLT Q] [Fintype Q]
  {A B : Finset Q},
  (∀ a ∈ A, ∀ (b : Q), a < b → b ∈ A) →
    (∀ a ∈ B, ∀ (b : Q), a < b → b ∈ B) →
      ∀ (z : Q), posCount A z 0 * posCount B z 1 ≤ posCount (A ∪ B) z 1 * posCount (A ∩ B) z 0
@rposCount_cross : ∀ {Q : Type u_1} [inst : PartialOrder Q] [inst_1 : DecidableEq Q] [inst_2 : DecidableLT Q]
  [Fintype Q] {S S' : Finset Q},
  (∀ a ∈ S, ∀ b < a, b ∈ S) →
    (∀ a ∈ S', ∀ b < a, b ∈ S') →
      ∀ (x : Q), rposCount S x 0 * rposCount S' x 1 ≤ rposCount (S ∪ S') x 1 * rposCount (S ∩ S') x 0
def PosetSharedMiddle.BFTCrossProduct : Prop :=
∀ (β : Type) [inst : PartialOrder β] [inst_1 : Fintype β] (x y z : β),
  x ≠ y → x ≠ z → y ≠ z → bftP x y z 1 1 * bftP x y z 2 2 ≤ bftP x y z 1 2 * bftP x y z 2 1
def PosetSharedMiddle.bftP.{u} : {α : Type u} → [PartialOrder α] → [Fintype α] → α → α → α → ℤ → ℤ → ℝ :=
fun {α} [PartialOrder α] [Fintype α] x y z i j => prob fun L => ↑↑(↑L y) - ↑↑(↑L x) = i ∧ ↑↑(↑L z) - ↑↑(↑L y) = j
def PosetSharedMiddle.prob.{u} : {α : Type u} →
  [inst : PartialOrder α] → [inst_1 : Fintype α] → (LinExt α → Prop) → ℝ :=
fun {α} [PartialOrder α] [Fintype α] E => ↑(Nat.card { L // E L }) / ↑(Nat.card (LinExt α))
def PosetSharedMiddle.LinExt.{u} : (α : Type u) → [PartialOrder α] → [Fintype α] → Type u :=
fun α [PartialOrder α] [Fintype α] => { r // StrictMono ⇑r }
def PosetSharedMiddle.KahnLinial : Prop :=
∀ (β : Type) [inst : PartialOrder β] [inst_1 : Fintype β] (x y : β),
  x ≠ y → height x ≤ height y → (prob fun L => L.Before y x) ≤ 1 - Real.exp (-1)
def PosetSharedMiddle.KSPacking : Prop :=
∀ (β : Type) [inst : PartialOrder β] [inst_1 : Fintype β] (x y : β),
  Incomp x y →
    (prob fun L => L.Before y x) ≤ 67 / 242 →
      ∃ a b,
        IsPacked (prob fun L => L.Before y x) ((prob fun L => ↑(↑L x) = ↑(↑L y) + 1) / prob fun L => L.Before y x) a b ∧
          seqHeight a b ≤ height y - height x
def PosetSharedMiddle.BFTCaseB : Prop :=
∀ (β : Type) [inst : PartialOrder β] [inst_1 : Fintype β] (x y z : β),
  IsBFTTriple x y z → CaseB x y z → 1 / 3 ≤ prob fun L => L.Before y x
```

All 34 declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. The same driver gave the same output, byte for byte, against the oleans of `a22f02bb1`.

## IV.6 Source scan (forbidden constructs)

```
$ grep -rnw "sorry\|admit\|native_decide" lean/MathProofs/PosetSharedMiddle/
$ grep -rnE "^\s*(axiom|unsafe|@\[implemented_by|@\[extern)" lean/MathProofs/PosetSharedMiddle/
$ grep -rnw "sorry\|admit\|native_decide" lean/MathProofs/PosetPairShuffle.lean
```

No match; each exits 1.

## IV.7 Independent kernel replay (`leanchecker`)

The command of §I.6 (`MemoryMax=4G`, `timeout 600`), against the oleans of §IV.4, for all 32 modules (log start `2026-12-10T17:37:20Z`, end `17:38:03Z`):

| Module | exit | wall | max RSS |
|---|---|---|---|
| `MathProofs.PosetSharedMiddle.Statement` | 0 | 1.19 s | 1.83 GB |
| `MathProofs.PosetPairShuffle` | 0 | 1.46 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.Extension` | 0 | 1.27 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.Imposed` | 0 | 1.27 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.Chain` | 0 | 1.29 s | 2.98 GB |
| `MathProofs.PosetSharedMiddle.Binomial` | 0 | 1.16 s | 1.88 GB |
| `MathProofs.PosetSharedMiddle.SharedMiddle` | 0 | 1.27 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.MarkedPath` | 0 | 1.27 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.FirstVertex` | 0 | 1.24 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.Margin` | 0 | 1.03 s | 1.88 GB |
| `MathProofs.PosetSharedMiddle.Balance` | 0 | 1.24 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Expect` | 0 | 1.28 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Packed` | 0 | 1.19 s | 2.05 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Defs` | 0 | 1.26 s | 2.99 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Swap` | 0 | 1.36 s | 2.98 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Component` | 0 | 1.37 s | 3.00 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseD` | 0 | 1.49 s | 3.10 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Dual` | 0 | 1.25 s | 3.00 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Structure` | 0 | 1.36 s | 3.08 GB |
| `MathProofs.PosetSharedMiddle.ACPP.ChooseTriple` | 0 | 1.36 s | 3.09 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Displacement` | 0 | 1.51 s | 3.09 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Theorem13` | 0 | 1.31 s | 3.09 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseA` | 0 | 1.31 s | 2.99 GB |
| `MathProofs.PosetSharedMiddle.ACPP.PackedMono` | 0 | 1.39 s | 2.41 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseC` | 0 | 1.39 s | 3.09 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseDIneq` | 0 | 2.16 s | 3.09 GB |
| `MathProofs.PosetSharedMiddle.ACPP.ListExt` | 0 | 0.91 s | 1.45 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Fishburn` | 0 | 1.22 s | 1.95 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Positions` | 0 | 1.04 s | 1.95 GB |
| `MathProofs.PosetSharedMiddle.ACPP.LinExtList` | 0 | 1.04 s | 1.83 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CrossProduct` | 0 | 1.30 s | 3.00 GB |
| `MathProofs.PosetSharedMiddle.Main` | 0 | 1.29 s | 3.09 GB |
| `MathProofs.PosetSharedMiddle.NoSuchModule` | 1 | 0.55 s | 0.13 GB |

The control prints `uncaught exception: Could not find any oleans for: MathProofs.PosetSharedMiddle.NoSuchModule`.

## IV.8 Negative control and continuous integration

`Neg318d.lean` (Appendix L, SHA-256 `4b7d1187…a4e2`) postulates the packing lemma, proves `BFTCaseB` with `sorry`, and derives `Headline` from `KahnLinial` with them. Same command as §IV.5; exit 0 (1.19 s, 3.48 GB). Output:

```
Neg318d.lean:4:8: warning: declaration uses `sorry`
'neg_headline' depends on axioms: [neg_packing, propext, sorryAx, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_kahnLinial_packing_caseB' depends on axioms: [propext, Classical.choice, Quot.sound]
```

So a postulated or `sorry`-proved hypothesis shows up in `#print axioms`, and `headline_of_kahnLinial_packing_caseB` itself uses neither.

**Continuous integration.** The same workflow as §I.8. Every push of this lane passed, on both events.

| Commit | Event | Run | Conclusion | Created → updated (UTC, 2026-12-10) |
|---|---|---|---|---|
| `529024e38` (Part III's last) | push | [48587803439](https://github.com/derekblair/math-proofs/actions/runs/48587803439) | success | 16:03:07 → 16:05:22 |
| `529024e38` | pull_request | [48587822369](https://github.com/derekblair/math-proofs/actions/runs/48587822369) | success | 16:03:13 → 16:05:03 |
| `0f3d07b1c` | push | [48603060586](https://github.com/derekblair/math-proofs/actions/runs/48603060586) | success | 17:21:48 → 17:39:27 |
| `0f3d07b1c` | pull_request | [48603071550](https://github.com/derekblair/math-proofs/actions/runs/48603071550) | success | 17:21:51 → 17:39:33 |
| `a22f02bb1` | push | [48604374514](https://github.com/derekblair/math-proofs/actions/runs/48604374514) | success | 17:27:29 → 17:51:03 |
| `a22f02bb1` | pull_request | [48604394381](https://github.com/derekblair/math-proofs/actions/runs/48604394381) | success | 17:27:35 → 17:53:44 |
| `b953381e5` (final Lean sources) | push | [48606659258](https://github.com/derekblair/math-proofs/actions/runs/48606659258) | success | 17:38:38 → 18:01:28 |
| `b953381e5` | pull_request | [48606675647](https://github.com/derekblair/math-proofs/actions/runs/48606675647) | success | 17:38:43 → 18:00:34 |

The log of run 48606659258 (final Lean sources) was downloaded with `gh run view 48606659258 --log` and checked:

- Its build step ends with `Build completed successfully (18504 jobs).`
- It builds exactly the 32 modules of the PR: `MathProofs.PosetPairShuffle` and the 31 `MathProofs.PosetSharedMiddle` modules, the five new ones among them.
- It contains no `declaration uses 'sorry'` and no `error:`.
- On these files it shows only two kinds of line:
  - Lake's repository-wide module-system notice (§I.8), on the 16 modules that import Mathlib directly;
  - the `info:` lines of the two `#print axioms` commands in `PosetPairShuffle.lean` (PR #122), which list `[propext, Classical.choice, Quot.sound]`.

The log of run 48603060586 (`0f3d07b1c`) gave the same results.

The commit that adds this Part IV changes no Lean file, so its own CI runs are not listed.

## IV.9 Paper

- **What it claims now.**
  - Abstract and §1: the margin is proved only conditionally, from three results from the literature: Lemma 2.1, the packing lemma, and [BFT95, Thm 4.2]. [BFT95, Thm 3.2] and Fishburn's inequality are among the results formalized.
  - New §13, "The cross product inequality":
    - Theorem 13.1, Fishburn's inequality, which [BFT95] state without proof, with an outline of the Lean proof;
    - Lemma 13.2, [BFT95, Lemma 3.5];
    - Theorem 13.3, [BFT95, Thm 3.2], with an outline of the proof, including (\*\*);
    - a remark that the proof needs no reduction to `x < y < z`;
    - the consequence that input 3 of Definition 11.1 holds outright (`bftCaseDIneq`);
    - Corollary 13.4, `headline_of_kahnLinial_packing_caseB`.
  - The Lean table in §14 gains four rows.
  - §15 now says that the margin rests on three unformalized results, which results were compared with which source (Theorem 13.1 was not compared with Fishburn's paper), and that the cross product conjecture is proved only for `i = j = 1`.
  - Fishburn [Fish84] and Ahlswede–Daykin [AD78] are added to the references.
- **Build.** As in §I.12, in the preprint folder:
  ```
  SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --untrusted paper.tex
  ```
  Exit 0. The TeX log has no warnings, overfull or underfull boxes, or undefined references. A second build in a scratch directory gave a byte-identical PDF.
  - `paper.tex` SHA-256: `f9cd67db6840f4623e25520c0f37c3f8813c0f9d644c0d88b581cc48fdd2acc7`
  - `paper.pdf` SHA-256: `64db4ce41d4f43b479fbb5c678bc86e5fba98ed3717f273a4e1622d728f0a450`
  - 13 pages, US letter.
- **Visual check.** All 13 pages were rendered with `pdftoppm -r 70` and inspected. The last change added one sentence at the start of §13 (page 9); pages 9–13, which it reflowed, were inspected again.

## IV.10 The exact remaining gap

`headline_of_kahnLinial_packing_caseB : KahnLinial → KSPacking → BFTCaseB → Headline`. The hypotheses, in `ACPP/Defs.lean`, are unchanged from §III.11 and printed in §IV.5:

- `KahnLinial` (ACPP Lemma 2.1, cited from [KL91, p. 365] and [AK25a, Cor. 5.1(b)]): for distinct `x, y` with `h(x) ≤ h(y)`, `P[f(y) < f(x)] ≤ 1 − e⁻¹`.
- `KSPacking` (the packing lemma of Kahn and Saks, [KS84, §3]; [BFT95, Lemmas 2.1–2.2]), for posets, as ACPP's (A.5) applies it: for incomparable `x, y` with `B = P[f(y) < f(x)] ≤ 67/242`, some packed pair with parameters `B` and `ε = P[f(x) = f(y) + 1]/B` has height at most `h(y) − h(x)`.
- `BFTCaseB` ([BFT95, Thm 4.2]): a BFT triple in Case B has `P[f(y) < f(x)] ≥ 1/3`.

This gap is strictly smaller than that of §III.11: the fourth hypothesis there, `BFTCrossProduct`, is now proved, and the other three are the same formulas. Closing it means formalizing the following. None was done in this tranche.

- **The Kahn–Linial bound.** [KL91] prove it with the Brunn–Minkowski inequality. The pinned Mathlib has no Brunn–Minkowski inequality: `grep -rn "Brunn"` over its sources finds only a bibliography entry, in `Analysis/Convex/Intrinsic.lean`.
- **The packing lemma, for posets.** This needs (2.5) and (2.6) from `i = 1` for the sequences of a poset ([FT93, Lemma 2.3, Thm 2.4], after [KS84]). The proof of (2.6) uses the Aleksandrov–Fenchel inequalities, and the pinned Mathlib has no mixed volumes: `grep -rni "fenchel\|mixedVolume\|mixed volume"` finds nothing. It also needs a proof of [BFT95, Lemma 2.2] under these conditions, which this lane does not have (§III.3).
- **[BFT95, Thm 4.2].** The proof (p. 339) shows `h(y) − h(x) ≤ 1 − 3b₁ + 2b₂`. It then takes sequences satisfying (2.1)–(2.6) with `∑ i(a_i − b_i) ≤ 1 − 3b₁ + 2b₂` and `∑ b_i ≤ B`, and asserts: "Then the packed sequences a_i = b(1 + ε)^i and b_i = b(1 − ε)^i also satisfy all these conditions. Therefore we can analyze the situation with the techniques of [13]. It turns out that the worst case occurs in Case (ii) with k = 3. For this value of k, it may be verified that B ≥ 0.335". Two steps are missing:
  - The bound depends on `b₂`, which packing changes. [BFT95, Lemma 2.2] keeps only `B`, `ε = b₁/B` and a height bound, so it does not by itself give the first assertion.
  - The case analysis is not given.

  The argument would also apply the packing lemma for every `B < 1/3`, beyond the range `B ≤ 67/242` of `KSPacking`. No complete proof of `BFTCaseB` was derived, even from the other two hypotheses.

## IV.11 Files changed by this lane

- `lean/MathProofs/PosetSharedMiddle/ACPP/` (new): `ListExt`, `Fishburn`, `Positions`, `LinExtList`, `CrossProduct`.
- `lean/MathProofs/PosetSharedMiddle/ACPP/Defs.lean`: docstrings.
- `lean/MathProofs/PosetSharedMiddle/Main.lean`: imports `ACPP/CrossProduct`; adds `bftCaseDIneq` and `headline_of_kahnLinial_packing_caseB`; updates the module docstring.
- `CONTENTS.md`: the #318 entry names `headline_of_kahnLinial_packing_caseB` and the three results, and lists the cross product inequality among the results proved.
- `lean/docs/poset-shared-middle-budget.md`, `preprints/poset-shared-middle-budget/paper.tex` and `paper.pdf`, and `VERIFY-318.md`.

## Appendix K: `Audit318d.lean` (SHA-256 `9401a172b2b7d7e8023bfb9e30fa8d66297fae0999b65455df9cbfeafdd141d9`)

```lean
import MathProofs.PosetSharedMiddle.Main
open PosetSharedMiddle
#print axioms headline_of_kahnLinial_packing_caseB
#print axioms headline_of_bft
#print axioms bftCaseDIneq
#print axioms bftCrossProduct
#print axioms crossCount_mul_le
#print axioms card_bftEvent_eq
#print axioms card_filter_listExts_split
#print axioms inter_mem_splits
#print axioms union_mem_splits
#print axioms upClosed_of_mem_splits
#print axioms linExtEquiv
#print axioms natCard_linExt_eq
#print axioms LinExt.reverse_take_getElem?
#print axioms LinExt.drop_getElem?
#print axioms posCount_cross
#print axioms rposCount_cross
#print axioms rposCount_eq_posCount_toDual
#print axioms posCount_ratio_mono
#print axioms posCount_zero_eq_add
#print axioms posCount_one_of_unique
#print axioms posCount_one_eq_zero
#print axioms posCount_zero
#print axioms posCount_succ
#print axioms fishburn
#print axioms fishburn_weak
#print axioms card_strictMaps_mul_le
#print axioms extCount_mul_choose_le
#print axioms card_strictMaps_le
#print axioms extCount_eq_sum
#print axioms extCount_pos
#print axioms card_filter_listExts
#print axioms card_filter_listExts_toDual
#print axioms headline_of_cited
#print axioms components
#check @headline_of_kahnLinial_packing_caseB
#check @headline_of_bft
#check @bftCaseDIneq
#check @bftCrossProduct
#check @crossCount_mul_le
#check @fishburn
#check @fishburn_weak
#check @posCount_ratio_mono
#check @posCount_cross
#check @rposCount_cross
#print BFTCrossProduct
#print bftP
#print prob
#print LinExt
#print KahnLinial
#print KSPacking
#print BFTCaseB
```

## Appendix L: `Neg318d.lean` (SHA-256 `4b7d1187ad98ddae95bffd419d65ad2449cdbc2b4cfc24141d8cc84e8a27a4e2`)

```lean
import MathProofs.PosetSharedMiddle.Main
open PosetSharedMiddle
axiom neg_packing : KSPacking
theorem neg_caseB : BFTCaseB := sorry
theorem neg_headline (h : KahnLinial) : Headline :=
  headline_of_kahnLinial_packing_caseB h neg_packing neg_caseB
#print axioms neg_headline
#print axioms headline_of_kahnLinial_packing_caseB
```

# Part V: formalization lane `math-formalize5-318` (nibbles), 2026-12-10

- **Brief.** Tranche 5, after Part IV's PARTIAL verdict. In order:
  1. merge current `master` (`1847c25b3` or later) if it has moved, resolving conflicts by union; push fast-forward; confirm CI green;
  2. discharge `KahnLinial`, `KSPacking` and `BFTCaseB`, largest faithful increment first, each transcription checked against its source verbatim before proving. The published proof of `BFTCaseB` ([BFT95, Thm 4.2]) is a sketch: derive and check a complete proof, do not assume it. If all three are infeasible, deliver the largest proved increment and restate the gap as a strictly smaller explicit hypothesis, PARTIAL. Never weaken `Headline` or the earlier hypotheses;
  3. update the paper to claim exactly what Lean proves, and the `CONTENTS.md` entry.
- **Start.** PR #318 at `b4c3e9849` (Part IV's report commit), draft, MERGEABLE, CI green on both events (§V.8). `master` at `1847c25b3`, already merged (§III.1). Same worktree, detached HEAD; pushes are fast-forward.
- **Lane commits.**
  - `ce96fd270`: ten new modules, `ACPP/LogConcave`, `CaseBIneq`, `Shift`, `PairSeq`, `Promotion`, `Lemma23`, `KSSeq`, `PackingSeq`, `Packing` and `CaseB`; `Defs` adds the hypothesis `KSLogConcave`; `Main` proves `headline_of_kahnLinial_packing_logConcave` and `headline_of_kahnLinial_logConcave`.
  - `6d799c17c`: docstrings only, in `Main`, `ACPP/PackingSeq` and `ACPP/Defs`. They said that [BFT95, Lemma 2.2] is proved for sequences with (2.5) and (2.6) from `i = 1`; what is proved is its comparison of heights, and a packed pair exists only when `B(1 + 2ε) ≤ 1` (§V.3). Outside comments the three files are unchanged. The Lean sources are final as of this commit.
  - A last commit adds this Part V, updates `lean/docs/poset-shared-middle-budget.md` and `CONTENTS.md`, and rebuilds the paper (§V.10). It makes no Lean change.
- **Toolchain.** Unchanged: Lean 4.35.0, Mathlib `56a005855ea1`. Nothing was installed. Modules were built one at a time under `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0`; the largest RSS was 3.69 GB. Free disk stayed at about 505 GB.

## Verdict: PARTIAL

**Proved in Lean** (namespace `PosetSharedMiddle`), with only the standard axioms:

| Source | Lean | Hypotheses |
|---|---|---|
| [BFT95, Lemma 2.1], conditions (2.2)–(2.4), and `h(y) − h(x) = ∑ i (a_i − b_i)`, for the sequences `a_i = P[f(y) − f(x) = i]`, `b_i = P[f(x) − f(y) = i]` of an incomparable pair ((2.1), `a₁ = b₁`, is `prob_succ_eq_prob_succ`, Part III) | `pairSeq_noGap`, `sum_pairSeq`, `pairSeq_one_pos`, `pairSeq_two_add_le`, `height_sub_eq_sum` | none |
| [FT93, Lemma 2.3]: (2.5) from `i = 1`, `a_{i+1} ≤ a_i + a_{i+2}` | `pairSeq_succ_le_add` | none |
| [BFT95, Lemma 2.2], its comparison of heights, for finitely supported sequences, with (2.5) for `a` and (2.6) from `i = 1`; a packed pair when `B(1 + 2ε) ≤ 1` | `IsPacked.seqHeight_le_of_isLCSeq`, `exists_isPacked` | none |
| The packing lemma for posets | `ksPacking_of_logConcave : KSLogConcave → KSPacking` | the Kahn–Saks inequality |
| [BFT95, Thm 4.2]: the height bound, the inequality for sequences, the one-variable lemma | `caseB_height_bound`, `one_third_le_of_isLCSeq`, `exists_one_add_pow_lt` | none |
| [BFT95, Thm 4.2] | `bftCaseB_of_logConcave : KSLogConcave → BFTCaseB` | the Kahn–Saks inequality |
| PR #318's headline | `headline_of_kahnLinial_logConcave : KahnLinial → KSLogConcave → Headline` | Lemma 2.1, the Kahn–Saks inequality |

`Headline`, `ACPPParametric`, `CitedInputs`, `ACPPLemma23`, and the hypotheses `KahnLinial`, `KSPacking`, `BFTCaseB` and `BFTCrossProduct` are unchanged from Part IV. `git diff b4c3e9849 6d799c17c` changes no line of `Statement.lean`. Outside comments and docstrings, it adds to `ACPP/Defs.lean` only the definition of `KSLogConcave`, and to `Main.lean` only two imports and the two new theorems. The definitions of `KahnLinial`, `KSPacking`, `BFTCaseB`, `prob` and `LinExt` printed in §V.5 are byte for byte those printed in §IV.5. `Headline` is **not** proved: it rests on two published theorems that are not formalized (§V.11).

Against the brief's list:

- `KahnLinial`: not formalized.
- `KSPacking`: proved from `KSLogConcave` (`ksPacking_of_logConcave`), not outright.
- `BFTCaseB`: proved from `KSLogConcave` (`bftCaseB_of_logConcave`), not outright. The proof is complete and kernel-checked. Its first half is the published height bound; its second half was derived in this lane and replaces the sketch (§V.3).
- The gap. `Headline` now follows from `KahnLinial` and `KSLogConcave`. As a formula this is **not** a strictly smaller hypothesis than Part IV's: `KSLogConcave` implies `KSPacking` and `BFTCaseB`, so `headline_of_kahnLinial_packing_caseB`, which is kept, is still the theorem with the weakest hypotheses. What is strictly smaller is the mathematics that is not kernel-checked: two published theorems now replace three statements, one of which ([BFT95, Thm 4.2]) is published with only a sketch, and one of which (the packing lemma) rests on [BFT95, Lemma 2.2], false as printed (§V.11).

## V.1 Merging `master`

`git fetch origin master` gave `1847c25b3`, the commit merged in §III.1 and an ancestor of `b4c3e9849`, so there was nothing to merge; it was fetched again before each push, with the same result. Before each push, `git merge-base --is-ancestor origin/brian/poset-shared-middle-budget-20261207 HEAD` succeeded. The pushes of the two Lean commits were fast-forwards, `b4c3e9849..ce96fd270` and `ce96fd270..6d799c17c`; the report commit is pushed the same way.

## V.2 Reading the sources

[FT93] was read on the scan (SHA-256 `b5f69aca…b232`, §III.2), pages 3–8, rendered at 110 dpi. Each statement below was checked against the scan before it was proved.

- **Definitions** (p. 3): "For a random linear extension `L` and a point `x ∈ P`, `h_L(x)` denotes the height of `x` in `L`, i.e., if `L` orders the points in `P` as `x₁ < x₂ < … < x_n` and `x = x_i`, then `h_L(x) = i`. … When `(x, y) ∈ P × P` is a fixed ordered pair of incomparable points, then for each positive integer `i`, we let `a_i` denote the probability that `h_L(y) − h_L(x) = i`, and we let `b_i` denote the probability that `h_L(x) − h_L(y) = i`." These are `pairSeq x y i` and `pairSeq y x i`, where `pairSeq x y i = P[f(y) = f(x) + i]`. `LinExt` numbers positions from `0` and `h_L` from `1`; differences agree.
- **Theorem 2.4** (p. 4): "Kahn and Saks also derive in [7] the following nonlinear inequality, which is critical to their argument. Theorem 2.4. The sequences `{a_i : i ≥ 1}` and `{b_i : i ≥ 1}` are log-concave, i.e., for each `i ≥ 1`, `a²_{i+1} ≥ a_i a_{i+2}` and `b²_{i+1} ≥ b_i b_{i+2}`." Here [7] is [KS84]. This is `KSLogConcave` (`ACPP/Defs.lean`, printed in §V.5): for every finite poset, all incomparable `x, y` and every `i ≥ 1`, both inequalities. [BFT95, (2.6)] prints the same inequalities for `i ≥ 2` only (§III.3). [KS84] was not obtained, so the transcription follows [FT93].
- **Lemma 2.3** (p. 3): "The following lemmas are proven in [7]. … Lemma 2.3. For each `i ≥ 1`, `a_{i+1} ≤ a_i + a_{i+2}` and `b_{i+1} ≤ b_i + b_{i+2}`." `pairSeq_succ_le_add` is the first inequality for every incomparable pair, hence also the second, for the pair `(y, x)`. [FT93, §4] proves the lemma (pp. 5–6): "We next use the proof of the preceding lemma to provide a simple proof of Lemma 2.3. Proof of Lemma 2.3. Let `L` be a linear extension of `P` in which `y` is exactly `i + 1` positions above `x`. … We consider three cases. Case 1 holds if `x` is incomparable with the point `u` immediately above it in `L`. In this case we exchange `u` and `x` to obtain `φ(L)` in `E_i`. Case 2 holds if these two points are comparable and there is an element `v` immediately below and incomparable with `x`. In this case we exchange `v` and `x` to obtain `φ(L)` in `E_{i+2}`. In Case 3, … we form `φ(L)` as in Case 1 in the proof of Lemma 4.2. Since `S₀` is empty in this case, we have `φ(L)` in `E_i`." The preceding lemma is Lemma 4.1, whose proof (p. 5) moves each element above `x` between `x` and `y` past the run that follows it; [FT93] has no Lemma 4.2, so "Lemma 4.2" is a misprint. The Lean proof has the same three cases (§V.3).
- **Theorem 6.2** (pp. 7–8): "If Case B holds, then `1/3 ≤ Prob(x < y) ≤ 2/3`." Its proof derives `h(y) − h(x) ≤ 1 − 3b₁ + 2b₂` and then gives the sketch of [BFT95, Thm 4.2] (§III.2): "Then the "packed" sequences … also satisfy all these conditions. Therefore we can analyze the situation with the techniques of [7]. It turns out that the worst case occurs in Case 2 with `k = 3`. For this value of `k`, it may be verified that `B ≥ 0.335`". So [FT93] has no complete proof of Case B either.

[BFT95, Lemma 2.2] is taken from [KS84] without proof (§III.3), and [KS84] was not consulted. So the proof below of the comparison of heights in Lemma 2.2, and the second half of the proof of Case B, were written without it; they may or may not resemble Kahn and Saks's arguments.

## V.3 Proof architecture

`lean/docs/poset-shared-middle-budget.md` has the module table. The ten new modules, in dependency order:

- `LogConcave`: nonnegative sequences indexed from `1` that are log-concave from `i = 1` and have no internal zeros (`IsLCSeq`). For them: the ratio of terms `m` apart does not increase (`IsLCSeq.mul_add_le`), nor that of tail sums (`IsLCSeq.mul_tail_le`); `∑ i f_i ≤ f₁ + T₂ + T₂²/f₂`, where `T_j = ∑_{i ≥ j} f_i` (`IsLCSeq.sum_mul_le`); `f_i ≤ f₁ q^{i−1}` when `f₂ ≤ q f₁` (`IsLCSeq.le_geom`); and a lower bound for `∑ i g_i` when `g_i ≤ c(1+ε)^{i−1}` (`sum_mul_ge_of_le_geom`).
- `CaseBIneq`: the inequality for sequences behind Case B (`one_third_le_of_isLCSeq`), and the one-variable lemma `exists_one_add_pow_lt`.
- `Shift`: moving an element past a run of elements incomparable to it (`LinExt.exists_moveRight`).
- `PairSeq`: `pairSeq x y i = P[f(y) − f(x) = i]`; its sums, `h(y) − h(x) = ∑ i (a_i − b_i)` (`height_sub_eq_sum`), (2.2) (`pairSeq_noGap`), `a₁ > 0` (`pairSeq_one_pos`) and (2.4) (`pairSeq_two_add_le`, by four injections into disjoint events).
- `Promotion`: promotion along a run of a linear extension (`PromSteps`): an element is carried to the right, exchanged with each following element incomparable to it, and replaced as the carried element by the first one above it. `k` steps are injective (`PromSteps.inj`).
- `Lemma23`: [FT93, Lemma 2.3] (`pairSeq_succ_le_add`).
- `KSSeq`: given `KSLogConcave`, the sequences of an incomparable pair are `IsLCSeq` (`isLCSeq_pairSeq`).
- `PackingSeq`: a packed pair on every level (`exists_isPacked`), and the comparison of heights in [BFT95, Lemma 2.2] for finitely supported sequences with (2.5) for `a` and (2.6) from `i = 1` (`IsPacked.seqHeight_le_of_isLCSeq`).
- `Packing`: `ksPacking_of_logConcave`.
- `CaseB`: the height bound (`caseB_height_bound`) and `bftCaseB_of_logConcave`.

`Defs` adds `KSLogConcave`. `Main` imports `ACPP/CaseB` and `ACPP/Packing` and adds `headline_of_kahnLinial_packing_logConcave` (`BFTCaseB` from `KSLogConcave`, in `headline_of_kahnLinial_packing_caseB`) and `headline_of_kahnLinial_logConcave` (`KSPacking` from `KSLogConcave` as well). `lean/Mathproofs.lean`, the lakefile, the toolchain, the manifest and the workflow are unchanged; the lakefile builds every submodule of `MathProofs`, so it picks up the new modules.

The proofs:

- **[FT93, Lemma 2.3]** (`pairSeq_succ_le_add`). Let `D_j` be the set of linear extensions with `f(y) − f(x) = j`, and say that an element is free on the left (right) in an extension if the element just before (after) it is incomparable to it. Let `L ∈ D_{i+1}` with `i ≥ 1`.
  1. If `x` is free on the right, exchanging `x` with its successor gives an extension in `D_i` in which `x` is free on the left.
  2. If `x` is free on the left but not on the right, exchanging `x` with its predecessor gives an extension in `D_{i+2}` in which `x` is free on the right.
  3. Otherwise the successor `c` of `x` lies above `x`. Promotion from `c` for `i − 1` steps moves only elements strictly between `x` and `y`, and carries an element above `x`, hence incomparable to `y`, to just before `y` (`prob_promote`). Exchanging `y` with it gives an extension in `D_i` in which `x` is not free on the left.

  These are [FT93]'s three cases. In the third, [FT93] uses the shift of its proof of Lemma 4.1 in place of promotion; both keep `x` in place and move `y` one place to the left. The three maps are injective, the images of the first and third are disjoint, and so `a_{i+1} ≤ P[D_i] + P[D_{i+2}, x free on the right] ≤ a_i + a_{i+2}`.
- **Packed pairs** (`exists_isPacked`). Every `(B, ε)` with `0 < ε ≤ 1` and `B(1 + 2ε) ≤ 1` lies on a level `l` (`exists_packLevel`, Part III). For `l = 2m` take case (ii) with `k = m + 1`, `R = 1 − B(1+ε)^{m+1}`, `a_{k+1} = (R + g_k)/2` and `a_{k+2} = (R − g_k)/2`, where `g_i = Bε(1+ε)^{i−1}`; for `l = 2m + 1` take case (i) with `k = m + 2`, `a_{k+1} = 1 − B(1+ε)^{m+2}` and `a_{k+2} = 0`.
- **[BFT95, Lemma 2.2] for sequences** (`IsPacked.seqHeight_le_of_isLCSeq`, `exists_isPacked`). The hypotheses: `a` and `b` are nonnegative, finitely supported, without internal zeros and log-concave from `i = 1` (`IsLCSeq`); `a₁ = b₁`; `∑ a_i + ∑ b_i = 1`; `a₂ + b₂ ≤ a₁ + b₁`; and `a_{i+1} ≤ a_i + a_{i+2}` for `i ≥ 1`. With `B = ∑ b_i` and `ε = b₁/B`, every packed pair with parameters `B` and `ε` has height at most `∑ i (a_i − b_i)`. Proof: log-concavity of `b` gives `∑ i b_i ≤ B²/b₁ = B/ε` (`IsLCSeq.sum_mul_le_sq_div`), the value for the packed `b`. (2.4) and `b₂ ≥ (1 − ε)b₁` give `a₂ ≤ (1 + ε)a₁`, so log-concavity of `a` gives `a_i ≤ g_i`, the packed values up to the packed index `k`. Hence every tail sum `∑_{i ≥ j} a_i` is at least that of the packed `a` (`IsPacked.seqHeight_le`); at `j = k + 2` this uses (2.5) at `i = k`. Summing the tail sums over `j` gives the inequality. A packed pair with parameters `B` and `ε` exists exactly when `B(1 + 2ε) ≤ 1`: `exists_isPacked` gives one then, and a packed pair has `1 − B = ∑ a_i ≥ a₁ + a₂ ≥ 2Bε`, since `a₁ = Bε` and `a₂ ≥ a₁` in both cases of the definition (`ACPP/Packed.lean`). (Lemma 2.2 as printed asserts that a packed pair exists; a two-element antichain, with `B = 1/2` and `ε = 1`, satisfies (2.1)–(2.6) from `i = 1` and has none.) This settles, for finitely supported sequences, the question that §III.3 left open, for `B ≤ 1/3` as in its search: Lemma 2.2 holds with (2.5) and (2.6) required from `i = 1`, and (2.5) is needed for `a` only. Each of the two pairs of §III.3 fails one of these hypotheses.
- **[BFT95, Thm 4.2]** (`bftCaseB_of_logConcave`). The height bound `h(y) − h(x) ≤ 1 − 3b₁ + 2b₂` (`caseB_height_bound`) is BFT's. The rest replaces the sketch. Let `β = b₁`, `s = b₂`, `T = B − β` and `ε = β/B`. Log-concavity of `b` gives `εT ≤ s ≤ T` and `∑ i b_i ≤ β + T + T²/s`. As above, `a_i ≤ β(1+ε)^{i−1}`, so `∑ i a_i ≥ J(1 − B) − β((1+ε)^J − 1 − Jε)/ε²` for every `J ≥ 1`. Put into the height bound, with `T²/s + 2s` convex in `s`, this gives `ε(J − 1) ≤ B((1+ε)^J − ε² − 2ε³)` for every `J` when `ε ≤ 1/2`, and `2 ≤ B(7 − 3ε + ε²) ≤ 6B` (`J = 3`) when `ε ≥ 1/2` (`one_third_le_of_isLCSeq`). If `B < 1/3` and `ε ≤ 1/2`, the first contradicts `exists_one_add_pow_lt`: for `0 < ε ≤ 1/2` some `J ≥ 1` has `(1+ε)^J < 3(J − 1)ε + ε² + 2ε³`. That lemma is proved on `(0, 1/25]` from `e^{27/25} < 3`, and on `[1/25, 1/2]` by eight intervals with endpoints `1/25, 17/200, 3/20, 11/50, 27/100, 8/25, 19/50, 23/50, 1/2` and `J = 18, 10, 7, 5, 5, 4, 4, 3`. On each interval `[ℓ, r]`, `(1+ε)^J` lies below its chord, and `ε² + 2ε³` lies above its tangent at `r`, which it exceeds at `ℓ` by `(r − ℓ)²(1 + 2ℓ + 4r)`. The resulting bound is affine in `ε`, so it suffices to check it at `ℓ` and `r`, which is done in exact rational arithmetic. The sketch would apply the packing lemma for every `B < 1/3`, beyond the range `B ≤ 67/242` of `KSPacking`; this proof does not use packing.
- **The packing lemma for posets** (`ksPacking_of_logConcave`). The sequences of an incomparable pair satisfy the hypotheses of Lemma 2.2 above: `a₁ = b₁ > 0` (`prob_succ_eq_prob_succ`, `pairSeq_one_pos`), `∑ a_i + ∑ b_i = 1` (`sum_pairSeq`, `prob_before_add`), (2.2), (2.4) and (2.5) (`pairSeq_noGap`, `pairSeq_two_add_le`, `pairSeq_succ_le_add`), finite support (`pairSeq_eq_zero`), and log-concavity, from `KSLogConcave` (`isLCSeq_pairSeq`). With `u = b₁/B`, `B(1 + 2u) = B + 2b₁ ≤ 3B < 1` when `B ≤ 67/242`, so a packed pair exists, and its height is at most `∑ i (a_i − b_i) = h(y) − h(x)`.

## V.4 Fresh build (final sources, empty output directory, warnings as errors)

Every module was compiled with `lean -DwarningAsError=true -R . -o … -i …`, one at a time, into a new empty directory, in dependency order, on the sources of `6d799c17c` (log start `2026-12-10T20:45:41Z`, end `20:46:55Z`, 42 oleans):

| Module | exit | wall | max RSS | source SHA-256 (prefix) |
|---|---|---|---|---|
| `PosetSharedMiddle/Statement` | 0 | 0.99 s | 2.16 GB | `95ef323ddb1c4031` |
| `MathProofs/PosetPairShuffle` | 0 | 1.64 s | 3.47 GB | `00b4895d1f46c3ff` |
| `PosetSharedMiddle/Extension` | 0 | 1.26 s | 3.42 GB | `6aaeafaba8286c13` |
| `PosetSharedMiddle/Imposed` | 0 | 1.33 s | 3.42 GB | `cbda6f0724a27dbb` |
| `PosetSharedMiddle/Chain` | 0 | 1.75 s | 3.44 GB | `85f9ab35613e2537` |
| `PosetSharedMiddle/Binomial` | 0 | 1.29 s | 2.25 GB | `98e46d8e4a20641b` |
| `PosetSharedMiddle/SharedMiddle` | 0 | 1.27 s | 3.42 GB | `bf455cee747e1ace` |
| `PosetSharedMiddle/MarkedPath` | 0 | 1.37 s | 3.44 GB | `cbd24ec039422490` |
| `PosetSharedMiddle/FirstVertex` | 0 | 1.21 s | 3.42 GB | `805184897e068ea1` |
| `PosetSharedMiddle/Margin` | 0 | 0.97 s | 2.23 GB | `142e6d9d1300d0d0` |
| `PosetSharedMiddle/Balance` | 0 | 1.23 s | 3.43 GB | `c37db6d06b264720` |
| `PosetSharedMiddle/ACPP/Expect` | 0 | 1.40 s | 3.46 GB | `352335474b90415b` |
| `PosetSharedMiddle/ACPP/Packed` | 0 | 4.63 s | 2.46 GB | `5698f96a9cfbf636` |
| `PosetSharedMiddle/ACPP/Defs` | 0 | 1.34 s | 3.44 GB | `547fda8798b09e95` |
| `PosetSharedMiddle/ACPP/Swap` | 0 | 1.50 s | 3.45 GB | `91ab1980747bd741` |
| `PosetSharedMiddle/ACPP/Component` | 0 | 1.53 s | 3.48 GB | `415ba7c1ef187eb4` |
| `PosetSharedMiddle/ACPP/CaseD` | 0 | 3.58 s | 3.65 GB | `acccbef50f230734` |
| `PosetSharedMiddle/ACPP/Dual` | 0 | 1.29 s | 3.45 GB | `77c58f96f790df77` |
| `PosetSharedMiddle/ACPP/Structure` | 0 | 1.56 s | 3.60 GB | `c3cd5f3d62fc2d27` |
| `PosetSharedMiddle/ACPP/ChooseTriple` | 0 | 2.06 s | 3.57 GB | `9f7e232b4117ff5b` |
| `PosetSharedMiddle/ACPP/Displacement` | 0 | 2.52 s | 3.68 GB | `068807fd3d6bb45b` |
| `PosetSharedMiddle/ACPP/Theorem13` | 0 | 1.41 s | 3.57 GB | `2709f0fcdaee4019` |
| `PosetSharedMiddle/ACPP/CaseA` | 0 | 1.58 s | 3.46 GB | `3d56f2723700bdfa` |
| `PosetSharedMiddle/ACPP/PackedMono` | 0 | 3.46 s | 2.96 GB | `f17ce9447b202c70` |
| `PosetSharedMiddle/ACPP/CaseC` | 0 | 2.50 s | 3.62 GB | `314888e10879bc36` |
| `PosetSharedMiddle/ACPP/CaseDIneq` | 0 | 3.93 s | 3.69 GB | `b6269e0281fda5fa` |
| `PosetSharedMiddle/ACPP/ListExt` | 0 | 0.86 s | 1.75 GB | `06c88e37df7ede77` |
| `PosetSharedMiddle/ACPP/Fishburn` | 0 | 1.94 s | 2.34 GB | `9c65ab0077009109` |
| `PosetSharedMiddle/ACPP/Positions` | 0 | 1.16 s | 2.32 GB | `248fa533df60cca1` |
| `PosetSharedMiddle/ACPP/LinExtList` | 0 | 0.96 s | 2.17 GB | `2400d6f33bad58d5` |
| `PosetSharedMiddle/ACPP/CrossProduct` | 0 | 1.50 s | 3.46 GB | `c6d348ca9a7ac7eb` |
| `PosetSharedMiddle/ACPP/LogConcave` | 0 | 1.13 s | 1.94 GB | `d8ea3be2df12632c` |
| `PosetSharedMiddle/ACPP/CaseBIneq` | 0 | 3.55 s | 2.86 GB | `4381f80fb941db32` |
| `PosetSharedMiddle/ACPP/Shift` | 0 | 1.43 s | 3.42 GB | `23112cc0f6eb5ef9` |
| `PosetSharedMiddle/ACPP/PairSeq` | 0 | 1.78 s | 3.47 GB | `f4e5cbe67acf1004` |
| `PosetSharedMiddle/ACPP/Promotion` | 0 | 1.32 s | 3.43 GB | `8fdf30b86f12cfb1` |
| `PosetSharedMiddle/ACPP/Lemma23` | 0 | 1.60 s | 3.45 GB | `708459c9a9433748` |
| `PosetSharedMiddle/ACPP/KSSeq` | 0 | 1.14 s | 3.43 GB | `3c654bac734992f8` |
| `PosetSharedMiddle/ACPP/PackingSeq` | 0 | 2.40 s | 2.44 GB | `8acf8ac29c0d5aaa` |
| `PosetSharedMiddle/ACPP/Packing` | 0 | 1.30 s | 3.54 GB | `045213baea7792a3` |
| `PosetSharedMiddle/ACPP/CaseB` | 0 | 1.80 s | 3.54 GB | `b0b85bf3181119c8` |
| `PosetSharedMiddle/Main` | 0 | 1.24 s | 3.56 GB | `541e0437f13c4bb4` |

All 42 sources are byte-identical to the blobs of `6d799c17c` (`git show 6d799c17c:<path> | sha256sum`); the build ran on the working tree, which was then committed unchanged. The 30 modules that this lane did not change have the same hashes as in §IV.4; `Defs` and `Main` changed as described in §V.3, and the other ten are new. The per-module logs contain no warning or error; the only output is that of the two `#print axioms` commands in `PosetPairShuffle.lean` (PR #122), which list `[propext, Classical.choice, Quot.sound]`. Earlier fresh builds in this lane also passed for all 42 modules; `leanchecker` and the axiom audit also passed against the one of `ce96fd270`'s sources.

## V.5 Axiom audit

The driver `Audit318e.lean` (Appendix M, SHA-256 `5b6d4df7…8b48`) imports `MathProofs.PosetSharedMiddle.Main`. It prints the axioms of 27 new declarations of this lane and of 7 earlier ones, the new statements, and the definitions that the hypotheses use. `#print axioms` follows dependencies transitively, so the line for `headline_of_kahnLinial_logConcave` covers every lemma that it uses. It was run against the oleans of §V.4:

```
$ systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 \
    env LEAN_PATH=<toolchain lib>:<Mathlib and its dependencies>:<oleans of §V.4> lean Audit318e.lean
```

Exit 0 (1.22 s, 3.54 GB). Output:

```
'PosetSharedMiddle.headline_of_kahnLinial_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_kahnLinial_packing_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.ksPacking_of_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftCaseB_of_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.caseB_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.one_third_le_of_isLCSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.exists_one_add_pow_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pow_lt_of_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.exists_isPacked' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsPacked.seqHeight_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsPacked.seqHeight_le_of_isLCSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsLCSeq.sum_mul_le_sq_div' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsLCSeq.sum_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsLCSeq.mul_tail_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsLCSeq.le_geom' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.sum_mul_ge_of_le_geom' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.isLCSeq_pairSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pairSeq_succ_le_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.prob_promote' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.PromSteps.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.PromSteps.exists_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.LinExt.exists_moveRight' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pairSeq_noGap' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pairSeq_one_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pairSeq_two_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.sum_pairSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.height_sub_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.prob_succ_eq_prob_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_kahnLinial_packing_caseB' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_bft' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_cited' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftCaseDIneq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftCrossProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.components' depends on axioms: [propext, Classical.choice, Quot.sound]
headline_of_kahnLinial_logConcave : KahnLinial → KSLogConcave → Headline
headline_of_kahnLinial_packing_logConcave : KahnLinial → KSPacking → KSLogConcave → Headline
ksPacking_of_logConcave : KSLogConcave → KSPacking
bftCaseB_of_logConcave : KSLogConcave → BFTCaseB
@isLCSeq_pairSeq : ∀ {α : Type} [inst : PartialOrder α] [inst_1 : Fintype α],
  KSLogConcave → ∀ {x y : α}, Incomp x y → IsLCSeq (pairSeq x y)
@pairSeq_succ_le_add : ∀ {α : Type u_1} [inst : PartialOrder α] [inst_1 : Fintype α] {x y : α},
  Incomp x y → ∀ {i : ℕ}, 1 ≤ i → pairSeq x y (i + 1) ≤ pairSeq x y i + pairSeq x y (i + 2)
@exists_isPacked : ∀ {l : ℕ} {q u : ℝ}, 0 < q → 0 < u → u ≤ 1 → PackLevel l q u → ∃ a b, IsPacked q u a b
@IsPacked.seqHeight_le_of_isLCSeq : ∀ {q u : ℝ} {a' b' : ℕ → ℝ},
  IsPacked q u a' b' →
    ∀ {a b : ℕ → ℝ},
      IsLCSeq a →
        IsLCSeq b →
          ∀ {N : ℕ},
            (∀ (i : ℕ), N ≤ i → a i = 0) →
              (∀ (i : ℕ), N ≤ i → b i = 0) →
                ∑ i ∈ Finset.Ico 1 N, b i = q →
                  b 1 = q * u →
                    ∑ i ∈ Finset.Ico 1 N, a i + ∑ i ∈ Finset.Ico 1 N, b i = 1 →
                      a 1 = b 1 →
                        a 2 + b 2 ≤ a 1 + b 1 →
                          (∀ (i : ℕ), 1 ≤ i → a (i + 1) ≤ a i + a (i + 2)) →
                            seqHeight a' b' ≤ ∑ i ∈ Finset.Ico 1 N, ↑i * a i - ∑ i ∈ Finset.Ico 1 N, ↑i * b i
@one_third_le_of_isLCSeq : ∀ {a b : ℕ → ℝ},
  IsLCSeq a →
    IsLCSeq b →
      ∀ {N : ℕ},
        (∀ (i : ℕ), N ≤ i → b i = 0) →
          a 1 = b 1 →
            0 < b 1 →
              ∑ i ∈ Finset.Ico 1 N, a i + ∑ i ∈ Finset.Ico 1 N, b i = 1 →
                a 2 + b 2 ≤ a 1 + b 1 →
                  ∑ i ∈ Finset.Ico 1 N, ↑i * a i - ∑ i ∈ Finset.Ico 1 N, ↑i * b i ≤ 1 - 3 * b 1 + 2 * b 2 →
                    1 / 3 ≤ ∑ i ∈ Finset.Ico 1 N, b i
def PosetSharedMiddle.KSLogConcave : Prop :=
∀ (β : Type) [inst : PartialOrder β] [inst_1 : Fintype β] (x y : β),
  Incomp x y →
    ∀ (i : ℕ),
      1 ≤ i →
        ((prob fun L => ↑(↑L y) = ↑(↑L x) + i) * prob fun L => ↑(↑L y) = ↑(↑L x) + (i + 2)) ≤
            (prob fun L => ↑(↑L y) = ↑(↑L x) + (i + 1)) ^ 2 ∧
          ((prob fun L => ↑(↑L x) = ↑(↑L y) + i) * prob fun L => ↑(↑L x) = ↑(↑L y) + (i + 2)) ≤
            (prob fun L => ↑(↑L x) = ↑(↑L y) + (i + 1)) ^ 2
def PosetSharedMiddle.KahnLinial : Prop :=
∀ (β : Type) [inst : PartialOrder β] [inst_1 : Fintype β] (x y : β),
  x ≠ y → height x ≤ height y → (prob fun L => L.Before y x) ≤ 1 - Real.exp (-1)
def PosetSharedMiddle.KSPacking : Prop :=
∀ (β : Type) [inst : PartialOrder β] [inst_1 : Fintype β] (x y : β),
  Incomp x y →
    (prob fun L => L.Before y x) ≤ 67 / 242 →
      ∃ a b,
        IsPacked (prob fun L => L.Before y x) ((prob fun L => ↑(↑L x) = ↑(↑L y) + 1) / prob fun L => L.Before y x) a b ∧
          seqHeight a b ≤ height y - height x
def PosetSharedMiddle.BFTCaseB : Prop :=
∀ (β : Type) [inst : PartialOrder β] [inst_1 : Fintype β] (x y z : β),
  IsBFTTriple x y z → CaseB x y z → 1 / 3 ≤ prob fun L => L.Before y x
def PosetSharedMiddle.pairSeq.{u} : {α : Type u} → [PartialOrder α] → [Fintype α] → α → α → ℕ → ℝ :=
fun {α} [PartialOrder α] [Fintype α] x y i => prob fun L => ↑(↑L y) = ↑(↑L x) + i
structure PosetSharedMiddle.IsLCSeq (f : ℕ → ℝ) : Prop
number of parameters: 1
fields:
  PosetSharedMiddle.IsLCSeq.nonneg : ∀ (i : ℕ), 0 ≤ f i
  PosetSharedMiddle.IsLCSeq.logConcave : ∀ (i : ℕ), 1 ≤ i → f i * f (i + 2) ≤ f (i + 1) ^ 2
  PosetSharedMiddle.IsLCSeq.noGap : ∀ (i : ℕ), 1 ≤ i → f i = 0 → f (i + 1) = 0
constructor:
  PosetSharedMiddle.IsLCSeq.mk {f : ℕ → ℝ} (nonneg : ∀ (i : ℕ), 0 ≤ f i)
    (logConcave : ∀ (i : ℕ), 1 ≤ i → f i * f (i + 2) ≤ f (i + 1) ^ 2)
    (noGap : ∀ (i : ℕ), 1 ≤ i → f i = 0 → f (i + 1) = 0) : IsLCSeq f
def PosetSharedMiddle.prob.{u} : {α : Type u} →
  [inst : PartialOrder α] → [inst_1 : Fintype α] → (LinExt α → Prop) → ℝ :=
fun {α} [PartialOrder α] [Fintype α] E => ↑(Nat.card { L // E L }) / ↑(Nat.card (LinExt α))
def PosetSharedMiddle.LinExt.{u} : (α : Type u) → [PartialOrder α] → [Fintype α] → Type u :=
fun α [PartialOrder α] [Fintype α] => { r // StrictMono ⇑r }
```

All 34 declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. The definitions of `KahnLinial`, `KSPacking`, `BFTCaseB`, `prob` and `LinExt` are printed byte for byte as in §IV.5.

## V.6 Source scan (forbidden constructs) and names

```
$ grep -rnw "sorry\|admit\|native_decide" lean/MathProofs/PosetSharedMiddle/
$ grep -rnE "^\s*(axiom|unsafe|@\[implemented_by|@\[extern)" lean/MathProofs/PosetSharedMiddle/
$ grep -rnw "sorry\|admit\|native_decide" lean/MathProofs/PosetPairShuffle.lean
```

No match; each exits 1.

A declaration of `PosetSharedMiddle` whose name is also a root-level name is ambiguous under `open PosetSharedMiddle`. To find such names, `gen_names.py` (Appendix P) lists the 606 `theorem`, `lemma`, `def`, `abbrev`, `structure` and `inductive` declarations of `PosetSharedMiddle/*.lean` and `PosetSharedMiddle/ACPP/*.lean` with their enclosing namespaces, less `PosetSharedMiddle`. `Clash.lean` (Appendix P) imports `MathProofs.PosetSharedMiddle.Main` and tests whether the environment contains each of these names at the root. Against the oleans of §V.4 it exits 0 (1.39 s) and prints:

```
ROOT CLASH: DependsOn Statement.lean
checked 606 names
```

The lemma now called `exists_one_add_pow_lt` was first named `exists_pow_lt`, a name that Mathlib also uses (`Mathlib/Algebra/Order/Archimedean/Defs.lean`); it was renamed before the first commit. The only match left is `DependsOn` (`Statement.lean`, Part I; also `Mathlib/Logic/Function/DependsOn.lean`). This lane does not change `Statement.lean`, so it is left as it is.

## V.7 Independent kernel replay (`leanchecker`)

The command of §I.6 (`MemoryMax=4G`, `timeout 600`), against the oleans of §V.4, for all 42 modules (log start `2026-12-10T20:47:01Z`, end `20:47:57Z`):

| Module | exit | wall | max RSS |
|---|---|---|---|
| `MathProofs.PosetSharedMiddle.Statement` | 0 | 1.21 s | 1.84 GB |
| `MathProofs.PosetPairShuffle` | 0 | 1.47 s | 3.01 GB |
| `MathProofs.PosetSharedMiddle.Extension` | 0 | 1.26 s | 3.00 GB |
| `MathProofs.PosetSharedMiddle.Imposed` | 0 | 1.27 s | 3.00 GB |
| `MathProofs.PosetSharedMiddle.Chain` | 0 | 1.30 s | 3.01 GB |
| `MathProofs.PosetSharedMiddle.Binomial` | 0 | 1.14 s | 1.89 GB |
| `MathProofs.PosetSharedMiddle.SharedMiddle` | 0 | 1.28 s | 3.01 GB |
| `MathProofs.PosetSharedMiddle.MarkedPath` | 0 | 1.27 s | 3.01 GB |
| `MathProofs.PosetSharedMiddle.FirstVertex` | 0 | 1.26 s | 3.00 GB |
| `MathProofs.PosetSharedMiddle.Margin` | 0 | 1.04 s | 1.89 GB |
| `MathProofs.PosetSharedMiddle.Balance` | 0 | 1.26 s | 3.00 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Expect` | 0 | 1.29 s | 3.01 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Packed` | 0 | 1.20 s | 2.06 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Defs` | 0 | 1.26 s | 3.02 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Swap` | 0 | 1.34 s | 3.01 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Component` | 0 | 1.37 s | 3.03 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseD` | 0 | 1.48 s | 3.13 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Dual` | 0 | 1.28 s | 3.03 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Structure` | 0 | 1.35 s | 3.12 GB |
| `MathProofs.PosetSharedMiddle.ACPP.ChooseTriple` | 0 | 1.38 s | 3.12 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Displacement` | 0 | 1.51 s | 3.13 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Theorem13` | 0 | 1.28 s | 3.12 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseA` | 0 | 1.29 s | 3.03 GB |
| `MathProofs.PosetSharedMiddle.ACPP.PackedMono` | 0 | 1.39 s | 2.43 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseC` | 0 | 1.39 s | 3.13 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseDIneq` | 0 | 2.16 s | 3.13 GB |
| `MathProofs.PosetSharedMiddle.ACPP.ListExt` | 0 | 0.91 s | 1.45 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Fishburn` | 0 | 1.22 s | 1.97 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Positions` | 0 | 1.05 s | 1.96 GB |
| `MathProofs.PosetSharedMiddle.ACPP.LinExtList` | 0 | 1.05 s | 1.84 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CrossProduct` | 0 | 1.27 s | 3.04 GB |
| `MathProofs.PosetSharedMiddle.ACPP.LogConcave` | 0 | 1.02 s | 1.60 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseBIneq` | 0 | 1.24 s | 2.43 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Shift` | 0 | 1.39 s | 3.01 GB |
| `MathProofs.PosetSharedMiddle.ACPP.PairSeq` | 0 | 1.55 s | 3.01 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Promotion` | 0 | 1.34 s | 3.01 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Lemma23` | 0 | 1.42 s | 3.01 GB |
| `MathProofs.PosetSharedMiddle.ACPP.KSSeq` | 0 | 1.26 s | 3.03 GB |
| `MathProofs.PosetSharedMiddle.ACPP.PackingSeq` | 0 | 1.20 s | 2.05 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Packing` | 0 | 1.29 s | 3.12 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseB` | 0 | 1.39 s | 3.12 GB |
| `MathProofs.PosetSharedMiddle.Main` | 0 | 1.29 s | 3.13 GB |
| `MathProofs.PosetSharedMiddle.NoSuchModule` | 1 | 0.53 s | 0.13 GB |

The control prints `uncaught exception: Could not find any oleans for: MathProofs.PosetSharedMiddle.NoSuchModule`.

## V.8 Negative control and continuous integration

`Neg318e.lean` (Appendix N, SHA-256 `084f2267…1efb`) postulates the Kahn–Saks inequality, proves `KahnLinial` with `sorry`, and derives `Headline` from them with `headline_of_kahnLinial_logConcave`. Same command as §V.5; exit 0 (1.18 s, 3.52 GB). Output:

```
Neg318e.lean:4:8: warning: declaration uses `sorry`
'neg_headline' depends on axioms: [neg_logConcave, propext, sorryAx, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_kahnLinial_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
```

So a postulated or `sorry`-proved hypothesis shows up in `#print axioms`, and `headline_of_kahnLinial_logConcave` itself uses neither.

**Continuous integration.** The same workflow as §I.8. Every push of this lane passed, on both events.

| Commit | Event | Run | Conclusion | Created → updated (UTC, 2026-12-10) |
|---|---|---|---|---|
| `b4c3e9849` (Part IV's last) | push | [48611524265](https://github.com/derekblair/math-proofs/actions/runs/48611524265) | success | 18:02:59 → 18:06:05 |
| `b4c3e9849` | pull_request | [48611540473](https://github.com/derekblair/math-proofs/actions/runs/48611540473) | success | 18:03:04 → 18:05:25 |
| `ce96fd270` | push | [48642219095](https://github.com/derekblair/math-proofs/actions/runs/48642219095) | success | 20:38:10 → 21:01:41 |
| `ce96fd270` | pull_request | [48642229958](https://github.com/derekblair/math-proofs/actions/runs/48642229958) | success | 20:38:14 → 20:58:34 |
| `6d799c17c` (final Lean sources) | push | [48644158471](https://github.com/derekblair/math-proofs/actions/runs/48644158471) | success | 20:48:28 → 21:17:54 |
| `6d799c17c` | pull_request | [48644172208](https://github.com/derekblair/math-proofs/actions/runs/48644172208) | success | 20:48:32 → 21:11:35 |

The log of run 48644158471 (final Lean sources) was downloaded with `gh run view 48644158471 --log` and checked with `logcheck5.py` (Appendix Q):

- Its build step ends with `Build completed successfully (18524 jobs).`
- It builds exactly the 42 modules of the PR: `MathProofs.PosetPairShuffle` and the 41 `MathProofs.PosetSharedMiddle` modules, the ten new ones among them.
- It contains no `declaration uses 'sorry'` and no `error:`.
- On these files it shows only two kinds of line:
  - Lake's repository-wide module-system notice (§I.8), on the 19 modules that import Mathlib directly (the 16 of §IV.8 and the new `ACPP/LogConcave`, `ACPP/CaseBIneq` and `ACPP/PairSeq`);
  - the `info:` lines of the two `#print axioms` commands in `PosetPairShuffle.lean` (PR #122), which list `[propext, Classical.choice, Quot.sound]`.

The log of run 48642219095 (`ce96fd270`) gave the same results.

The commit that adds this Part V changes no Lean file, so its own CI runs are not listed.

## V.9 The two remaining hypotheses on small posets

A conditional theorem whose hypothesis is false says nothing. `KahnLinial` and `KSLogConcave` are published theorems, but each is a transcription, so `hyp_check.py` (Appendix O, SHA-256 `331b97cc…82c1`) tests both, as written in `ACPP/Defs.lean`, by listing all linear extensions of small posets:

- every relation on the pairs `a < b` of `{0, …, n − 1}`, closed transitively, for `n = 2, 3, 4`, which gives every naturally labelled poset on 2–4 elements, some of them more than once;
- 1,500 random posets on 5–7 elements (random relation with edge probability 0.15, 0.25, 0.35 or 0.5, randomly relabelled; seed 11).

`KSLogConcave` is checked in integers: for every ordered pair `x ∥ y` and `1 ≤ i < n`, `N(i) N(i + 2) ≤ N(i + 1)²`, where `N(d)` counts the extensions with `f(y) − f(x) = d`. Every ordered pair is checked, so this covers both conjuncts. `KahnLinial` is checked for every ordered pair `x ≠ y` with `h(x) ≤ h(y)`, the heights computed exactly as fractions, and `P[f(y) < f(x)] ≤ 1 − e⁻¹` tested in floating point with tolerance `10⁻¹²` (the script's opening comment says that all arithmetic is exact, which is wrong on this point). The script stops at the first failure.

```
$ python3 -I hyp_check.py
exhaustive n<=4 done {'kl': 468, 'kl_bad': 0, 'ks': 1012}
random n=5..7, 1500 posets done {'kl': 26427, 'kl_bad': 0, 'ks': 143462}
```

Exit 0 (1.05 s). The counters are cumulative: in all, 143,462 instances of `KSLogConcave` (1,012 in the exhaustive part) and 26,427 of `KahnLinial` (468 in the exhaustive part), with no failure. This is a check of the transcriptions on small cases, not a proof.

## V.10 Paper

- **What it claims now.**
  - Abstract and §1: the margin is proved only conditionally, from two published theorems, the Kahn–Linial bound and the Kahn–Saks inequality. The packing lemma and [BFT95, Thm 4.2] are proved from the latter. [BFT95, Lemma 2.2] is false as printed; its comparison of heights is proved for finitely supported sequences under (2.5) and (2.6) from `i = 1`.
  - New §14, "The packing lemma and Case B from the Kahn–Saks inequality":
    - Definition 14.1, the Kahn–Saks inequality, transcribed from [FT93, Thm 2.4];
    - Lemma 14.2, the other conditions of [BFT95, Lemma 2.1];
    - Lemma 14.3, [FT93, Lemma 2.3], with the remark that [FT93, §4] proves it with the same three cases, and that the third case uses promotion here and a shift in [FT93];
    - Lemma 14.4, the packing lemma for sequences, with the remark that [BFT95] takes Lemma 2.2 from [KS84] without proof and that [KS84] was not consulted;
    - Theorem 14.5, the packing lemma;
    - Theorem 14.6, [BFT95, Thm 4.2], quoting the sketch ([FT93, Thm 6.2] has the same one), with a complete proof;
    - Lemma 14.7, the one-variable lemma;
    - Corollary 14.8, `headline_of_kahnLinial_logConcave`;
    - Remark 14.9: the Kahn–Saks inequality implies the packing lemma and [BFT95, Thm 4.2], so as a statement it is not weaker than these two; what is smaller is what remains unformalized.
  - Remark 12.4 now ends with Lemma 2.2 for finitely supported sequences with (2.5) and (2.6) from `i = 1` and `B(1 + 2ε) ≤ 1`, and why no packed pair exists otherwise.
  - §15: the Lean table has seven new rows, one for each result of §14, and is split into two floats.
  - §16 says that the margin is proved conditionally on input 1 and the Kahn–Saks inequality, neither formalized, and that the Kahn–Saks inequality is transcribed from [FT93, Thm 2.4] and was not compared with [KS84].
- **Build.** As in §I.12, in the preprint folder:
  ```
  SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --untrusted paper.tex
  ```
  Exit 0, and tectonic printed no warning. A second build in a scratch directory gave a byte-identical PDF.
  - `paper.tex` SHA-256: `30a0e91ee2656f7198f13332ddc7019d886dc8c15703106fe76838442e0c80d3`
  - `paper.pdf` SHA-256: `3a72fcc3776fc1b4f1416f07f42d3f05ff486d17ff054483fc7f9bcb9835f25b`
  - 18 pages, US letter.
- **Visual check.** All 18 pages were rendered with `pdftoppm -r 70` and inspected. The last changes touch pages 1 and 9 only: those two pages were inspected again, page 1 still ends with the same text, and `pdftotext` shows that pages 10–18 begin and end as before.
- **A correction to §IV.9.** §IV.9 says: "The TeX log has no warnings, overfull or underfull boxes, or undefined references." Tectonic reports box warnings on its standard output, and `paper.log` does not record them. Rebuilding `b4c3e9849`'s `paper.tex` (SHA-256 `f9cd67db…acc7`) in a scratch directory with `--keep-logs` reproduces its PDF (SHA-256 `64db4ce4…a450`) and prints one warning, `paper.tex:756: Underfull \hbox (badness 2359) in paragraph at lines 754--756`, which its 445-line `paper.log` does not contain. The paragraph at lines 754–756 ("With Theorem 12.2(3), …", now on page 11) is reworded in this lane, and the build has no warning. The PDF of §IV.9 is unaffected; only that sentence of §IV.9 was wrong.

## V.11 The exact remaining gap

`headline_of_kahnLinial_logConcave : KahnLinial → KSLogConcave → Headline`. The hypotheses are in `ACPP/Defs.lean` and printed in §V.5:

- `KahnLinial` (ACPP Lemma 2.1, cited from [KL91, p. 365] and [AK25a, Cor. 5.1(b)]), unchanged: for distinct `x, y` with `h(x) ≤ h(y)`, `P[f(y) < f(x)] ≤ 1 − e⁻¹`.
- `KSLogConcave` (the Kahn–Saks inequality, [KS84], as [FT93, Thm 2.4] states it), new: for incomparable `x, y` and every `i ≥ 1`, `a_i a_{i+2} ≤ a_{i+1}²` and `b_i b_{i+2} ≤ b_{i+1}²`, where `a_i = P[f(y) − f(x) = i]` and `b_i = P[f(x) − f(y) = i]`.

Compared with §IV.10:

- `KahnLinial` is unchanged.
- `KSPacking` and `BFTCaseB` are proved from `KSLogConcave`.
- `headline_of_kahnLinial_packing_caseB` is kept. Its hypotheses follow from those of `headline_of_kahnLinial_logConcave`, since `KSLogConcave` implies `KSPacking` and `BFTCaseB`. So it is still the form with the weakest hypotheses, and the new hypothesis is not strictly smaller as a formula.

The brief asks for the gap to be restated as a strictly smaller explicit hypothesis if all three statements are infeasible. In logical strength it is not smaller: this tranche found no hypothesis strictly weaker than `KSPacking ∧ BFTCaseB` from which, with `KahnLinial`, Lean derives `Headline`.

What is strictly smaller is the mathematics that `Headline` rests on without a kernel-checked proof. Part IV's form needed, besides Lemma 2.1:

- the packing lemma, which had no checked proof and whose published sequence form, [BFT95, Lemma 2.2], is false as printed (§III.3);
- [BFT95, Thm 4.2], which is published, in [BFT95] and in [FT93, Thm 6.2], with only a sketch.

Now the only unformalized inputs are two published theorems, and everything between them and `Headline` is kernel-checked. Closing the gap means formalizing the following. Neither was attempted in this tranche.

- **The Kahn–Linial bound.** [KL91] prove it with the Brunn–Minkowski inequality ([BFT95, §1], [FT93, §1]; [KL91] was not consulted). The pinned Mathlib has no Brunn–Minkowski inequality: `grep -rln "Brunn"` over its sources finds only `Analysis/Convex/Intrinsic.lean`, a bibliography entry (§IV.10).
- **The Kahn–Saks inequality.** [KS84] prove it with the Aleksandrov–Fenchel inequalities for mixed volumes. [BFT95, §2]: "The proof of (2.6) uses the Alexandrov-Fenchel inequalities for mixed volumes; a highly non-elementary piece of theory." ([KS84] was not consulted.) The pinned Mathlib has none: `grep -rlni "Aleksandrov\|Alexandrov.Fenchel\|mixedVolume\|mixed volume"` over its sources finds nothing.

## V.12 Files changed by this lane

- `lean/MathProofs/PosetSharedMiddle/ACPP/` (new): `LogConcave`, `CaseBIneq`, `Shift`, `PairSeq`, `Promotion`, `Lemma23`, `KSSeq`, `PackingSeq`, `Packing`, `CaseB`.
- `lean/MathProofs/PosetSharedMiddle/ACPP/Defs.lean`: adds `KSLogConcave`; docstrings.
- `lean/MathProofs/PosetSharedMiddle/Main.lean`: imports `ACPP/CaseB` and `ACPP/Packing`; adds `headline_of_kahnLinial_packing_logConcave` and `headline_of_kahnLinial_logConcave`; updates the module docstring.
- `CONTENTS.md`: the #318 entry names `headline_of_kahnLinial_logConcave` and the two published theorems. It lists [FT93, Lemma 2.3] and the comparison of heights in [BFT95, Lemma 2.2] among the results proved, and says that the packing lemma and [BFT95, Thm 4.2] are proved from the Kahn–Saks inequality.
- `lean/docs/poset-shared-middle-budget.md`, `preprints/poset-shared-middle-budget/paper.tex` and `paper.pdf`, and `VERIFY-318.md`.

## Appendix M: `Audit318e.lean` (SHA-256 `5b6d4df7b48b7b2d2a8d67772efe4dafed816f01cf1ae408245bd882b93b8b48`)

```lean
import MathProofs.PosetSharedMiddle.Main
open PosetSharedMiddle
#print axioms headline_of_kahnLinial_logConcave
#print axioms headline_of_kahnLinial_packing_logConcave
#print axioms ksPacking_of_logConcave
#print axioms bftCaseB_of_logConcave
#print axioms caseB_height_bound
#print axioms one_third_le_of_isLCSeq
#print axioms exists_one_add_pow_lt
#print axioms pow_lt_of_mem_Icc
#print axioms exists_isPacked
#print axioms IsPacked.seqHeight_le
#print axioms IsPacked.seqHeight_le_of_isLCSeq
#print axioms IsLCSeq.sum_mul_le_sq_div
#print axioms IsLCSeq.sum_mul_le
#print axioms IsLCSeq.mul_tail_le
#print axioms IsLCSeq.le_geom
#print axioms sum_mul_ge_of_le_geom
#print axioms isLCSeq_pairSeq
#print axioms pairSeq_succ_le_add
#print axioms prob_promote
#print axioms PromSteps.inj
#print axioms PromSteps.exists_of_lt
#print axioms LinExt.exists_moveRight
#print axioms pairSeq_noGap
#print axioms pairSeq_one_pos
#print axioms pairSeq_two_add_le
#print axioms sum_pairSeq
#print axioms height_sub_eq_sum
#print axioms prob_succ_eq_prob_succ
#print axioms headline_of_kahnLinial_packing_caseB
#print axioms headline_of_bft
#print axioms headline_of_cited
#print axioms bftCaseDIneq
#print axioms bftCrossProduct
#print axioms components
#check @headline_of_kahnLinial_logConcave
#check @headline_of_kahnLinial_packing_logConcave
#check @ksPacking_of_logConcave
#check @bftCaseB_of_logConcave
#check @isLCSeq_pairSeq
#check @pairSeq_succ_le_add
#check @exists_isPacked
#check @IsPacked.seqHeight_le_of_isLCSeq
#check @one_third_le_of_isLCSeq
#print KSLogConcave
#print KahnLinial
#print KSPacking
#print BFTCaseB
#print pairSeq
#print IsLCSeq
#print prob
#print LinExt
```

## Appendix N: `Neg318e.lean` (SHA-256 `084f2267c523926f436ce630393cde02465da5b81bb85391bb34ef190d8e1efb`)

```lean
import MathProofs.PosetSharedMiddle.Main
open PosetSharedMiddle
axiom neg_logConcave : KSLogConcave
theorem neg_kahnLinial : KahnLinial := sorry
theorem neg_headline : Headline :=
  headline_of_kahnLinial_logConcave neg_kahnLinial neg_logConcave
#print axioms neg_headline
#print axioms headline_of_kahnLinial_logConcave
```

## Appendix O: `hyp_check.py` (SHA-256 `331b97cca1423ec3c6d46edccabf329bdab06b449c886581875a5e13619982c1`)

```python
# Sanity check of the two remaining hypotheses as transcribed in Defs.lean, by brute force over
# all linear extensions of small posets (exact integer/rational arithmetic):
#  KSLogConcave: x || y, i >= 1: N(i) N(i+2) <= N(i+1)^2, N(d) = #{L : L(y) - L(x) = d}
#  KahnLinial:   x != y, h(x) <= h(y): P[L(y) < L(x)] <= 1 - 1/e, h = average position.
import itertools, random, math, sys
from fractions import Fraction

def closure(n, rel):
    lt = [[False]*n for _ in range(n)]
    for a, b in rel: lt[a][b] = True
    for k in range(n):
        for i in range(n):
            if lt[i][k]:
                for j in range(n):
                    if lt[k][j]: lt[i][j] = True
    return lt

def linexts(n, lt):
    out = []
    def rec(placed, seq):
        if len(seq) == n:
            out.append(tuple(seq)); return
        for e in range(n):
            if e in placed: continue
            if all((not lt[a][e]) or a in placed for a in range(n)):
                placed.add(e); seq.append(e); rec(placed, seq); seq.pop(); placed.discard(e)
    rec(set(), [])
    return out

def check(n, lt, st):
    exts = linexts(n, lt)
    E = len(exts)
    pos = [[0]*n for _ in exts]
    for k, L in enumerate(exts):
        for p, e in enumerate(L): pos[k][e] = p
    h = [Fraction(sum(pos[k][e] for k in range(E)), E) for e in range(n)]
    bound = 1 - math.exp(-1)
    for x in range(n):
        for y in range(n):
            if x == y: continue
            if h[x] <= h[y]:
                st['kl'] += 1
                p = sum(1 for k in range(E) if pos[k][y] < pos[k][x]) / E
                if p > bound + 1e-12:
                    st['kl_bad'] += 1
                    print('KahnLinial FAIL', n, x, y, p); sys.exit(1)
            if lt[x][y] or lt[y][x]: continue
            N = [0]*(n + 3)
            for k in range(E):
                d = pos[k][y] - pos[k][x]
                if d > 0: N[d] += 1
            for i in range(1, n):
                st['ks'] += 1
                if N[i]*N[i+2] > N[i+1]**2:
                    print('KSLogConcave FAIL', n, x, y, i, N); sys.exit(1)

st = {'kl': 0, 'kl_bad': 0, 'ks': 0}
# exhaustive: all DAGs on n <= 4 (as relations on ordered pairs a<b of a fixed labeling), all n
for n in range(2, 5):
    pairs = [(a, b) for a in range(n) for b in range(n) if a < b]
    for mask in range(1 << len(pairs)):
        rel = [pairs[j] for j in range(len(pairs)) if (mask >> j) & 1]
        check(n, closure(n, rel), st)
print('exhaustive n<=4 done', st)
random.seed(11)
for t in range(1500):
    n = random.randint(5, 7)
    p = random.choice([0.15, 0.25, 0.35, 0.5])
    rel = [(a, b) for a in range(n) for b in range(a + 1, n) if random.random() < p]
    perm = list(range(n)); random.shuffle(perm)
    rel = [(perm[a], perm[b]) for a, b in rel]
    check(n, closure(n, rel), st)
print('random n=5..7, 1500 posets done', st)
```

## Appendix P: the name check (§V.6)

`gen_names.py` (SHA-256 `6c05a49cd37b055e0adbecf59bc6b31f61cc437409ebeb66671f81b4285e23ad`), run as `python3 -I gen_names.py lean/MathProofs/PosetSharedMiddle > names.txt` (exit 0; 606 lines, SHA-256 `75613d33…08c1`):

```python
"""List the declarations of PosetSharedMiddle/*.lean and PosetSharedMiddle/ACPP/*.lean as
'<name relative to PosetSharedMiddle> <file>', one per line (input of Clash.lean)."""
import os, re, sys
root = sys.argv[1]  # lean/MathProofs/PosetSharedMiddle
DECL = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|partial)\s+)*'
                  r'(?:theorem|lemma|def|abbrev|structure|inductive)\s+([^\s:({\[]+)')
for sub in ['', 'ACPP']:
    d = os.path.join(root, sub)
    for fn in sorted(f for f in os.listdir(d) if f.endswith('.lean')):
        src = open(os.path.join(d, fn), encoding='utf-8').read()
        while '/-' in src:  # drop comments (no nesting in these files)
            i = src.index('/-'); src = src[:i] + src[src.index('-/', i + 2) + 2:]
        src = re.sub(r'--[^\n]*', '', src)
        stack = []
        for line in src.split('\n'):
            m = re.match(r'^\s*(namespace|section)\b\s*(\S*)', line)
            if m:
                stack.append((m.group(1), m.group(2))); continue
            if re.match(r'^\s*end\b', line):
                stack.pop(); continue
            m = DECL.match(line)
            if m:
                ns = [p for k, n in stack if k == 'namespace' for p in n.split('.')]
                if ns[:1] == ['PosetSharedMiddle']: ns = ns[1:]
                print('.'.join(ns + [m.group(1)]), os.path.join(sub, fn) if sub else fn)
```

`Clash.lean` (SHA-256 `e639ed7e565757bfd97459cf69cf4bbf71b9b4154974f3ccca097df240713612`), run in the directory of `names.txt` with the command of §V.5:

```lean
import MathProofs.PosetSharedMiddle.Main
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let names := (← IO.FS.lines "names.txt")
  let mut n := 0
  for l in names do
    let parts := l.splitOn " "
    let nm := (parts[0]!).toName
    if env.contains nm then IO.println s!"ROOT CLASH: {l}"
    n := n + 1
  IO.println s!"checked {n} names"
```

## Appendix Q: `logcheck5.py` (SHA-256 `7882323d57baceae57a3c87b4f5c6584c09bcc9ec304252fa0857dde39bd822c`)

Run as `python3 -I logcheck5.py run-<id>.log fresh-order.txt`, where `fresh-order.txt` lists the 42 source files of §V.4, one per line, relative to `lean/` (§V.8).

```python
"""Check a `gh run view <id> --log` file of the math-proofs CI for the modules of PR #318.

usage: python3 -I logcheck5.py <run.log> <fresh-order.txt>
"""
import re, sys

log = open(sys.argv[1], encoding='utf-8', errors='replace').read().split('\n')
mods = [l.strip().removesuffix('.lean').replace('/', '.') for l in open(sys.argv[2]) if l.strip()]
mods = set(mods)
done = [l for l in log if 'Build completed successfully' in l]
print('build completed lines:', [re.sub(r'^.*Z ', '', l) for l in done])
built = {}
for l in log:
    m = re.search(r'(✔|⚠|✖) \[\d+/\d+\] (Built|Replayed) (MathProofs\.[\w.]+) \(', l)
    if m and m.group(3) in mods:
        built[m.group(3)] = (m.group(1), m.group(2))
print('PR modules built: %d of %d; missing: %s' % (len(built), len(mods), sorted(mods - set(built))))
print('marks:', {k: sum(1 for v in built.values() if v[0] == k) for k in '✔⚠✖'},
      'verbs:', {k: sum(1 for v in built.values() if v[1] == k) for k in ['Built', 'Replayed']})
print("lines with \"declaration uses 'sorry'\":", sum("declaration uses 'sorry'" in l for l in log))
print('lines with "error:":', sum('error:' in l for l in log))
files = re.compile(r'MathProofs/(PosetPairShuffle|PosetSharedMiddle/[\w/]+)\.lean')
notice, axioms, other = set(), [], []
for l in log:
    m = files.search(l)
    if not m or not re.search(r'Z (warning|info|error|trace)\b', l):
        continue
    if 'designed for use with the module system' in l:
        notice.add(m.group(0))
    elif re.search(r"Z info: .*depends on axioms: \[propext, Classical\.choice, Quot\.sound\]$", l):
        axioms.append(re.sub(r'^.*Z info: ', '', l))
    else:
        other.append(l)
print('module-system notice on %d PR files' % len(notice))
print('axiom info lines:', axioms)
print('other message lines on PR files:', other)
```

# Part VI: formalization lane `math-formalize6-318` (nibbles), 2026-12-10

- **Brief.** Tranche 6, after Part V's PARTIAL verdict. In order:
  1. merge current `master` if it has moved, resolving conflicts by union; push; confirm CI green;
  2. discharge `KahnLinial` and `KSLogConcave`, largest faithful increment first, each transcription checked against its source verbatim before proving. If both are infeasible this tranche, deliver the largest proved increment and restate the gap as a strictly smaller explicit hypothesis, PARTIAL. Never weaken `Headline` or the earlier hypotheses;
  3. update the paper to claim exactly what Lean proves, and the `CONTENTS.md` entry.
- **Start.** PR #318 at `55a6c7be6` (Part V's report commit), draft, MERGEABLE. CI was green on both events of `55a6c7be6` (runs [48649975636](https://github.com/derekblair/math-proofs/actions/runs/48649975636), push, and [48649987403](https://github.com/derekblair/math-proofs/actions/runs/48649987403), pull_request, both `success`). `origin/master` was `1847c25b3`, already merged (§III.1); it moved during the lane (§VI.1).
- **Lane commits.**
  - `24fc695e8`: merge of `origin/master` at `07cd3e281` (§VI.1).
  - `d42e6c560`: two new modules, `ACPP/KahnLinialSeq` and `ACPP/KahnLinial`; `Main` imports `ACPP/KahnLinial` and proves `headline_of_logConcave`; docstrings of `ACPP/Defs` and `Main` name `KSLogConcave` as the one remaining hypothesis. The Lean sources are final as of this commit.
  - A last commit adds this Part VI, updates `lean/docs/poset-shared-middle-budget.md` and `CONTENTS.md`, and rebuilds the paper (§VI.10). It makes no Lean change.
- **Toolchain.** Unchanged: Lean 4.35.0, Mathlib `56a005855ea1`. Nothing was installed. Modules were built one at a time under `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0`; the largest RSS was 3.68 GB. Free disk stayed between 495 and 505 GB, above the brief's floor of 100 GB.

## Verdict: PARTIAL

**Proved in Lean** (namespace `PosetSharedMiddle`), with only the standard axioms:

| Source | Lean | Hypotheses |
|---|---|---|
| `(1 + d)^J ≤ e J d` for `d > 0` and `J = ⌈1/d⌉` (more generally, for `(J − 1)d ≤ 1 ≤ Jd`) | `one_add_pow_le_exp_mul`, `exists_one_add_pow_le_exp_mul` | none |
| The bound `1 − e⁻¹` for sequences: if `a, b ≥ 0` are log-concave from `i = 1` without internal zeros, `a` vanishes from `N` on, `a₁ = b₁ > 0`, `a₂ + b₂ ≤ a₁ + b₁` and `∑ i b_i ≤ ∑ i a_i`, then `B ≤ (1 − e⁻¹)(A + B)` (sums over `1 ≤ i < N`) | `IsLCSeq.mul_sub_le_sq`, `sum_le_one_sub_exp_mul` | none |
| ACPP v2, Lemma 2.1 ([KL91, p. 365], [AK25a, Cor. 5.1(b)]) | `kahnLinial_of_logConcave : KSLogConcave → KahnLinial` | the Kahn–Saks inequality |
| PR #318's headline | `headline_of_logConcave : KSLogConcave → Headline` | the Kahn–Saks inequality |

`Headline`, `ACPPParametric`, `CitedInputs`, `ACPPLemma23`, and the hypotheses `KahnLinial`, `KSPacking`, `BFTCaseB`, `BFTCrossProduct` and `KSLogConcave` are unchanged from Part V. `git diff 55a6c7be6 d42e6c560 -- lean/MathProofs/PosetSharedMiddle/Statement.lean` is empty. With comments and docstrings removed, `ACPP/Defs.lean` is identical at the two commits, and `Main.lean` differs by one import and the two lines of `headline_of_logConcave`. The definitions of `KahnLinial`, `KSLogConcave`, `KSPacking`, `BFTCaseB`, `pairSeq`, `IsLCSeq`, `prob` and `LinExt` printed in §VI.5 are byte for byte those printed in §V.5. `Headline` is **not** proved: it rests on one published theorem that is not formalized, the Kahn–Saks inequality (§VI.11).

Against the brief's list:

- `KahnLinial`: proved from `KSLogConcave` (`kahnLinial_of_logConcave`), not outright. The proof is an argument on the distance sequences of a pair (§VI.3), not the proof of [KL91].
- `KSLogConcave`: not formalized. [KS84] proves it with the Aleksandrov–Fenchel inequalities for mixed volumes, as [BFT95, §2] reports (§V.11), and Mathlib at the pinned commit has neither mixed volumes nor these inequalities (§VI.11). It was not attempted in this tranche.
- The gap. `Headline` now follows from `KSLogConcave` alone (`headline_of_logConcave`). Part V's gap was `KahnLinial` and `KSLogConcave`; the new gap is the single hypothesis `KSLogConcave`, a strict part of it, and `KahnLinial` is no longer assumed anywhere on the path to `Headline`. As formulas the two gaps are equivalent, since `KSLogConcave → KahnLinial` is now a theorem; what is strictly smaller is the mathematics that is not kernel-checked, one published theorem instead of two (§VI.11).

## VI.1 Merging `master`

At the start of the lane `git fetch origin master` gave `1847c25b3`, an ancestor of `55a6c7be6`, so there was nothing to merge. Before the first commit it gave `07cd3e281`, the merge of PR #293 (Erdős 86 affine stability). `git merge-tree --write-tree HEAD origin/master` reported no conflicts (tree `5969f55a7ea8…`), and `git merge --no-ff origin/master` produced that tree as `24fc695e8`. The merge changes 538 files: 491 under `research/`, 2 under `preprints/`, `VERIFY-293.md`, 43 new modules under `lean/MathProofs/Erdos86/`, and `lean/Main.lean`, which gains imports of those modules. None of them is a file of PR #318, and none is imported by the modules of §VI.4; `lean/lakefile.lean`, `lean/lean-toolchain`, `lean/lake-manifest.json`, `lean/Mathproofs.lean`, `.github/` and `CONTENTS.md` are unchanged. Before the push `git fetch` gave the same `origin/master`, and `git merge-base --is-ancestor` succeeded for `origin/master` and for `origin/brian/poset-shared-middle-budget-20261207` (`55a6c7be6`). The push `55a6c7be6..d42e6c560` was a fast-forward; the report commit is pushed the same way.

## VI.2 Reading the sources

Before proving anything, both remaining hypotheses were checked again against their sources.

- **`KahnLinial`**, against ACPP v2 (the arXiv PDF of Part II, SHA-256 `0ef795da…0890332`, re-read on its `pdftotext -layout` text), p. 6: "Lemma 2.1 ([KL91, p. 365],[AK25a, Cor. 5.1(b)]). Let `x, y` be distinct elements satisfying `h(x) ≤ h(y)`. Then `P[f(y) < f(x)] ≤ 1 − e⁻¹`." ACPP continues: "This result was first proved by Kahn and Linial [KL91, p. 365] via Grünbaum-type inequalities [Gru60]. Note that they stated the result for the case `h(x) = h(y)`, although their proof also covers the general case. A proof of the general statement appears in [AK25a, Cor. 5.1(b)]." The definitions are on pp. 5–6: "We use `f` to denote a uniformly random linear extension of `P`, and `P` and `E` to denote the corresponding probability measure and expectation, respectively", "the height `h(x) := E[f(x)]` is the expected position of `x` in a uniformly random linear extension `f` of `P`", with `f : X → [n]` a bijection (p. 1). `KahnLinial` (`ACPP/Defs.lean`, printed in §VI.5) says: for every finite poset and `x ≠ y` with `height x ≤ height y`, `prob (L.Before y x) ≤ 1 − exp (−1)`, where `height x = E[L.1 x + 1]` (`ACPP/Expect.lean`; `L.1` numbers positions from `0`) and `L.Before y x` is `L.1 y < L.1 x`. This is Lemma 2.1 in its general form. [KL91] and [AK25a] were not consulted.
- **`KSLogConcave`**, against [FT93] (scan SHA-256 `b5f69aca…b232`, §III.2), p. 3: "When `(x, y) ∈ P × P` is a fixed ordered pair of incomparable points, then for each positive integer `i`, we let `a_i` denote the probability that `h_L(y) − h_L(x) = i`, and we let `b_i` denote the probability that `h_L(x) − h_L(y) = i`"; p. 4, re-read on the page image of Part V: "Theorem 2.4. The sequences `{a_i : i ≥ 1}` and `{b_i : i ≥ 1}` are log-concave, i.e., for each `i ≥ 1`, `a²_{i+1} ≥ a_i a_{i+2}` and `b²_{i+1} ≥ b_i b_{i+2}`." `KSLogConcave` states both inequalities for every finite poset, all incomparable `x, y` and every `i ≥ 1`, with `a_i = P[L.1 y = L.1 x + i]` and `b_i = P[L.1 x = L.1 y + i]`. This is the transcription of §V.2, unchanged. [KS84] was not consulted.

Neither statement is stronger than its source, so `kahnLinial_of_logConcave` and `headline_of_logConcave` are not vacuous for that reason.

## VI.3 Proof architecture

`lean/docs/poset-shared-middle-budget.md` has the module table. The two new modules:

- `ACPP/KahnLinialSeq` (imports `ACPP/PackingSeq`): `one_add_pow_le_exp_mul`, `exists_one_add_pow_le_exp_mul`, `IsLCSeq.mul_sub_le_sq`, and the bound for sequences, `sum_le_one_sub_exp_mul`. It reuses `IsLCSeq.mul_tail_le`, `IsLCSeq.le_geom` and `sum_mul_ge_of_le_geom` (`ACPP/LogConcave`) and `IsLCSeq.sum_mul_le_sq_div` (`ACPP/PackingSeq`), all from Part V.
- `ACPP/KahnLinial` (imports `ACPP/CaseA`, `ACPP/KSSeq`, `ACPP/KahnLinialSeq`): `kahnLinial_of_logConcave`.

`Main` imports `ACPP/KahnLinial` and adds `headline_of_logConcave hLC := headline_of_kahnLinial_logConcave (kahnLinial_of_logConcave hLC) hLC`. The earlier theorems of `Main` are kept unchanged. `lean/Mathproofs.lean`, the lakefile, the toolchain, the manifest and the workflow are unchanged; the lakefile builds every submodule of `MathProofs`, so it picks up the new modules.

The proofs:

- **The exponential estimate** (`one_add_pow_le_exp_mul`). Let `d > 0` and `J ≥ 1` with `(J − 1)d ≤ 1 ≤ Jd`, and `u = Jd − 1 ∈ [0, d]`. From `1 + t ≤ eᵗ` (Mathlib's `Real.add_one_le_exp`), `(1 + d)^J ≤ (1 + d) e^{(J−1)d} = e (1 + d) e^{u−d}`, and `(1 + d) e^{u−d} ≤ (1 + d)/(1 + d − u) ≤ 1 + u = Jd`, since `(1 + u)(1 + d − u) = 1 + d + u(d − u)`. `exists_one_add_pow_le_exp_mul` takes `J = ⌈1/d⌉₊`.
- **The bound for sequences** (`sum_le_one_sub_exp_mul`). Let `A = ∑ a_i`, `B = ∑ b_i` and `d = a₁/A > 0`.
  1. Log-concavity of `a` gives `a₁ T₂ ≤ a₂ T₁` for the tail sums (`IsLCSeq.mul_tail_le`), that is `A(a₁ − a₂) ≤ a₁²` (`IsLCSeq.mul_sub_le_sq`). With `a₁ = b₁` and `a₂ + b₂ ≤ a₁ + b₁`, `b₂ ≤ 2a₁ − a₂ ≤ (1 + d) b₁`, so log-concavity of `b` gives `b_i ≤ b₁(1 + d)^{i−1}` for `i ≥ 1` (`IsLCSeq.le_geom`).
  2. Hence `d²(J B − ∑ i b_i) ≤ b₁((1 + d)^J − 1 − Jd)` for every `J` (`sum_mul_ge_of_le_geom`), and `∑ i a_i ≤ A²/a₁ = A/d` (`IsLCSeq.sum_mul_le_sq_div`). With `∑ i b_i ≤ ∑ i a_i` and `b₁ = dA` these give `Jd(A + B) ≤ A(1 + d)^J` for every `J`.
  3. With `J` from the exponential estimate, `Jd(A + B) ≤ e Jd A`, so `A + B ≤ eA`, which is `B ≤ (1 − e⁻¹)(A + B)`.

  Only `a` needs to vanish from `N` on; `b` enters through its first `N − 1` terms.
- **Lemma 2.1** (`kahnLinial_of_logConcave`). Let `x ≠ y` with `h(x) ≤ h(y)`. If `x < y`, then `y` never precedes `x`, so `P[f(y) < f(x)] = 0 ≤ 1 − e⁻¹`. If `y < x`, then `h(y) < h(x)` (`height_lt_of_lt`), which is excluded. Otherwise `x` and `y` are incomparable, and the sequences `a = pairSeq x y` and `b = pairSeq y x` satisfy the hypotheses of the bound for sequences with `N = |P|`: log-concavity without internal zeros (`isLCSeq_pairSeq`, from `KSLogConcave`), `a₁ = b₁ > 0` (`prob_succ_eq_prob_succ`, `pairSeq_one_pos`), (2.4) (`pairSeq_two_add_le`), vanishing from `|P|` on (`pairSeq_eq_zero`), and `∑ i a_i − ∑ i b_i = h(y) − h(x) ≥ 0` (`height_sub_eq_sum`). Since `∑ a_i = P[f(x) < f(y)]`, `∑ b_i = P[f(y) < f(x)]` (`sum_pairSeq`) and these add to `1` (`prob_before_add`), the bound is `P[f(y) < f(x)] ≤ 1 − e⁻¹`. The proof uses neither (2.5) nor the packing lemma.

The proof is not that of [KL91], which was not consulted: according to [BFT95, §1] and [FT93, §1], [KL91] uses the Brunn–Minkowski inequality, and ACPP says "Grünbaum-type inequalities". A continuous argument, through the order polytope and the bound `1/e` for log-concave densities, was considered first and set aside, since this development has none of its tools. The steps of the discrete argument were checked numerically before the Lean proof was written (§VI.9). We make no claim about whether it appears in the literature.

## VI.4 Fresh build (final sources, empty output directory, warnings as errors)

The module list is the closure of `MathProofs.PosetSharedMiddle.Main` under its `MathProofs` imports, in dependency order, computed from the sources by `gen_order.py` (Appendix U): Part V's 42 modules and the two new ones. Every module was compiled with `lean -DwarningAsError=true -R . -o … -i …`, one at a time, into a new empty directory, on the sources of `d42e6c560` (log start `2026-12-10T21:56:27Z`, end `21:57:44Z`, 44 oleans):

| Module | exit | wall | max RSS | source SHA-256 (prefix) |
|---|---|---|---|---|
| `PosetSharedMiddle/Statement` | 0 | 1.03 s | 2.16 GB | `95ef323ddb1c4031` |
| `MathProofs/PosetPairShuffle` | 0 | 1.66 s | 3.48 GB | `00b4895d1f46c3ff` |
| `PosetSharedMiddle/Extension` | 0 | 1.26 s | 3.43 GB | `6aaeafaba8286c13` |
| `PosetSharedMiddle/Imposed` | 0 | 1.30 s | 3.42 GB | `cbda6f0724a27dbb` |
| `PosetSharedMiddle/Chain` | 0 | 1.73 s | 3.44 GB | `85f9ab35613e2537` |
| `PosetSharedMiddle/Binomial` | 0 | 1.27 s | 2.24 GB | `98e46d8e4a20641b` |
| `PosetSharedMiddle/SharedMiddle` | 0 | 1.23 s | 3.41 GB | `bf455cee747e1ace` |
| `PosetSharedMiddle/MarkedPath` | 0 | 1.30 s | 3.44 GB | `cbd24ec039422490` |
| `PosetSharedMiddle/FirstVertex` | 0 | 1.19 s | 3.42 GB | `805184897e068ea1` |
| `PosetSharedMiddle/Margin` | 0 | 1.02 s | 2.23 GB | `142e6d9d1300d0d0` |
| `PosetSharedMiddle/Balance` | 0 | 1.23 s | 3.43 GB | `c37db6d06b264720` |
| `PosetSharedMiddle/ACPP/Expect` | 0 | 1.39 s | 3.46 GB | `352335474b90415b` |
| `PosetSharedMiddle/ACPP/Packed` | 0 | 4.59 s | 2.46 GB | `5698f96a9cfbf636` |
| `PosetSharedMiddle/ACPP/Defs` | 0 | 1.32 s | 3.44 GB | `e02d184f1fbd6ee4` |
| `PosetSharedMiddle/ACPP/Swap` | 0 | 1.53 s | 3.46 GB | `91ab1980747bd741` |
| `PosetSharedMiddle/ACPP/Component` | 0 | 1.48 s | 3.48 GB | `415ba7c1ef187eb4` |
| `PosetSharedMiddle/ACPP/CaseD` | 0 | 3.64 s | 3.66 GB | `acccbef50f230734` |
| `PosetSharedMiddle/ACPP/Dual` | 0 | 1.28 s | 3.46 GB | `77c58f96f790df77` |
| `PosetSharedMiddle/ACPP/Structure` | 0 | 1.52 s | 3.60 GB | `c3cd5f3d62fc2d27` |
| `PosetSharedMiddle/ACPP/ChooseTriple` | 0 | 2.12 s | 3.58 GB | `9f7e232b4117ff5b` |
| `PosetSharedMiddle/ACPP/Displacement` | 0 | 2.48 s | 3.66 GB | `068807fd3d6bb45b` |
| `PosetSharedMiddle/ACPP/Theorem13` | 0 | 1.38 s | 3.57 GB | `2709f0fcdaee4019` |
| `PosetSharedMiddle/ACPP/CaseA` | 0 | 1.60 s | 3.46 GB | `3d56f2723700bdfa` |
| `PosetSharedMiddle/ACPP/PackedMono` | 0 | 3.56 s | 2.97 GB | `f17ce9447b202c70` |
| `PosetSharedMiddle/ACPP/CaseC` | 0 | 2.54 s | 3.63 GB | `314888e10879bc36` |
| `PosetSharedMiddle/ACPP/CaseDIneq` | 0 | 3.89 s | 3.68 GB | `b6269e0281fda5fa` |
| `PosetSharedMiddle/ACPP/ListExt` | 0 | 0.87 s | 1.76 GB | `06c88e37df7ede77` |
| `PosetSharedMiddle/ACPP/Fishburn` | 0 | 1.97 s | 2.33 GB | `9c65ab0077009109` |
| `PosetSharedMiddle/ACPP/Positions` | 0 | 1.11 s | 2.32 GB | `248fa533df60cca1` |
| `PosetSharedMiddle/ACPP/LinExtList` | 0 | 0.95 s | 2.17 GB | `2400d6f33bad58d5` |
| `PosetSharedMiddle/ACPP/CrossProduct` | 0 | 1.51 s | 3.46 GB | `c6d348ca9a7ac7eb` |
| `PosetSharedMiddle/ACPP/LogConcave` | 0 | 1.08 s | 1.93 GB | `d8ea3be2df12632c` |
| `PosetSharedMiddle/ACPP/CaseBIneq` | 0 | 3.64 s | 2.86 GB | `4381f80fb941db32` |
| `PosetSharedMiddle/ACPP/Shift` | 0 | 1.44 s | 3.43 GB | `23112cc0f6eb5ef9` |
| `PosetSharedMiddle/ACPP/PairSeq` | 0 | 1.72 s | 3.47 GB | `f4e5cbe67acf1004` |
| `PosetSharedMiddle/ACPP/Promotion` | 0 | 1.36 s | 3.43 GB | `8fdf30b86f12cfb1` |
| `PosetSharedMiddle/ACPP/Lemma23` | 0 | 1.55 s | 3.45 GB | `708459c9a9433748` |
| `PosetSharedMiddle/ACPP/KSSeq` | 0 | 1.14 s | 3.43 GB | `3c654bac734992f8` |
| `PosetSharedMiddle/ACPP/PackingSeq` | 0 | 2.44 s | 2.44 GB | `8acf8ac29c0d5aaa` |
| `PosetSharedMiddle/ACPP/Packing` | 0 | 1.33 s | 3.54 GB | `045213baea7792a3` |
| `PosetSharedMiddle/ACPP/CaseB` | 0 | 1.83 s | 3.55 GB | `b0b85bf3181119c8` |
| `PosetSharedMiddle/ACPP/KahnLinialSeq` | 0 | 1.31 s | 2.53 GB | `82702931caa95c54` |
| `PosetSharedMiddle/ACPP/KahnLinial` | 0 | 1.23 s | 3.44 GB | `fbb242d80eda8a97` |
| `PosetSharedMiddle/Main` | 0 | 1.23 s | 3.56 GB | `725abac33f7212f2` |

All 44 sources are byte-identical to the blobs of `d42e6c560` (`tables6.py` compares each file with `git show d42e6c560:lean/<path>`), and the log records `HEAD` = `d42e6c560` with no uncommitted change under `lean/`. The 40 modules that this lane did not change have the same hashes as in §V.4; `Defs` and `Main` changed as described in §VI.3, and `ACPP/KahnLinialSeq` and `ACPP/KahnLinial` are new. The per-module logs contain no warning or error; the only output is that of the two `#print axioms` commands in `PosetPairShuffle.lean` (PR #122), which list `[propext, Classical.choice, Quot.sound]`.

## VI.5 Axiom audit

The driver `Audit318f.lean` (Appendix R, SHA-256 `6c7686db…d261`) imports `MathProofs.PosetSharedMiddle.Main`. It prints the axioms of the six new declarations of this lane and of the 34 declarations of Appendix M, the new statements, and the definitions that the hypotheses use, now with `Headline`. `#print axioms` follows dependencies transitively, so the line for `headline_of_logConcave` covers every lemma that it uses. It was run against the oleans of §VI.4:

```
$ systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 \
    env LEAN_PATH=<toolchain lib>:<Mathlib and its dependencies>:<oleans of §VI.4> lean Audit318f.lean
```

Exit 0 (1.36 s, 3.54 GB). Output:

```
'PosetSharedMiddle.headline_of_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.kahnLinial_of_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.sum_le_one_sub_exp_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.exists_one_add_pow_le_exp_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.one_add_pow_le_exp_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsLCSeq.mul_sub_le_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_kahnLinial_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_kahnLinial_packing_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.ksPacking_of_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftCaseB_of_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.caseB_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.one_third_le_of_isLCSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.exists_one_add_pow_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pow_lt_of_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.exists_isPacked' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsPacked.seqHeight_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsPacked.seqHeight_le_of_isLCSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsLCSeq.sum_mul_le_sq_div' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsLCSeq.sum_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsLCSeq.mul_tail_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsLCSeq.le_geom' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.sum_mul_ge_of_le_geom' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.isLCSeq_pairSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pairSeq_succ_le_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.prob_promote' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.PromSteps.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.PromSteps.exists_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.LinExt.exists_moveRight' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pairSeq_noGap' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pairSeq_one_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pairSeq_two_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.sum_pairSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.height_sub_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.prob_succ_eq_prob_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_kahnLinial_packing_caseB' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_bft' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_cited' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftCaseDIneq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftCrossProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.components' depends on axioms: [propext, Classical.choice, Quot.sound]
headline_of_logConcave : KSLogConcave → Headline
kahnLinial_of_logConcave : KSLogConcave → KahnLinial
@sum_le_one_sub_exp_mul : ∀ {a b : ℕ → ℝ},
  IsLCSeq a →
    IsLCSeq b →
      ∀ {N : ℕ},
        (∀ (i : ℕ), N ≤ i → a i = 0) →
          a 1 = b 1 →
            0 < a 1 →
              a 2 + b 2 ≤ a 1 + b 1 →
                ∑ i ∈ Finset.Ico 1 N, ↑i * b i ≤ ∑ i ∈ Finset.Ico 1 N, ↑i * a i →
                  ∑ i ∈ Finset.Ico 1 N, b i ≤
                    (1 - Real.exp (-1)) * (∑ i ∈ Finset.Ico 1 N, a i + ∑ i ∈ Finset.Ico 1 N, b i)
@exists_one_add_pow_le_exp_mul : ∀ {d : ℝ}, 0 < d → ∃ J, 0 < ↑J * d ∧ (1 + d) ^ J ≤ Real.exp 1 * (↑J * d)
headline_of_kahnLinial_logConcave : KahnLinial → KSLogConcave → Headline
headline_of_kahnLinial_packing_logConcave : KahnLinial → KSPacking → KSLogConcave → Headline
ksPacking_of_logConcave : KSLogConcave → KSPacking
bftCaseB_of_logConcave : KSLogConcave → BFTCaseB
@isLCSeq_pairSeq : ∀ {α : Type} [inst : PartialOrder α] [inst_1 : Fintype α],
  KSLogConcave → ∀ {x y : α}, Incomp x y → IsLCSeq (pairSeq x y)
@pairSeq_succ_le_add : ∀ {α : Type u_1} [inst : PartialOrder α] [inst_1 : Fintype α] {x y : α},
  Incomp x y → ∀ {i : ℕ}, 1 ≤ i → pairSeq x y (i + 1) ≤ pairSeq x y i + pairSeq x y (i + 2)
@exists_isPacked : ∀ {l : ℕ} {q u : ℝ}, 0 < q → 0 < u → u ≤ 1 → PackLevel l q u → ∃ a b, IsPacked q u a b
@IsPacked.seqHeight_le_of_isLCSeq : ∀ {q u : ℝ} {a' b' : ℕ → ℝ},
  IsPacked q u a' b' →
    ∀ {a b : ℕ → ℝ},
      IsLCSeq a →
        IsLCSeq b →
          ∀ {N : ℕ},
            (∀ (i : ℕ), N ≤ i → a i = 0) →
              (∀ (i : ℕ), N ≤ i → b i = 0) →
                ∑ i ∈ Finset.Ico 1 N, b i = q →
                  b 1 = q * u →
                    ∑ i ∈ Finset.Ico 1 N, a i + ∑ i ∈ Finset.Ico 1 N, b i = 1 →
                      a 1 = b 1 →
                        a 2 + b 2 ≤ a 1 + b 1 →
                          (∀ (i : ℕ), 1 ≤ i → a (i + 1) ≤ a i + a (i + 2)) →
                            seqHeight a' b' ≤ ∑ i ∈ Finset.Ico 1 N, ↑i * a i - ∑ i ∈ Finset.Ico 1 N, ↑i * b i
@one_third_le_of_isLCSeq : ∀ {a b : ℕ → ℝ},
  IsLCSeq a →
    IsLCSeq b →
      ∀ {N : ℕ},
        (∀ (i : ℕ), N ≤ i → b i = 0) →
          a 1 = b 1 →
            0 < b 1 →
              ∑ i ∈ Finset.Ico 1 N, a i + ∑ i ∈ Finset.Ico 1 N, b i = 1 →
                a 2 + b 2 ≤ a 1 + b 1 →
                  ∑ i ∈ Finset.Ico 1 N, ↑i * a i - ∑ i ∈ Finset.Ico 1 N, ↑i * b i ≤ 1 - 3 * b 1 + 2 * b 2 →
                    1 / 3 ≤ ∑ i ∈ Finset.Ico 1 N, b i
def PosetSharedMiddle.Headline : Prop :=
∀ (D : ℕ),
  4 ≤ D →
    ∀ (α : Type) [inst : PartialOrder α] [inst_1 : Fintype α],
      (∃ x y, Incomp x y) → IsThin α D → c0 + 1 / (12 * ↑(F D)) < balance α
def PosetSharedMiddle.KSLogConcave : Prop :=
∀ (β : Type) [inst : PartialOrder β] [inst_1 : Fintype β] (x y : β),
  Incomp x y →
    ∀ (i : ℕ),
      1 ≤ i →
        ((prob fun L => ↑(↑L y) = ↑(↑L x) + i) * prob fun L => ↑(↑L y) = ↑(↑L x) + (i + 2)) ≤
            (prob fun L => ↑(↑L y) = ↑(↑L x) + (i + 1)) ^ 2 ∧
          ((prob fun L => ↑(↑L x) = ↑(↑L y) + i) * prob fun L => ↑(↑L x) = ↑(↑L y) + (i + 2)) ≤
            (prob fun L => ↑(↑L x) = ↑(↑L y) + (i + 1)) ^ 2
def PosetSharedMiddle.KahnLinial : Prop :=
∀ (β : Type) [inst : PartialOrder β] [inst_1 : Fintype β] (x y : β),
  x ≠ y → height x ≤ height y → (prob fun L => L.Before y x) ≤ 1 - Real.exp (-1)
def PosetSharedMiddle.KSPacking : Prop :=
∀ (β : Type) [inst : PartialOrder β] [inst_1 : Fintype β] (x y : β),
  Incomp x y →
    (prob fun L => L.Before y x) ≤ 67 / 242 →
      ∃ a b,
        IsPacked (prob fun L => L.Before y x) ((prob fun L => ↑(↑L x) = ↑(↑L y) + 1) / prob fun L => L.Before y x) a b ∧
          seqHeight a b ≤ height y - height x
def PosetSharedMiddle.BFTCaseB : Prop :=
∀ (β : Type) [inst : PartialOrder β] [inst_1 : Fintype β] (x y z : β),
  IsBFTTriple x y z → CaseB x y z → 1 / 3 ≤ prob fun L => L.Before y x
def PosetSharedMiddle.pairSeq.{u} : {α : Type u} → [PartialOrder α] → [Fintype α] → α → α → ℕ → ℝ :=
fun {α} [PartialOrder α] [Fintype α] x y i => prob fun L => ↑(↑L y) = ↑(↑L x) + i
structure PosetSharedMiddle.IsLCSeq (f : ℕ → ℝ) : Prop
number of parameters: 1
fields:
  PosetSharedMiddle.IsLCSeq.nonneg : ∀ (i : ℕ), 0 ≤ f i
  PosetSharedMiddle.IsLCSeq.logConcave : ∀ (i : ℕ), 1 ≤ i → f i * f (i + 2) ≤ f (i + 1) ^ 2
  PosetSharedMiddle.IsLCSeq.noGap : ∀ (i : ℕ), 1 ≤ i → f i = 0 → f (i + 1) = 0
constructor:
  PosetSharedMiddle.IsLCSeq.mk {f : ℕ → ℝ} (nonneg : ∀ (i : ℕ), 0 ≤ f i)
    (logConcave : ∀ (i : ℕ), 1 ≤ i → f i * f (i + 2) ≤ f (i + 1) ^ 2)
    (noGap : ∀ (i : ℕ), 1 ≤ i → f i = 0 → f (i + 1) = 0) : IsLCSeq f
def PosetSharedMiddle.prob.{u} : {α : Type u} →
  [inst : PartialOrder α] → [inst_1 : Fintype α] → (LinExt α → Prop) → ℝ :=
fun {α} [PartialOrder α] [Fintype α] E => ↑(Nat.card { L // E L }) / ↑(Nat.card (LinExt α))
def PosetSharedMiddle.LinExt.{u} : (α : Type u) → [PartialOrder α] → [Fintype α] → Type u :=
fun α [PartialOrder α] [Fintype α] => { r // StrictMono ⇑r }
```

All 40 declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. The eight definitions printed both here and in §V.5 (`KSLogConcave`, `KahnLinial`, `KSPacking`, `BFTCaseB`, `pairSeq`, `IsLCSeq`, `prob`, `LinExt`) are byte for byte identical in the two outputs; `Headline` is printed here for the first time, and `Statement.lean`, which defines it, is unchanged by this lane.

## VI.6 Source scan (forbidden constructs) and names

```
$ grep -rnw "sorry\|admit\|native_decide" lean/MathProofs/PosetSharedMiddle/
$ grep -rnE "^\s*(axiom|unsafe|@\[implemented_by|@\[extern)" lean/MathProofs/PosetSharedMiddle/
$ grep -rnw "sorry\|admit\|native_decide" lean/MathProofs/PosetPairShuffle.lean
```

No match; each exits 1.

The name check of §V.6 (`gen_names.py` and `Clash.lean`, Appendix P, unchanged) now lists 612 declarations, the 606 of §V.6 and the six new ones: `one_add_pow_le_exp_mul`, `exists_one_add_pow_le_exp_mul`, `IsLCSeq.mul_sub_le_sq`, `sum_le_one_sub_exp_mul`, `kahnLinial_of_logConcave` and `headline_of_logConcave`. Against the oleans of §VI.4 it exits 0 (1.31 s) and prints:

```
ROOT CLASH: DependsOn Statement.lean
checked 612 names
```

The only match is `DependsOn` (`Statement.lean`), as in §V.6. None of the new names is a root-level name.

## VI.7 Independent kernel replay (`leanchecker`)

The command of §I.6 (`MemoryMax=4G`, `timeout 600`), against the oleans of §VI.4, for all 44 modules and a control (log start `2026-12-10T21:58:04Z`, end `21:59:03Z`):

| Module | exit | wall | max RSS |
|---|---|---|---|
| `MathProofs.PosetSharedMiddle.Statement` | 0 | 1.21 s | 1.84 GB |
| `MathProofs.PosetPairShuffle` | 0 | 1.47 s | 3.01 GB |
| `MathProofs.PosetSharedMiddle.Extension` | 0 | 1.27 s | 3.00 GB |
| `MathProofs.PosetSharedMiddle.Imposed` | 0 | 1.25 s | 3.00 GB |
| `MathProofs.PosetSharedMiddle.Chain` | 0 | 1.30 s | 3.01 GB |
| `MathProofs.PosetSharedMiddle.Binomial` | 0 | 1.16 s | 1.89 GB |
| `MathProofs.PosetSharedMiddle.SharedMiddle` | 0 | 1.28 s | 3.01 GB |
| `MathProofs.PosetSharedMiddle.MarkedPath` | 0 | 1.28 s | 3.01 GB |
| `MathProofs.PosetSharedMiddle.FirstVertex` | 0 | 1.27 s | 3.00 GB |
| `MathProofs.PosetSharedMiddle.Margin` | 0 | 1.04 s | 1.90 GB |
| `MathProofs.PosetSharedMiddle.Balance` | 0 | 1.27 s | 3.00 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Expect` | 0 | 1.28 s | 3.01 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Packed` | 0 | 1.22 s | 2.06 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Defs` | 0 | 1.25 s | 3.02 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Swap` | 0 | 1.36 s | 3.01 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Component` | 0 | 1.38 s | 3.03 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseD` | 0 | 1.48 s | 3.13 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Dual` | 0 | 1.27 s | 3.03 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Structure` | 0 | 1.37 s | 3.11 GB |
| `MathProofs.PosetSharedMiddle.ACPP.ChooseTriple` | 0 | 1.37 s | 3.12 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Displacement` | 0 | 1.50 s | 3.13 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Theorem13` | 0 | 1.30 s | 3.12 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseA` | 0 | 1.32 s | 3.03 GB |
| `MathProofs.PosetSharedMiddle.ACPP.PackedMono` | 0 | 1.39 s | 2.43 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseC` | 0 | 1.39 s | 3.13 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseDIneq` | 0 | 2.18 s | 3.13 GB |
| `MathProofs.PosetSharedMiddle.ACPP.ListExt` | 0 | 0.92 s | 1.45 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Fishburn` | 0 | 1.23 s | 1.97 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Positions` | 0 | 1.07 s | 1.96 GB |
| `MathProofs.PosetSharedMiddle.ACPP.LinExtList` | 0 | 1.05 s | 1.84 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CrossProduct` | 0 | 1.28 s | 3.04 GB |
| `MathProofs.PosetSharedMiddle.ACPP.LogConcave` | 0 | 1.02 s | 1.60 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseBIneq` | 0 | 1.24 s | 2.43 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Shift` | 0 | 1.40 s | 3.01 GB |
| `MathProofs.PosetSharedMiddle.ACPP.PairSeq` | 0 | 1.58 s | 3.01 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Promotion` | 0 | 1.38 s | 3.01 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Lemma23` | 0 | 1.42 s | 3.01 GB |
| `MathProofs.PosetSharedMiddle.ACPP.KSSeq` | 0 | 1.27 s | 3.03 GB |
| `MathProofs.PosetSharedMiddle.ACPP.PackingSeq` | 0 | 1.22 s | 2.05 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Packing` | 0 | 1.29 s | 3.12 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseB` | 0 | 1.36 s | 3.12 GB |
| `MathProofs.PosetSharedMiddle.ACPP.KahnLinialSeq` | 0 | 1.12 s | 2.16 GB |
| `MathProofs.PosetSharedMiddle.ACPP.KahnLinial` | 0 | 1.27 s | 3.03 GB |
| `MathProofs.PosetSharedMiddle.Main` | 0 | 1.30 s | 3.13 GB |
| `MathProofs.PosetSharedMiddle.NoSuchModule` | 1 | 0.55 s | 0.13 GB |

All 44 modules exit 0; the largest RSS was 3.13 GB. The control, a module that does not exist, exits 1 with `uncaught exception: Could not find any oleans for: MathProofs.PosetSharedMiddle.NoSuchModule`, so a module that was not checked cannot pass silently.

## VI.8 Negative control and continuous integration

`Neg318f.lean` (Appendix S, SHA-256 `bd4641f9…7c55`) postulates the Kahn–Saks inequality as an axiom, proves it a second time with `sorry`, and derives `Headline` from each with `headline_of_logConcave`. Same command as §VI.5; exit 0 (1.21 s, 3.53 GB). Output:

```
Neg318f.lean:5:8: warning: declaration uses `sorry`
'neg_headline' depends on axioms: [neg_logConcave, propext, Classical.choice, Quot.sound]
'neg_headline_sorry' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
```

So a postulated or `sorry`-proved hypothesis shows up in `#print axioms`, and `headline_of_logConcave` itself uses neither.

**Continuous integration.** The same workflow as §I.8. Every push of this lane passed, on both events.

| Commit | Event | Run | Conclusion | Created → updated (UTC, 2026-12-10) |
|---|---|---|---|---|
| `55a6c7be6` (Part V's last) | push | [48649975636](https://github.com/derekblair/math-proofs/actions/runs/48649975636) | success | 21:19:09 → 21:21:25 |
| `55a6c7be6` | pull_request | [48649987403](https://github.com/derekblair/math-proofs/actions/runs/48649987403) | success | 21:19:13 → 21:21:21 |
| `d42e6c560` (final Lean sources) | push | [48657485386](https://github.com/derekblair/math-proofs/actions/runs/48657485386) | success | 21:59:34 → 22:24:09 |
| `d42e6c560` | pull_request | [48657493447](https://github.com/derekblair/math-proofs/actions/runs/48657493447) | success | 21:59:37 → 22:27:11 |

The log of run 48657485386 (final Lean sources) was downloaded with `gh run view 48657485386 --log` and checked with `logcheck5.py` (Appendix Q, unchanged) against the module list of §VI.4:

- Its build step ends with `Build completed successfully (18614 jobs).`
- It builds exactly the 44 modules of the PR: `MathProofs.PosetPairShuffle` and the 43 `MathProofs.PosetSharedMiddle` modules, the two new ones among them.
- It contains no `declaration uses 'sorry'` and no `error:`.
- On these files it shows only two kinds of line:
  - Lake's repository-wide module-system notice (§I.8), on the 20 modules that import Mathlib directly (the 19 of §V.8 and the new `ACPP/KahnLinialSeq`);
  - the `info:` lines of the two `#print axioms` commands in `PosetPairShuffle.lean` (PR #122), which list `[propext, Classical.choice, Quot.sound]`.

The log of run 48657493447 (pull_request, same commit) gave the same results.

The commit that adds this Part VI changes no Lean file, so its own CI runs are not listed.

## VI.9 The bound for sequences, numerically

Before the Lean proof was written, `kl_chain.py` (Appendix T) checked each step of the bound for sequences (§VI.3) in floating point, on 400,000 random pairs of log-concave sequences without internal zeros (lengths 1–25; the successive log-ratios `log(a_{i+1}/a_i)` are drawn uniformly from `[−2.5, 2.5]` and sorted in decreasing order; `b` is rescaled so that `b₁ = a₁`), of which the 2,459 that satisfy (2.4) and `∑ i b_i ≤ ∑ i a_i` were tested. No step failed, and the largest `B/(A + B)` was 0.5171. On the family `a_i = (1 − ε)^{i−1}` (truncated after `60/ε` terms) and `b_i = (1 + ε)^{i−1}` for `i ≤ K`, maximized over `1 ≤ K ≤ 3/ε + 1` subject to `∑ i b_i ≤ ∑ i a_i`, the ratio `B/(A + B)` was 0.5448, 0.5759, 0.6230 and 0.6266 for `ε = 0.3, 0.1, 0.03, 0.01`, against `1 − e⁻¹ = 0.6321`. So within the hypotheses of the sequence bound the constant `1 − e⁻¹` appears to be approached. This check is evidence only; the proof is §VI.3. Output:

```
tested 2459 violations 0 max B/M 0.5170784858620606 1-1/e = 0.6321205588285577
eps 0.3 best B/M in family 0.54483
eps 0.1 best B/M in family 0.5759
eps 0.03 best B/M in family 0.62297
eps 0.01 best B/M in family 0.62659
```

## VI.10 Paper

`preprints/poset-shared-middle-budget/paper.tex` gains Section 15, "Lemma 2.1 from the Kahn–Saks inequality": Lemma 15.1 (the exponential estimate), Lemma 15.2 (the bound for sequences), Theorem 15.3 (`kahnLinial_of_logConcave`), Corollary 15.4 (`headline_of_logConcave`) and Remark 15.5 (the gap). The abstract, the list of results, "What Lean proves", Remark 14.9 and "What is not claimed" are updated to match: the margin is proved from the Kahn–Saks inequality alone, that inequality is not formalized, and so the margin is not formally proved. The second table of Section 16 gains four rows, for Section 15, and the PDF subject names the Kahn–Linial bound. The source is ASCII. Built in `preprints/poset-shared-middle-budget/` with

```
$ SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --untrusted paper.tex > out.txt 2>&1
```

(Tectonic 0.17.0 with its offline cache, as in §I.12; nothing was downloaded): exit 0, 19 pages (18 before). Its standard output, which lists the warnings of every TeX pass (§V.10), has no line with `warning`. A second build of the same source in a scratch directory, with `--keep-logs`, gave a byte-identical PDF, no `warning` line, and no overfull or underfull box in its `paper.log`. `paper.tex` SHA-256 `01d9e196cbc71b9285165e378a9f7d99050979b3a1211102234c84157788d08e`, `paper.pdf` SHA-256 `051ecd1146c49f619b78fdbd82299ce46b92c08998d424a7d1b5987fae5e74ee`. All 19 pages of the final PDF were rendered with `pdftoppm -r 70` and read: no line runs into the margin, and the new rows of the table on p. 18 fit their columns. Section 15 is on pp. 14–15, and pp. 1, 3 and 16 say that the margin is not formally proved.

## VI.11 The exact remaining gap

`Headline` follows from one statement (`headline_of_logConcave`), stated in `ACPP/Defs.lean` and printed in §VI.5:

- `KSLogConcave` (the Kahn–Saks inequality, [KS84], as [FT93, Thm 2.4] states it): for every finite poset, all incomparable `x, y` and every `i ≥ 1`, `a_i a_{i+2} ≤ a_{i+1}²` and `b_i b_{i+2} ≤ b_{i+1}²`, where `a_i = P[f(y) − f(x) = i]` and `b_i = P[f(x) − f(y) = i]`.

It is a published theorem. [FT93] states it and attributes it to [KS84] ("Kahn and Saks also derive in [7] the following nonlinear inequality"), and [BFT95, §2] says of it: "The proof of (2.6) uses the Alexandrov-Fenchel inequalities for mixed volumes; a highly non-elementary piece of theory" (§V.11). [KS84] was not consulted. The brute-force check of §V.9 found no counterexample on small posets (143,462 instances, in exact integer arithmetic). Mathlib at `56a005855ea1` has none of the tools of that proof. Over its `Mathlib/` sources, `grep -rlni "Aleksandrov\|Alexandrov.Fenchel\|mixedVolume\|mixed volume\|Lorentzian"` finds nothing (exit 1); `grep -rli "Alexandrov"` finds eight files, all under `Mathlib/Topology/`; and `grep -rln "Brunn"` finds only `Analysis/Convex/Intrinsic.lean`, where it is a bibliography entry. So formalizing the Kahn–Saks inequality is the one step left, and a large one; it was not attempted in this tranche.

Compared with §V.11:

- `KahnLinial` is proved from `KSLogConcave` (`kahnLinial_of_logConcave`); it is no longer a hypothesis of the headline.
- The earlier forms remain proved, unchanged: `headline_of_kahnLinial_logConcave` from `KahnLinial` and `KSLogConcave`, `headline_of_kahnLinial_packing_logConcave`, `headline_of_kahnLinial_packing_caseB`, `headline_of_bft` and `headline_of_cited`.
- As formulas, `KSLogConcave` and `KahnLinial ∧ KSLogConcave` are now equivalent, so `headline_of_logConcave` and `headline_of_kahnLinial_logConcave` are equivalent statements. The hypothesis set shrinks from two to one, a strict subset, but the remaining hypothesis is not a weaker proposition. What is strictly smaller is the mathematics that is not kernel-checked: one published theorem, the Kahn–Saks inequality, in place of two. The bound of Kahn and Linial, whose source [KL91] was not consulted and whose general form ACPP takes from [AK25a], is now kernel-checked from it.

## VI.12 Files changed by this lane

- The merge of `master` (§VI.1), which changes no file of this PR.
- `lean/MathProofs/PosetSharedMiddle/ACPP/` (new): `KahnLinialSeq`, `KahnLinial`.
- `lean/MathProofs/PosetSharedMiddle/ACPP/Defs.lean`: docstrings only (the module header, `KahnLinial`, `KSLogConcave`, and the note on the cited results).
- `lean/MathProofs/PosetSharedMiddle/Main.lean`: imports `ACPP/KahnLinial`; adds `headline_of_logConcave`; updates the module docstring.
- `CONTENTS.md`: the #318 entry names `headline_of_logConcave` and the one published theorem left, lists the sequence form of the Kahn–Linial bound among the results proved, and says that the Kahn–Linial bound is proved from the Kahn–Saks inequality.
- `lean/docs/poset-shared-middle-budget.md`, `preprints/poset-shared-middle-budget/paper.tex` and `paper.pdf`, and `VERIFY-318.md` (this Part VI, its row in the verdict history, and the note that Part VI supersedes Part V).

The scratchpad scripts `build.sh`, `fresh-build.sh`, `leanchecker-all.sh` and `audit.sh` are those of Part V with the paths and file names changed; `fresh-build.sh` now also logs the number of uncommitted changes under `lean/`, and `build.sh` drops an unused variable. `gen_order.py` (Appendix U) and `tables6.py`, which builds the tables of §§VI.4 and VI.7 from the logs, are new. The CI logs were checked with `logcheck5.py` (Appendix Q), unchanged.

## Appendix R: `Audit318f.lean` (SHA-256 `6c7686db4d806bd1c28e0f498694fd8735a7922cbe68d023f441a5b5a653d261`)

```lean
import MathProofs.PosetSharedMiddle.Main
open PosetSharedMiddle
#print axioms headline_of_logConcave
#print axioms kahnLinial_of_logConcave
#print axioms sum_le_one_sub_exp_mul
#print axioms exists_one_add_pow_le_exp_mul
#print axioms one_add_pow_le_exp_mul
#print axioms IsLCSeq.mul_sub_le_sq
#print axioms headline_of_kahnLinial_logConcave
#print axioms headline_of_kahnLinial_packing_logConcave
#print axioms ksPacking_of_logConcave
#print axioms bftCaseB_of_logConcave
#print axioms caseB_height_bound
#print axioms one_third_le_of_isLCSeq
#print axioms exists_one_add_pow_lt
#print axioms pow_lt_of_mem_Icc
#print axioms exists_isPacked
#print axioms IsPacked.seqHeight_le
#print axioms IsPacked.seqHeight_le_of_isLCSeq
#print axioms IsLCSeq.sum_mul_le_sq_div
#print axioms IsLCSeq.sum_mul_le
#print axioms IsLCSeq.mul_tail_le
#print axioms IsLCSeq.le_geom
#print axioms sum_mul_ge_of_le_geom
#print axioms isLCSeq_pairSeq
#print axioms pairSeq_succ_le_add
#print axioms prob_promote
#print axioms PromSteps.inj
#print axioms PromSteps.exists_of_lt
#print axioms LinExt.exists_moveRight
#print axioms pairSeq_noGap
#print axioms pairSeq_one_pos
#print axioms pairSeq_two_add_le
#print axioms sum_pairSeq
#print axioms height_sub_eq_sum
#print axioms prob_succ_eq_prob_succ
#print axioms headline_of_kahnLinial_packing_caseB
#print axioms headline_of_bft
#print axioms headline_of_cited
#print axioms bftCaseDIneq
#print axioms bftCrossProduct
#print axioms components
#check @headline_of_logConcave
#check @kahnLinial_of_logConcave
#check @sum_le_one_sub_exp_mul
#check @exists_one_add_pow_le_exp_mul
#check @headline_of_kahnLinial_logConcave
#check @headline_of_kahnLinial_packing_logConcave
#check @ksPacking_of_logConcave
#check @bftCaseB_of_logConcave
#check @isLCSeq_pairSeq
#check @pairSeq_succ_le_add
#check @exists_isPacked
#check @IsPacked.seqHeight_le_of_isLCSeq
#check @one_third_le_of_isLCSeq
#print Headline
#print KSLogConcave
#print KahnLinial
#print KSPacking
#print BFTCaseB
#print pairSeq
#print IsLCSeq
#print prob
#print LinExt
```

## Appendix S: `Neg318f.lean` (SHA-256 `bd4641f9623ab9528a5d4d1f982aeb7d15fee0800abbb6e3a3c6bba161ce7c55`)

```lean
import MathProofs.PosetSharedMiddle.Main
open PosetSharedMiddle
axiom neg_logConcave : KSLogConcave
theorem neg_headline : Headline := headline_of_logConcave neg_logConcave
theorem neg_sorryLogConcave : KSLogConcave := sorry
theorem neg_headline_sorry : Headline := headline_of_logConcave neg_sorryLogConcave
#print axioms neg_headline
#print axioms neg_headline_sorry
#print axioms headline_of_logConcave
```

## Appendix T: `kl_chain.py` (SHA-256 `1e613a5186ad0d680978689e8d0064b2b72feca9c41fce221d9e60d1af5d5eff`)

Run as `python3 -I kl_chain.py` (Python 3, standard library only; seed 7, so the output of §VI.9 is reproducible).

```python
# Sanity check of the discrete derivation KS log-concavity => Kahn-Linial bound.
# Random log-concave a, b (from i=1, no internal zeros, finite support), a1 = b1 > 0,
# a2 + b2 <= a1 + b1, sum i b_i <= sum i a_i.  Check each step and the conclusion.
import random, math
def lc_seq(L, lo=-2.5, hi=2.5):
    inc = sorted((random.uniform(lo, hi) for _ in range(L - 1)), reverse=True)
    v = [0.0]
    for d in inc: v.append(v[-1] + d)
    return [math.exp(x) for x in v]
random.seed(7)
tested = viol = 0; worst = 0.0
for t in range(400000):
    La, Lb = random.randint(1, 25), random.randint(1, 25)
    a = lc_seq(La); b = lc_seq(Lb)
    b = [x * a[0] / b[0] for x in b]          # a1 = b1
    a2 = a[1] if La > 1 else 0.0; b2 = b[1] if Lb > 1 else 0.0
    if a2 + b2 > a[0] + b[0]: continue        # (2.4)
    A, B = sum(a), sum(b); M = A + B
    ma = sum((i + 1) * x for i, x in enumerate(a)); mb = sum((i + 1) * x for i, x in enumerate(b))
    if mb > ma: continue                      # height condition
    tested += 1
    a1 = a[0]; q = 1 + a1 / A; d = q - 1
    ok1 = ma <= A * A / a1 * (1 + 1e-12)                       # (D1)
    ok2 = b2 <= q * b[0] * (1 + 1e-12)                         # (D2)
    ok3 = all(b[i] <= b[0] * q ** i * (1 + 1e-9) for i in range(Lb))   # (D3)
    T = [sum(b[j:]) for j in range(Lb)]                        # T_{j+1}
    ok4 = all(T[j] >= M - A * q ** j - 1e-9 * M for j in range(Lb))     # (D4)
    J0 = math.ceil(1 / d)
    ok5 = J0 * d * M <= A * q ** J0 * (1 + 1e-9)               # (*) at J0
    ok6 = (1 + d) ** J0 <= math.e * J0 * d * (1 + 1e-12)       # final lemma
    okF = B <= (1 - math.exp(-1)) * M * (1 + 1e-12)
    worst = max(worst, B / M)
    if not (ok1 and ok2 and ok3 and ok4 and ok5 and ok6 and okF):
        viol += 1
        if viol < 5: print('VIOLATION', ok1, ok2, ok3, ok4, ok5, ok6, okF, a[:4], b[:4])
print('tested', tested, 'violations', viol, 'max B/M', worst, '1-1/e =', 1 - math.exp(-1))
# extremal family: a geometric ratio 1-eps, b geometric ratio 1+eps truncated
for eps in [0.3, 0.1, 0.03, 0.01]:
    best = 0
    for K in range(1, int(3 / eps) + 2):
        a = [(1 - eps) ** i for i in range(int(60 / eps))]
        b = [(1 + eps) ** i for i in range(K)]
        ma = sum((i + 1) * x for i, x in enumerate(a)); mb = sum((i + 1) * x for i, x in enumerate(b))
        if mb <= ma: best = max(best, sum(b) / (sum(a) + sum(b)))
    print('eps', eps, 'best B/M in family', round(best, 5))
```

## Appendix U: `gen_order.py` (SHA-256 `fb9af11bfc6f5acd248786f35dfea292ef3c5de340b9f892bef8463cc761d107`)

Run as `python3 -I gen_order.py <repo>/lean <Part V's module list> > fresh-order.txt`; its output is Part V's list with `ACPP/KahnLinialSeq` and `ACPP/KahnLinial` inserted before `Main`.

```python
"""Print the MathProofs modules that MathProofs.PosetSharedMiddle.Main imports, transitively
(including Main), as paths relative to lean/, in a dependency order: each module after all
of its MathProofs imports, ties broken by the order of a previous list (argv[2]) and then by
name."""
import os, re, sys
lean = sys.argv[1]
prev = [l.strip() for l in open(sys.argv[2])] if len(sys.argv) > 2 else []
rank = {p: i for i, p in enumerate(prev)}
def path(mod): return mod.replace('.', '/') + '.lean'
def imports(mod):
    src = open(os.path.join(lean, path(mod)), encoding='utf-8').read()
    return [m for m in re.findall(r'^import\s+(\S+)', src, re.M) if m.startswith('MathProofs.')]
closure, todo = set(), ['MathProofs.PosetSharedMiddle.Main']
while todo:
    m = todo.pop()
    if m not in closure:
        closure.add(m); todo.extend(imports(m))
deps = {m: set(imports(m)) for m in closure}
order, done = [], set()
while len(order) < len(closure):
    ready = sorted((m for m in closure if m not in done and deps[m] <= done),
                   key=lambda m: (rank.get(path(m), 10**6), m))
    m = ready[0]; order.append(m); done.add(m)
for m in order: print(path(m))
```

# Part VII: formalization lane `math-formalize7-318` (nibbles), 2026-12-10

- **Brief.** Tranche 7, after Part VI's PARTIAL verdict. In order:
  1. merge current `master` if it has moved, resolving conflicts by union; push; confirm CI green;
  2. discharge `KSLogConcave`, largest faithful increment first, the transcription checked against its source verbatim before proving. If it is infeasible this tranche, deliver the largest proved increment and restate the gap as a strictly smaller explicit hypothesis, PARTIAL. Never weaken `Headline` or the earlier hypotheses;
  3. update the paper to claim exactly what Lean proves, and the `CONTENTS.md` entry.
- **Start.** PR #318 at `739469678` (Part VI's report commit), draft, MERGEABLE. CI was green on both events of `739469678` (runs [48662819537](https://github.com/derekblair/math-proofs/actions/runs/48662819537), push, and [48662829012](https://github.com/derekblair/math-proofs/actions/runs/48662829012), pull_request, both `success`). `origin/master` was `07cd3e281`, already merged (§VI.1); it did not move during the lane (§VII.1).
- **Lane commits.**
  - `9703f7285`: five new modules, `ACPP/ChainVolume`, `ACPP/OrderSlice`, `ACPP/SliceVolume`, `ACPP/AlexandrovFenchel` and `ACPP/KahnSaks`; `Main` imports `ACPP/KahnSaks` and proves `headline_of_alexandrovFenchel`; docstrings of `ACPP/Defs` and `Main` name `AlexandrovFenchelTwoBodies` as the one remaining hypothesis.
  - `a273e816f`: corrects three docstrings that were found wrong when the sources were read again for this report (§VII.2). `volume_orderSlice` holds for distinct `x`, `y`, not only for incomparable ones. `orderSlice_minkowski` cited [vHYZ, §3.1], which does not state it. The slice volume formula is now marked as the form of [vHYZ, Lemma 3.2] used here (cf. [KS84, (2.14)]), in `ACPP/SliceVolume` and `Main`. Comments only; the code is unchanged. The Lean sources are final as of this commit.
  - A last commit adds this Part VII, updates `lean/docs/poset-shared-middle-budget.md` and `CONTENTS.md`, and rebuilds the paper (§VII.10). It makes no Lean change.
- **Toolchain.** Unchanged: Lean 4.35.0, Mathlib `56a005855ea1`. Nothing was installed. Modules were built one at a time under `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0`; the largest RSS recorded was 3.69 GB, in the first fresh build (§VII.4). Free disk was 486 GB at every check, above the brief's floor of 100 GB.

## Verdict: PARTIAL

**Proved in Lean** (namespace `PosetSharedMiddle`), with only the standard axioms:

| Source | Lean | Hypotheses |
|---|---|---|
| The volume of a chain: for a finite `ι` with `m` elements, an injective `p : ι → ℕ` and a measurable `S ⊆ ℝ`, the points of `S^ι` that increase strictly along `p` have volume `vol(S)^m / m!` | `volume_chainSet` | none |
| The slices `S_c = {t ∈ O_P : t_y − t_x = c}` of the order polytope, recorded by their coordinates in `P ∖ {y}` (`S_0` and `S_1` are the `K` and `L` of [vHYZ, Def. 3.1]), are compact and convex; `0 ∈ S_0`, and `S_1` is nonempty if `y ≰ x` | `isCompact_orderSlice`, `convex_orderSlice`, `zero_mem_orderSlice_zero`, `upperIndicator_mem_orderSlice_one` | none |
| `(1 − c) S_0 + c S_1 = S_c` for `0 < c < 1` | `orderSlice_minkowski` | none |
| The volume of the slices, the form of [vHYZ, Lemma 3.2] used here (cf. [KS84, (2.14)]): for `x ≠ y` and `0 < c < 1`, `vol(S_c) = e(P) ∑_{1 ≤ k < n} c^{k−1}/(k−1)! · (1−c)^{n−k}/(n−k)! · P[f(y) − f(x) = k]` | `volume_orderSlice` | none |
| Bernstein coefficients are unique | `bernstein_coeff_eq` | none |
| The Kahn–Saks inequality ([KS84, Thm 2.5], as [FT93, Thm 2.4] states it) | `ksLogConcave_of_alexandrovFenchel : AlexandrovFenchelTwoBodies → KSLogConcave` | Minkowski's theorem on mixed volumes and the Alexandrov–Fenchel inequality, for two convex bodies |
| PR #318's headline | `headline_of_alexandrovFenchel : AlexandrovFenchelTwoBodies → Headline` | the same |

`Headline`, `ACPPParametric`, `CitedInputs`, `ACPPLemma23`, and the hypotheses `KahnLinial`, `KSPacking`, `BFTCaseB`, `BFTCrossProduct` and `KSLogConcave` are unchanged from Part VI. `git diff 739469678 a273e816f -- lean/MathProofs/PosetSharedMiddle/Statement.lean` is empty. With comments and docstrings removed, `ACPP/Defs.lean` is identical at the two commits, and `Main.lean` differs by one import and the two lines of `headline_of_alexandrovFenchel`. The nine definitions printed in both §VI.5 and §VII.5 (`Headline`, `KSLogConcave`, `KahnLinial`, `KSPacking`, `BFTCaseB`, `pairSeq`, `IsLCSeq`, `prob`, `LinExt`) are byte for byte identical in the two outputs. `Headline` is **not** proved: it rests on one explicit hypothesis, `AlexandrovFenchelTwoBodies`, two classical theorems of convex geometry that Mathlib does not have (§VII.11).

Against the brief's list:

- `KSLogConcave`: proved from `AlexandrovFenchelTwoBodies` (`ksLogConcave_of_alexandrovFenchel`), not outright, following the account of the proof of [KS84] in [vHYZ, §3.1]. Everything in that proof except the two cited theorems of convex geometry is kernel-checked: the slices of the order polytope, their Minkowski combinations, their volumes as polynomials in `c` whose coefficients are the probabilities `P[f(y) − f(x) = k]`, and the comparison of coefficients. None of the sources consulted gives a proof of the Kahn–Saks inequality without mixed volumes (§VII.2), and Mathlib has no mixed volumes (§VII.9). So this reduction is the largest faithful increment found.
- The gap. `Headline` now follows from `AlexandrovFenchelTwoBodies` alone (`headline_of_alexandrovFenchel`). As a formula this hypothesis is not weaker than `KSLogConcave`, which it implies; it is a statement about convex bodies in `ℝ^m`, not about posets. What is strictly smaller is the mathematics that is not kernel-checked. Part VI left the Kahn–Saks inequality, whose published proof constructs the slices of the order polytope, computes their volumes and applies mixed-volume theory. Now only the two classical theorems of convex geometry that this proof cites remain, for two bodies (§VII.11).

## VII.1 Merging `master`

At the start of the lane, and again before the pushes of `9703f7285` and `a273e816f`, `git fetch origin master` gave `07cd3e281`, the commit merged in §VI.1 and an ancestor of `739469678`. So there was nothing to merge. Before each push, `git merge-base --is-ancestor` succeeded for `origin/master` and for `origin/brian/poset-shared-middle-budget-20261207` (`739469678`, then `9703f7285`). The pushes `739469678..9703f7285` and `9703f7285..a273e816f` were fast-forwards; the report commit is pushed the same way.

## VII.2 Reading the sources

Six sources were downloaded from arXiv (`https://arxiv.org/pdf/<id>`), each into its own new directory, and read on their `pdftotext -layout` text. Each passage quoted below was checked against that text before the Lean statements were written, and again for this report.

| Key | Source | arXiv | Pages | SHA-256 |
|---|---|---|---|---|
| [CP22] | S. H. Chan, I. Pak, *Introduction to the combinatorial atlas* | 2203.01533v1 | 28 | `0a72f940f33f0812758568fc46361d6f7d1edb54ad43cdf1031caee4ef502921` |
| [SvH22] | Y. Shenfeld, R. van Handel, *The extremals of the Alexandrov–Fenchel inequality for convex polytopes* (Acta Math. 231 (2023)) | 2011.04059v2 | 82 | `8be3ca043814839d54a64d383070d26c4073b76d03a7c44a66004052e4568535` |
| [vHYZ] | R. van Handel, A. Yan, X. Zeng, *The extremals of the Kahn–Saks inequality* | 2309.13434v2 | 30 | `ca6292be63f2552847bf3f493c10ec486a2def59da35ef05a9bb868c11cd0e16` |
| [CP23] | S. H. Chan, I. Pak, *Linear extensions of finite posets* (survey) | 2311.02743v2 | 56 | `8bc8c4a0f4c5bc54d579e95aff3e38e1bb97e904ce16c9d91dec451d897c2f87` |
| [RS25] | J. Ross, H. Süß, *Diagonalizations of denormalized volume polynomials* | 2502.13305v1 | 10 | `453fed2445bf05086ec1b9dfafe5a171d6659d165c8600075d4dff8c1e276ee6` |
| [SvH19] | Y. Shenfeld, R. van Handel, *Mixed volumes and the Bochner method* | 1811.08710v4 | 17 | `26771ca4dc3a15e7ea2dd7f43d9770998e7450507cc65d37f9985d2c1bfcb781` |

- **`AlexandrovFenchelTwoBodies`**, against [CP22, §6.1], pp. 16–17: "Fix n ≥ 1. For two sets A, B ⊂ Rn and constants a, b > 0, denote by aA + bB := {a x + b y : x ∈ A, y ∈ B} the Minkowski sum of these sets." "Theorem 6.1 (Minkowski, see e.g. [BuZ88, §19.1]). For all convex bodies K1, . . . , Kr ⊂ Rn and λ1, . . . , λr > 0, we have: (6.1) Voln(λ1K1 + . . . + λrKr) = Σ_{1 ≤ i1, ..., in ≤ r} V(Ki1, . . . , Kin) λi1 · · · λin, where the functions V(·) are nonnegative and symmetric." "Theorem 6.2 (Alexandrov–Fenchel inequality, see e.g. [BjZ92, §20]). For convex bodies A, B, K1, . . . , Kn−2 ⊂ Rn, we have: (AF) V(A, B, K1, . . . , Kn−2)² ≥ V(A, A, K1, . . . , Kn−2) · V(B, B, K1, . . . , Kn−2)." [CP22] does not define a convex body. [SvH22] does: "convex bodies (that is, nonempty compact convex sets) in Rn" (§1.1), and "A convex body is a nonempty compact convex set in Rn" (§2.1.1).

  `AlexandrovFenchelTwoBodies` (`ACPP/AlexandrovFenchel.lean`, printed in §VII.5) says: for every `n ≥ 1` and all `K, L ⊆ Fin n → ℝ` that are nonempty, compact and convex (`IsConvexBody`), there is `V : ℕ → ℝ` with `volume (a • K + b • L) = ENNReal.ofReal (∑_{i ≤ n} C(n, i) a^{n−i} b^i V i)` for all `a, b > 0`, and `V (i − 1) V (i + 1) ≤ V i ^ 2` for `1 ≤ i` and `i + 1 ≤ n`. The derivation:
  - Theorem 6.1 with `r = 2`, `(K₁, K₂) = (K, L)` and `(λ₁, λ₂) = (a, b)`. By symmetry, `V(K_{i₁}, …, K_{i_n}) = V(K[n − i], L[i]) =: V_i` when exactly `i` of the indices are `2`, and `C(n, i)` tuples have exactly `i` twos. So `Vol_n(aK + bL) = ∑_i C(n, i) a^{n−i} b^i V_i`.
  - Theorem 6.2 with `A = K`, `B = L` and `(K₁, …, K_{n−2}) = (K[n − i − 1], L[i − 1])`, for `1 ≤ i ≤ n − 1`, gives `V_i² ≥ V_{i−1} V_{i+1}` by symmetry.

  The Lean statement asserts these two consequences and nothing else; the nonnegativity of `V` is not assumed. The existential is not a weakening: the volume polynomial determines the `V_i` (`bernstein_coeff_eq`, with `a = 1 − c` and `b = c`), so any `V` with the first property is the sequence of mixed volumes. `Fin n → ℝ` with `volume` is `ℝⁿ` with Lebesgue measure, and `a • K + b • L` is the set `{a x + b y : x ∈ K, y ∈ L}` of [CP22]. The premise `1 ≤ n` is [CP22]'s "Fix n ≥ 1". The case `n = 0` would hold trivially (one point, of volume 1, with `V 0 = 1`). The statement was first written without the premise `1 ≤ n`; adding it before the commit made the hypothesis weaker, and nothing depended on the case `n = 0`. So the hypothesis is not stronger than its sources.
- **The proof of [KS84]**, against [vHYZ, §§1.1, 3.1], pp. 2–3 and 11–12. §1.1: "we fix two distinguished elements x, y ∈ P such that x ≱ y. For any k = 1, . . . , n − 1, we denote by Nk the number of linear extensions f of P so that f (y) − f (x) = k. The fundamental result in this setting, due to Kahn and Saks [13, Theorem 2.5], states that the sequence N1, . . . , Nn−1 is log-concave." ([13] is [KS84].) §3.1: "Definition 3.1. The order polytope of P is defined as OP := {t ∈ [0, 1]P : tz ≤ tz′ whenever z < z′}. Moreover, the polytopes K := {t ∈ OP : ty − tx = 0}, L := {t ∈ OP : ty − tx = 1} will be fixed throughout the paper." Then: "As K ⊂ V and L ⊂ V + ey, every Minkowski combination (1 − λ)K + λL lies in a translate of the (n − 1)-dimensional space V. By a classical fact of Minkowski [16, §5.1], the (n − 1)-dimensional volume then satisfies Vn−1((1 − λ)K + λL) = Σ_{k=1}^{n} C(n−1, k−1) (1 − λ)^{n−k} λ^{k−1} V(K[n − k], L[k − 1]), […] These mixed volumes turn out to compute the linear extension numbers Nk [13, eq. (2.14)]. Lemma 3.2 (Kahn-Saks). Nk = (n − 1)! V(K[n − k], L[k − 1]). With Lemma 3.2 in hand, the Kahn-Saks inequality Nk² ≥ Nk−1 Nk+1 follows immediately from the Alexandrov-Fenchel inequality [16, Theorem 7.3.1]".

  [vHYZ] does not prove Lemma 3.2; it cites [13, eq. (2.14)]. Nor does it state that the Minkowski combination `(1 − λ)K + λL` is the slice `t_y − t_x = λ` of `O_P`. Both facts are proved here (`orderSlice_minkowski`, and `volume_orderSlice` with `bernstein_coeff_eq`; §VII.3). [KS84] itself was not consulted, so these proofs were not compared with its own. This reading found the three docstrings corrected in `a273e816f`: `orderSlice_minkowski` cited [vHYZ, §3.1] for the decomposition, `volume_orderSlice` was attributed to [KS84, (2.14)] and [vHYZ, Lemma 3.2] without saying that it is the volume form of that lemma, and it was stated for incomparable `x`, `y` although the theorem assumes only `x ≠ y`.

  One discrepancy, of normalization only. [vHYZ, §3.1]: "We always equip RP with the standard inner product that makes the coordinate basis orthonormal", and the slices are measured by the `(n − 1)`-dimensional volume of the hyperplanes `t_y − t_x = c`. In that normalization, Lemma 3.2 as printed is off by the constant factor `√2`. Take for `P` two incomparable elements `x, y` (`n = 2`). Then `N_1 = 1`, `K` is the diagonal `t_x = t_y` of the unit square, of length `√2`, and `L` is the point `(0, 1)`; so `V(K[1], L[0]) = √2 ≠ N_1/1!`. In general, the map `s ↦ (s, s_x + c)` from `ℝ^{P∖{y}}` onto the hyperplane multiplies `(n − 1)`-volumes by `√det(I + e_x e_xᵀ) = √2`. [vHYZ, Remark 3.3] reduces to one space by translating `L` by `(e_y − e_x)/2` into `V`, which does not change volumes. Lean measures the slices by Lebesgue measure in the coordinates `P ∖ {y}`, where the identity holds exactly (`volume_orderSlice`; `V_j = e(P) a_{j+1}/(n − 1)!` in `pairSeq_mul_le_sq`). A constant factor does not affect log-concavity, so the conclusion is the same.
- **`KSLogConcave`**, the statement proved, is the transcription of [FT93, Thm 2.4] of §§V.2 and VI.2, unchanged (§VII.5 prints it byte for byte as §VI.5). [vHYZ, Theorem 1.1] states the inequality for `x ≱ y` and `k = 2, …, n − 2`. For incomparable `x, y` and these `k`, it is the inequality of `KSLogConcave` with `i = k − 1`. The other cases of `KSLogConcave`, with `i + 2 ≥ n`, hold trivially, because then `a_{i+2} = 0`.
- **Whether a proof without mixed volumes is known.** Four of the sources speak to this:
  - [CP22, §7.2]: "the Kahn–Saks inequality in [KS84] is the closest to Stanley's inequality, and yet does not have a combinatorial atlas proof";
  - [vHYZ, §1]: "no other method appears as of yet to be able to recover the Kahn-Saks inequality [5, §7.2]";
  - [CP23, §9.2]: "Theorem 9.3 (Kahn–Saks inequality [KS84, Thm 2.5]). […] The theorem is proved using the Alexandrov–Fenchel inequality again (see §14.6)";
  - [RS25, Cor. 4.4] derives it from the Khovanskii–Teissier inequality for the coefficients of a denormalized volume polynomial (Thm 4.2, Cor. 4.3).

  None of them gives a proof without mixed volumes. [CP22, §6] proves the Alexandrov–Fenchel inequality for polytopes and extends it to convex bodies by approximation; "the heart of the argument follows the proof in [SvH19, Thm 5.2]". It does not prove Minkowski's theorem: "We will not prove Minkowski's theorem which is elementary and well presented in a number of textbooks".

The new hypothesis is not stronger than its sources, so `ksLogConcave_of_alexandrovFenchel` and `headline_of_alexandrovFenchel` are not vacuous for that reason.

## VII.3 Proof architecture

`lean/docs/poset-shared-middle-budget.md` has the module table. The five new modules, all in `lean/MathProofs/PosetSharedMiddle/ACPP/`, are:

- `ChainVolume` (imports Mathlib only):
  - `lowerCount` and `lowerCountEquiv`, the ranks of an injective function;
  - `volume_eq_add_eq_zero` (`{v | v i = v j + c}` is null for `i ≠ j`, as an affine subspace of positive codimension, by `Measure.addHaar_affineSubspace`) and `volume_not_injective`;
  - `chainSet p S` and `volume_chainSet`;
  - `measurePreserving_shear` (`s ↦ s − D(s i₀)` with `D(c) i₀ = 0`, through `MeasurableEquiv.piEquivPiSubtypeProd` and `MeasurePreserving.skew_product`) and `volume_subtype_prod` (two complementary blocks of coordinates).
- `OrderSlice` (imports Mathlib only):
  - `orderPolytope`, `sliceExt` (`s ↦ s^c`) and `orderSlice`;
  - compactness, convexity, and the points `0 ∈ S_0` and `upperIndicator y ∈ S_1`;
  - `windowPart`, the function `φ` below, and `orderSlice_minkowski`.
- `SliceVolume` (imports `ChainVolume`, `OrderSlice` and `PairSeq`):
  - the cells `sliceCell`, their disjointness, and their covering of `S_c` up to a null set (`orderSlice_subset_union`, `volume_sliceExt_not_injective`, `volume_orderSlice_eq_sum`);
  - the shift `cellShift`, the image `cellImage`, `sliceCell_eq_preimage`, and `card_between`;
  - `volume_sliceCell`, `sliceCell_eq_empty` and `volume_orderSlice`.
- `AlexandrovFenchel` (imports Mathlib only): `IsConvexBody` and `AlexandrovFenchelTwoBodies`. Also `image_smul_add_smul` and `AlexandrovFenchelTwoBodies.of_fintype`, the transfer to `ι → ℝ` along `LinearEquiv.funCongrLeft` and `MeasurableEquiv.piCongrLeft`, which preserves volume (`volume_measurePreserving_piCongrLeft`).
- `KahnSaks` (imports `AlexandrovFenchel`, `SliceVolume`, `Defs` and Mathlib's `Polynomial.Roots`): `bernstein_coeff_eq`, `slice_sum_eq_bernstein`, `pairSeq_mul_le_sq` and `ksLogConcave_of_alexandrovFenchel`.

`Main` imports `ACPP/KahnSaks` and adds `headline_of_alexandrovFenchel hAF := headline_of_logConcave (ksLogConcave_of_alexandrovFenchel hAF)`. The earlier theorems of `Main` are kept unchanged. `lean/Mathproofs.lean`, the lakefile, the toolchain, the manifest and the workflow are unchanged; the lakefile builds every submodule of `MathProofs`, so it picks up the new modules. The slices are projected to the coordinates `P ∖ {y}`, not kept in their hyperplanes, so that they live in a product space with its Lebesgue measure. No measure on affine subspaces is needed.

The proofs (Section 16 of the paper has them in full):

- **Slices** (`orderSlice_minkowski`). The extension `(c, s) ↦ s^c` is affine (`sliceExt_add`), so `(1 − c) S_0 + c S_1 ⊆ S_c` by the convexity of `O_P`. Conversely, let `t = s^c` and `φ(r) = max(0, min(r − t_x, c))`. Then `t = (t − φ∘t) + φ∘t`, where `(t − φ∘t)/(1 − c)` lies in `O_P` with `t_y − t_x = 0` and `(φ∘t)/c` lies in `O_P` with `t_y − t_x = 1`. Both `φ` and `r ↦ r − φ(r)` are non-decreasing (`windowPart_mono`, `sub_windowPart_mono`), with values in `[0, c]` and `[0, 1 − c]` (`windowPart_mem`, `sub_windowPart_mem`).
- **Chains** (`volume_chainSet`). The `m!` sets of points that increase along a bijection `ι → Fin m` have equal volumes (permuting coordinates preserves volume, `volume_chainSet_equiv_eq`). They are disjoint and cover `S^ι` up to the null set where two coordinates agree (`sum_volume_chainSet`). The set for `p` is the set for the bijection that ranks `p` (`val_eq_lowerCount`).
- **Slice volume** (`volume_orderSlice`). Up to a null set, `S_c` is the disjoint union of the cells of the linear extensions `L`; the cell of `L` is empty if `y` precedes `x`. Let `L(y) − L(x) = k ≥ 1`, and let `D(γ)` be `γ` on the `k − 1` elements between `x` and `y` in `L`, `c` on the elements after `y`, and `0` elsewhere (`cellShift`). The shear `s ↦ s − D(s_x)` maps the cell onto a product of two chains (`sliceCell_eq_preimage`). The first, of the `k − 1` elements between `x` and `y`, takes values in `(0, c)`. The second, of the other `n − k` elements of `P ∖ {y}`, takes values in `[0, 1 − c]`. So the cell has volume `sliceCoeff n k c = c^{k−1}/(k−1)! · (1−c)^{n−k}/(n−k)!`. Summing over `L` gives `e(P) ∑_k sliceCoeff n k c · a_k` (`sum_mul_ind_pairSeq`, Part V).
- **Kahn–Saks from Alexandrov–Fenchel** (`pairSeq_mul_le_sq`). If `i + 2 ≥ n`, then `a_{i+2} = 0`. Otherwise `m = n − 1 ≥ i + 2`, and `AlexandrovFenchelTwoBodies`, transferred to `ℝ^{P∖{y}}`, gives `V` for the convex bodies `S_0` and `S_1`.
  1. For `0 < c < 1`, `volume ((1 − c) • S_0 + c • S_1) = volume S_c`, and both sides are `ENNReal.ofReal` of real sums.
  2. The right-hand sum is positive, since `a_1 > 0` (`pairSeq_one_pos`), so the two real sums are equal.
  3. `slice_sum_eq_bernstein` writes the right-hand sum in the Bernstein basis, with coefficients `e(P) a_{j+1}/m!`, and `bernstein_coeff_eq` identifies them with the `V_j`. With `N_k = e(P) a_k`, this is [vHYZ, Lemma 3.2] in these coordinates.
  4. The inequality `V_{i−1} V_{i+1} ≤ V_i²`, divided by `(e(P)/m!)² > 0`, is `a_i a_{i+2} ≤ a_{i+1}²`.

  The inequality for `b` is the one for the pair `(y, x)` (`Incomp.symm`).

## VII.4 Fresh build (final sources, empty output directory, warnings as errors)

The module list is the closure of `MathProofs.PosetSharedMiddle.Main` under its `MathProofs` imports, in dependency order, computed from the sources by `gen_order.py` (Appendix U, unchanged): Part VI's 44 modules and the five new ones, inserted before `Main`. Every module was compiled with `lean -DwarningAsError=true -R . -o … -i …`, one at a time, into a new empty directory, on the sources of `a273e816f` (log start `2026-12-11T00:12:24Z`, end `00:13:48Z`, 49 oleans). The `LEAN_PATH` holds the toolchain, Mathlib and its dependencies, and this directory; no other directory on it contains `MathProofs` oleans.

| Module | exit | wall | max RSS | source SHA-256 (prefix) |
|---|---|---|---|---|
| `PosetSharedMiddle/Statement` | 0 | 1.04 s | 2.17 GB | `95ef323ddb1c4031` |
| `MathProofs/PosetPairShuffle` | 0 | 1.67 s | 3.47 GB | `00b4895d1f46c3ff` |
| `PosetSharedMiddle/Extension` | 0 | 1.28 s | 3.42 GB | `6aaeafaba8286c13` |
| `PosetSharedMiddle/Imposed` | 0 | 1.34 s | 3.42 GB | `cbda6f0724a27dbb` |
| `PosetSharedMiddle/Chain` | 0 | 1.74 s | 3.44 GB | `85f9ab35613e2537` |
| `PosetSharedMiddle/Binomial` | 0 | 1.27 s | 2.26 GB | `98e46d8e4a20641b` |
| `PosetSharedMiddle/SharedMiddle` | 0 | 1.24 s | 3.41 GB | `bf455cee747e1ace` |
| `PosetSharedMiddle/MarkedPath` | 0 | 1.31 s | 3.44 GB | `cbd24ec039422490` |
| `PosetSharedMiddle/FirstVertex` | 0 | 1.19 s | 3.42 GB | `805184897e068ea1` |
| `PosetSharedMiddle/Margin` | 0 | 0.99 s | 2.26 GB | `142e6d9d1300d0d0` |
| `PosetSharedMiddle/Balance` | 0 | 1.24 s | 3.42 GB | `c37db6d06b264720` |
| `PosetSharedMiddle/ACPP/Expect` | 0 | 1.37 s | 3.46 GB | `352335474b90415b` |
| `PosetSharedMiddle/ACPP/Packed` | 0 | 4.54 s | 2.48 GB | `5698f96a9cfbf636` |
| `PosetSharedMiddle/ACPP/Defs` | 0 | 1.31 s | 3.45 GB | `e3e2a347cee93920` |
| `PosetSharedMiddle/ACPP/Swap` | 0 | 1.53 s | 3.46 GB | `91ab1980747bd741` |
| `PosetSharedMiddle/ACPP/Component` | 0 | 1.45 s | 3.48 GB | `415ba7c1ef187eb4` |
| `PosetSharedMiddle/ACPP/CaseD` | 0 | 3.59 s | 3.65 GB | `acccbef50f230734` |
| `PosetSharedMiddle/ACPP/Dual` | 0 | 1.31 s | 3.46 GB | `77c58f96f790df77` |
| `PosetSharedMiddle/ACPP/Structure` | 0 | 1.55 s | 3.60 GB | `c3cd5f3d62fc2d27` |
| `PosetSharedMiddle/ACPP/ChooseTriple` | 0 | 2.15 s | 3.57 GB | `9f7e232b4117ff5b` |
| `PosetSharedMiddle/ACPP/Displacement` | 0 | 2.53 s | 3.66 GB | `068807fd3d6bb45b` |
| `PosetSharedMiddle/ACPP/Theorem13` | 0 | 1.37 s | 3.57 GB | `2709f0fcdaee4019` |
| `PosetSharedMiddle/ACPP/CaseA` | 0 | 1.55 s | 3.46 GB | `3d56f2723700bdfa` |
| `PosetSharedMiddle/ACPP/PackedMono` | 0 | 3.42 s | 2.98 GB | `f17ce9447b202c70` |
| `PosetSharedMiddle/ACPP/CaseC` | 0 | 2.56 s | 3.62 GB | `314888e10879bc36` |
| `PosetSharedMiddle/ACPP/CaseDIneq` | 0 | 3.92 s | 3.67 GB | `b6269e0281fda5fa` |
| `PosetSharedMiddle/ACPP/ListExt` | 0 | 0.87 s | 1.78 GB | `06c88e37df7ede77` |
| `PosetSharedMiddle/ACPP/Fishburn` | 0 | 1.95 s | 2.35 GB | `9c65ab0077009109` |
| `PosetSharedMiddle/ACPP/Positions` | 0 | 1.13 s | 2.34 GB | `248fa533df60cca1` |
| `PosetSharedMiddle/ACPP/LinExtList` | 0 | 0.97 s | 2.18 GB | `2400d6f33bad58d5` |
| `PosetSharedMiddle/ACPP/CrossProduct` | 0 | 1.49 s | 3.47 GB | `c6d348ca9a7ac7eb` |
| `PosetSharedMiddle/ACPP/LogConcave` | 0 | 1.11 s | 1.97 GB | `d8ea3be2df12632c` |
| `PosetSharedMiddle/ACPP/CaseBIneq` | 0 | 3.65 s | 2.87 GB | `4381f80fb941db32` |
| `PosetSharedMiddle/ACPP/Shift` | 0 | 1.45 s | 3.43 GB | `23112cc0f6eb5ef9` |
| `PosetSharedMiddle/ACPP/PairSeq` | 0 | 1.71 s | 3.47 GB | `f4e5cbe67acf1004` |
| `PosetSharedMiddle/ACPP/Promotion` | 0 | 1.33 s | 3.44 GB | `8fdf30b86f12cfb1` |
| `PosetSharedMiddle/ACPP/Lemma23` | 0 | 1.56 s | 3.46 GB | `708459c9a9433748` |
| `PosetSharedMiddle/ACPP/KSSeq` | 0 | 1.02 s | 3.43 GB | `3c654bac734992f8` |
| `PosetSharedMiddle/ACPP/PackingSeq` | 0 | 2.41 s | 2.46 GB | `8acf8ac29c0d5aaa` |
| `PosetSharedMiddle/ACPP/Packing` | 0 | 1.32 s | 3.54 GB | `045213baea7792a3` |
| `PosetSharedMiddle/ACPP/CaseB` | 0 | 1.79 s | 3.55 GB | `b0b85bf3181119c8` |
| `PosetSharedMiddle/ACPP/KahnLinialSeq` | 0 | 1.25 s | 2.54 GB | `82702931caa95c54` |
| `PosetSharedMiddle/ACPP/KahnLinial` | 0 | 1.23 s | 3.44 GB | `fbb242d80eda8a97` |
| `PosetSharedMiddle/ACPP/AlexandrovFenchel` | 0 | 1.19 s | 2.99 GB | `7203e10ac06966d9` |
| `PosetSharedMiddle/ACPP/ChainVolume` | 0 | 1.41 s | 3.03 GB | `c9c8c4677690bae1` |
| `PosetSharedMiddle/ACPP/OrderSlice` | 0 | 1.10 s | 2.27 GB | `f51d71a758b133cd` |
| `PosetSharedMiddle/ACPP/SliceVolume` | 0 | 1.97 s | 3.61 GB | `cf7867ab3fe8cffb` |
| `PosetSharedMiddle/ACPP/KahnSaks` | 0 | 1.77 s | 3.59 GB | `93cdfac9da79bbf1` |
| `PosetSharedMiddle/Main` | 0 | 1.25 s | 3.66 GB | `7382ce4830a0184c` |

All 49 sources are byte-identical to the blobs of `a273e816f` (`tables7.py` compares each file with `git show a273e816f:lean/<path>`). The log records `HEAD` = `a273e816f` and one uncommitted change under `lean/`: the documentation file `lean/docs/poset-shared-middle-budget.md` of the report commit, which is not compiled. The 42 modules that this lane did not change have the same hashes as in §VI.4. `Defs` and `Main` changed as described in §VII.3, and the five modules `AlexandrovFenchel`, `ChainVolume`, `OrderSlice`, `SliceVolume` and `KahnSaks` are new. The per-module logs contain no warning or error. Their only output is that of the two `#print axioms` commands in `PosetPairShuffle.lean` (PR #122), which list `[propext, Classical.choice, Quot.sound]`.

The same checks were first run on `9703f7285`: this fresh build (log start `2026-12-10T23:50:02Z`, end `23:51:26Z`), the audit of §VII.5, the name check of §VII.6, the kernel replay of §VII.7 and the negative control of §VII.8. They gave the same results: 49 modules built and replayed with exit 0, and the same audit, control and name-check output, byte for byte. `a273e816f` changes only comments, in `OrderSlice`, `SliceVolume` and `Main`. The checks were repeated on it, and the tables and outputs in this Part are from that run.

## VII.5 Axiom audit

The driver `Audit318g.lean` (Appendix V, SHA-256 `d332fb2a…c0ba`) imports `MathProofs.PosetSharedMiddle.Main`. It prints:

- the axioms of 30 declarations of this lane and of the 40 of `Audit318f.lean` (Appendix R);
- the types of seven new theorems and of the 13 of Appendix R;
- the definitions of the new hypothesis and of the objects it is applied to, and the nine definitions of Appendix R.

`#print axioms` follows dependencies transitively, so the line for `headline_of_alexandrovFenchel` covers every lemma that it uses. It was run against the oleans of §VII.4:

```
$ systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 \
    env LEAN_PATH=<toolchain lib>:<Mathlib and its dependencies>:<oleans of §VII.4> lean Audit318g.lean
```

Exit 0 (1.40 s, 3.64 GB). Output:

```
'PosetSharedMiddle.headline_of_alexandrovFenchel' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.ksLogConcave_of_alexandrovFenchel' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pairSeq_mul_le_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.slice_sum_eq_bernstein' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bernstein_coeff_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.AlexandrovFenchelTwoBodies.of_fintype' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.image_smul_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_orderSlice' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_orderSlice_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_sliceCell' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.sliceCell_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.sliceCell_eq_preimage' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.card_between' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.card_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_sliceExt_not_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.orderSlice_subset_union' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.sliceCell_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.orderSlice_minkowski' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.isCompact_orderSlice' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.convex_orderSlice' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.zero_mem_orderSlice_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.upperIndicator_mem_orderSlice_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_chainSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.sum_volume_chainSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_chainSet_equiv_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_not_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_eq_add_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.measurePreserving_shear' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_subtype_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.val_eq_lowerCount' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.kahnLinial_of_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.sum_le_one_sub_exp_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.exists_one_add_pow_le_exp_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.one_add_pow_le_exp_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsLCSeq.mul_sub_le_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_kahnLinial_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_kahnLinial_packing_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.ksPacking_of_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftCaseB_of_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.caseB_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.one_third_le_of_isLCSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.exists_one_add_pow_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pow_lt_of_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.exists_isPacked' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsPacked.seqHeight_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsPacked.seqHeight_le_of_isLCSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsLCSeq.sum_mul_le_sq_div' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsLCSeq.sum_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsLCSeq.mul_tail_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsLCSeq.le_geom' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.sum_mul_ge_of_le_geom' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.isLCSeq_pairSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pairSeq_succ_le_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.prob_promote' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.PromSteps.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.PromSteps.exists_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.LinExt.exists_moveRight' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pairSeq_noGap' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pairSeq_one_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pairSeq_two_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.sum_pairSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.height_sub_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.prob_succ_eq_prob_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_kahnLinial_packing_caseB' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_bft' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_cited' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftCaseDIneq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftCrossProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.components' depends on axioms: [propext, Classical.choice, Quot.sound]
headline_of_alexandrovFenchel : AlexandrovFenchelTwoBodies → Headline
ksLogConcave_of_alexandrovFenchel : AlexandrovFenchelTwoBodies → KSLogConcave
AlexandrovFenchelTwoBodies.of_fintype : AlexandrovFenchelTwoBodies →
  ∀ {ι : Type u_1} [inst : Fintype ι],
    1 ≤ Fintype.card ι →
      ∀ {K L : Set (ι → ℝ)},
        IsConvexBody K →
          IsConvexBody L →
            ∃ V,
              (∀ (a b : ℝ),
                  0 < a →
                    0 < b →
                      MeasureTheory.volume (a • K + b • L) =
                        ENNReal.ofReal
                          (∑ i ∈ Finset.range (Fintype.card ι + 1),
                            ↑((Fintype.card ι).choose i) * a ^ (Fintype.card ι - i) * b ^ i * V i)) ∧
                ∀ (i : ℕ), 1 ≤ i → i + 1 ≤ Fintype.card ι → V (i - 1) * V (i + 1) ≤ V i ^ 2
@bernstein_coeff_eq : ∀ {m : ℕ} {V W : ℕ → ℝ},
  (∀ c ∈ Set.Ioo 0 1,
      ∑ j ∈ Finset.range (m + 1), ↑(m.choose j) * (1 - c) ^ (m - j) * c ^ j * V j =
        ∑ j ∈ Finset.range (m + 1), ↑(m.choose j) * (1 - c) ^ (m - j) * c ^ j * W j) →
    ∀ j ≤ m, V j = W j
@volume_orderSlice : ∀ {β : Type u_1} [inst : PartialOrder β] [inst_1 : Fintype β] [inst_2 : DecidableEq β] {x y : β}
  (hxy : x ≠ y) {c : ℝ},
  0 < c →
    c < 1 →
      MeasureTheory.volume (orderSlice hxy c) =
        ENNReal.ofReal
          (↑(Nat.card (LinExt β)) *
            ∑ k ∈ Finset.Ico 1 (Fintype.card β), sliceCoeff (Fintype.card β) k c * pairSeq x y k)
@orderSlice_minkowski : ∀ {β : Type u_1} [inst : PartialOrder β] [inst_1 : DecidableEq β] {x y : β} (hxy : x ≠ y)
  {c : ℝ}, 0 < c → c < 1 → (1 - c) • orderSlice hxy 0 + c • orderSlice hxy 1 = orderSlice hxy c
@volume_chainSet : ∀ {ι : Type u_1} [inst : Fintype ι] {p : ι → ℕ},
  Function.Injective p →
    ∀ {S : Set ℝ},
      MeasurableSet S →
        MeasureTheory.volume (chainSet p S) = MeasureTheory.volume S ^ Fintype.card ι / ↑(Fintype.card ι).factorial
headline_of_logConcave : KSLogConcave → Headline
kahnLinial_of_logConcave : KSLogConcave → KahnLinial
@sum_le_one_sub_exp_mul : ∀ {a b : ℕ → ℝ},
  IsLCSeq a →
    IsLCSeq b →
      ∀ {N : ℕ},
        (∀ (i : ℕ), N ≤ i → a i = 0) →
          a 1 = b 1 →
            0 < a 1 →
              a 2 + b 2 ≤ a 1 + b 1 →
                ∑ i ∈ Finset.Ico 1 N, ↑i * b i ≤ ∑ i ∈ Finset.Ico 1 N, ↑i * a i →
                  ∑ i ∈ Finset.Ico 1 N, b i ≤
                    (1 - Real.exp (-1)) * (∑ i ∈ Finset.Ico 1 N, a i + ∑ i ∈ Finset.Ico 1 N, b i)
@exists_one_add_pow_le_exp_mul : ∀ {d : ℝ}, 0 < d → ∃ J, 0 < ↑J * d ∧ (1 + d) ^ J ≤ Real.exp 1 * (↑J * d)
headline_of_kahnLinial_logConcave : KahnLinial → KSLogConcave → Headline
headline_of_kahnLinial_packing_logConcave : KahnLinial → KSPacking → KSLogConcave → Headline
ksPacking_of_logConcave : KSLogConcave → KSPacking
bftCaseB_of_logConcave : KSLogConcave → BFTCaseB
@isLCSeq_pairSeq : ∀ {α : Type} [inst : PartialOrder α] [inst_1 : Fintype α],
  KSLogConcave → ∀ {x y : α}, Incomp x y → IsLCSeq (pairSeq x y)
@pairSeq_succ_le_add : ∀ {α : Type u_1} [inst : PartialOrder α] [inst_1 : Fintype α] {x y : α},
  Incomp x y → ∀ {i : ℕ}, 1 ≤ i → pairSeq x y (i + 1) ≤ pairSeq x y i + pairSeq x y (i + 2)
@exists_isPacked : ∀ {l : ℕ} {q u : ℝ}, 0 < q → 0 < u → u ≤ 1 → PackLevel l q u → ∃ a b, IsPacked q u a b
@IsPacked.seqHeight_le_of_isLCSeq : ∀ {q u : ℝ} {a' b' : ℕ → ℝ},
  IsPacked q u a' b' →
    ∀ {a b : ℕ → ℝ},
      IsLCSeq a →
        IsLCSeq b →
          ∀ {N : ℕ},
            (∀ (i : ℕ), N ≤ i → a i = 0) →
              (∀ (i : ℕ), N ≤ i → b i = 0) →
                ∑ i ∈ Finset.Ico 1 N, b i = q →
                  b 1 = q * u →
                    ∑ i ∈ Finset.Ico 1 N, a i + ∑ i ∈ Finset.Ico 1 N, b i = 1 →
                      a 1 = b 1 →
                        a 2 + b 2 ≤ a 1 + b 1 →
                          (∀ (i : ℕ), 1 ≤ i → a (i + 1) ≤ a i + a (i + 2)) →
                            seqHeight a' b' ≤ ∑ i ∈ Finset.Ico 1 N, ↑i * a i - ∑ i ∈ Finset.Ico 1 N, ↑i * b i
@one_third_le_of_isLCSeq : ∀ {a b : ℕ → ℝ},
  IsLCSeq a →
    IsLCSeq b →
      ∀ {N : ℕ},
        (∀ (i : ℕ), N ≤ i → b i = 0) →
          a 1 = b 1 →
            0 < b 1 →
              ∑ i ∈ Finset.Ico 1 N, a i + ∑ i ∈ Finset.Ico 1 N, b i = 1 →
                a 2 + b 2 ≤ a 1 + b 1 →
                  ∑ i ∈ Finset.Ico 1 N, ↑i * a i - ∑ i ∈ Finset.Ico 1 N, ↑i * b i ≤ 1 - 3 * b 1 + 2 * b 2 →
                    1 / 3 ≤ ∑ i ∈ Finset.Ico 1 N, b i
def PosetSharedMiddle.IsConvexBody.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [Module ℝ E] → [TopologicalSpace E] → Set E → Prop :=
fun {E} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] K => K.Nonempty ∧ IsCompact K ∧ Convex ℝ K
def PosetSharedMiddle.AlexandrovFenchelTwoBodies : Prop :=
∀ (n : ℕ),
  1 ≤ n →
    ∀ (K L : Set (Fin n → ℝ)),
      IsConvexBody K →
        IsConvexBody L →
          ∃ V,
            (∀ (a b : ℝ),
                0 < a →
                  0 < b →
                    MeasureTheory.volume (a • K + b • L) =
                      ENNReal.ofReal (∑ i ∈ Finset.range (n + 1), ↑(n.choose i) * a ^ (n - i) * b ^ i * V i)) ∧
              ∀ (i : ℕ), 1 ≤ i → i + 1 ≤ n → V (i - 1) * V (i + 1) ≤ V i ^ 2
def PosetSharedMiddle.orderPolytope.{u_1} : (β : Type u_1) → [PartialOrder β] → Set (β → ℝ) :=
fun β [PartialOrder β] => {t | (∀ (z w : β), z < w → t z ≤ t w) ∧ ∀ (z : β), t z ∈ Set.Icc 0 1}
def PosetSharedMiddle.orderSlice.{u_1} : {β : Type u_1} →
  [PartialOrder β] → [DecidableEq β] → {x y : β} → x ≠ y → ℝ → Set ({ z // z ≠ y } → ℝ) :=
fun {β} [PartialOrder β] [DecidableEq β] {x y} hxy c => {s | sliceExt hxy c s ∈ orderPolytope β}
def PosetSharedMiddle.sliceExt.{u_1} : {β : Type u_1} →
  [DecidableEq β] → {x y : β} → x ≠ y → ℝ → ({ z // z ≠ y } → ℝ) → β → ℝ :=
fun {β} [DecidableEq β] {x y} hxy c s z => if h : z = y then s ⟨x, hxy⟩ + c else s ⟨z, h⟩
def PosetSharedMiddle.Headline : Prop :=
∀ (D : ℕ),
  4 ≤ D →
    ∀ (α : Type) [inst : PartialOrder α] [inst_1 : Fintype α],
      (∃ x y, Incomp x y) → IsThin α D → c0 + 1 / (12 * ↑(F D)) < balance α
def PosetSharedMiddle.KSLogConcave : Prop :=
∀ (β : Type) [inst : PartialOrder β] [inst_1 : Fintype β] (x y : β),
  Incomp x y →
    ∀ (i : ℕ),
      1 ≤ i →
        ((prob fun L => ↑(↑L y) = ↑(↑L x) + i) * prob fun L => ↑(↑L y) = ↑(↑L x) + (i + 2)) ≤
            (prob fun L => ↑(↑L y) = ↑(↑L x) + (i + 1)) ^ 2 ∧
          ((prob fun L => ↑(↑L x) = ↑(↑L y) + i) * prob fun L => ↑(↑L x) = ↑(↑L y) + (i + 2)) ≤
            (prob fun L => ↑(↑L x) = ↑(↑L y) + (i + 1)) ^ 2
def PosetSharedMiddle.KahnLinial : Prop :=
∀ (β : Type) [inst : PartialOrder β] [inst_1 : Fintype β] (x y : β),
  x ≠ y → height x ≤ height y → (prob fun L => L.Before y x) ≤ 1 - Real.exp (-1)
def PosetSharedMiddle.KSPacking : Prop :=
∀ (β : Type) [inst : PartialOrder β] [inst_1 : Fintype β] (x y : β),
  Incomp x y →
    (prob fun L => L.Before y x) ≤ 67 / 242 →
      ∃ a b,
        IsPacked (prob fun L => L.Before y x) ((prob fun L => ↑(↑L x) = ↑(↑L y) + 1) / prob fun L => L.Before y x) a b ∧
          seqHeight a b ≤ height y - height x
def PosetSharedMiddle.BFTCaseB : Prop :=
∀ (β : Type) [inst : PartialOrder β] [inst_1 : Fintype β] (x y z : β),
  IsBFTTriple x y z → CaseB x y z → 1 / 3 ≤ prob fun L => L.Before y x
def PosetSharedMiddle.pairSeq.{u} : {α : Type u} → [PartialOrder α] → [Fintype α] → α → α → ℕ → ℝ :=
fun {α} [PartialOrder α] [Fintype α] x y i => prob fun L => ↑(↑L y) = ↑(↑L x) + i
structure PosetSharedMiddle.IsLCSeq (f : ℕ → ℝ) : Prop
number of parameters: 1
fields:
  PosetSharedMiddle.IsLCSeq.nonneg : ∀ (i : ℕ), 0 ≤ f i
  PosetSharedMiddle.IsLCSeq.logConcave : ∀ (i : ℕ), 1 ≤ i → f i * f (i + 2) ≤ f (i + 1) ^ 2
  PosetSharedMiddle.IsLCSeq.noGap : ∀ (i : ℕ), 1 ≤ i → f i = 0 → f (i + 1) = 0
constructor:
  PosetSharedMiddle.IsLCSeq.mk {f : ℕ → ℝ} (nonneg : ∀ (i : ℕ), 0 ≤ f i)
    (logConcave : ∀ (i : ℕ), 1 ≤ i → f i * f (i + 2) ≤ f (i + 1) ^ 2)
    (noGap : ∀ (i : ℕ), 1 ≤ i → f i = 0 → f (i + 1) = 0) : IsLCSeq f
def PosetSharedMiddle.prob.{u} : {α : Type u} →
  [inst : PartialOrder α] → [inst_1 : Fintype α] → (LinExt α → Prop) → ℝ :=
fun {α} [PartialOrder α] [Fintype α] E => ↑(Nat.card { L // E L }) / ↑(Nat.card (LinExt α))
def PosetSharedMiddle.LinExt.{u} : (α : Type u) → [PartialOrder α] → [Fintype α] → Type u :=
fun α [PartialOrder α] [Fintype α] => { r // StrictMono ⇑r }
```

All 70 declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. The nine definitions printed both here and in §VI.5 are byte for byte identical in the two outputs. `IsConvexBody`, `AlexandrovFenchelTwoBodies`, `orderPolytope`, `orderSlice` and `sliceExt` are printed for the first time.

## VII.6 Source scan (forbidden constructs) and names

```
$ grep -rnw "sorry\|admit\|native_decide" lean/MathProofs/PosetSharedMiddle/
$ grep -rnE "^\s*(axiom|unsafe|@\[implemented_by|@\[extern)" lean/MathProofs/PosetSharedMiddle/
$ grep -rnw "sorry\|admit\|native_decide" lean/MathProofs/PosetPairShuffle.lean
```

No match; each exits 1.

The name check of §V.6 (`gen_names.py` and `Clash.lean`, Appendix P, both unchanged) now lists 684 declarations (`names.txt` SHA-256 `08ca92ab…8844`). These are the 612 of §VI.6, the 71 of the five new modules (`ChainVolume` 18, `OrderSlice` 22, `SliceVolume` 23, `AlexandrovFenchel` 4, `KahnSaks` 4), and `headline_of_alexandrovFenchel`. `gen_names.py` lists `theorem`, `lemma`, `def`, `abbrev`, `structure` and `inductive` declarations only, so the anonymous `DecidablePred` instance of `SliceVolume` is not among them; its generated name is inside the namespace. Against the oleans of §VII.4 the check exits 0 (1.33 s) and prints:

```
ROOT CLASH: DependsOn Statement.lean
checked 684 names
```

The only match is `DependsOn` (`Statement.lean`), as in §V.6. None of the new names (`lowerCount`, `chainSet`, `orderPolytope`, `orderSlice`, `sliceExt`, `windowPart`, `sliceCell`, `BetweenIn`, `cellShift`, `cellImage`, `sliceCoeff`, `card_between`, `card_ne`, `IsConvexBody`, …) is a root-level name.

## VII.7 Independent kernel replay (`leanchecker`)

The command of §I.6 (`MemoryMax=4G`, `timeout 600`), against the oleans of §VII.4, for all 49 modules and a control (log start `2026-12-11T00:13:55Z`, end `00:14:59Z`):

| Module | exit | wall | max RSS |
|---|---|---|---|
| `MathProofs.PosetSharedMiddle.Statement` | 0 | 1.19 s | 1.85 GB |
| `MathProofs.PosetPairShuffle` | 0 | 1.45 s | 3.00 GB |
| `MathProofs.PosetSharedMiddle.Extension` | 0 | 1.25 s | 3.00 GB |
| `MathProofs.PosetSharedMiddle.Imposed` | 0 | 1.26 s | 3.00 GB |
| `MathProofs.PosetSharedMiddle.Chain` | 0 | 1.29 s | 3.01 GB |
| `MathProofs.PosetSharedMiddle.Binomial` | 0 | 1.14 s | 1.91 GB |
| `MathProofs.PosetSharedMiddle.SharedMiddle` | 0 | 1.26 s | 3.00 GB |
| `MathProofs.PosetSharedMiddle.MarkedPath` | 0 | 1.26 s | 3.00 GB |
| `MathProofs.PosetSharedMiddle.FirstVertex` | 0 | 1.24 s | 3.00 GB |
| `MathProofs.PosetSharedMiddle.Margin` | 0 | 1.04 s | 1.91 GB |
| `MathProofs.PosetSharedMiddle.Balance` | 0 | 1.24 s | 3.00 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Expect` | 0 | 1.28 s | 3.00 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Packed` | 0 | 1.19 s | 2.08 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Defs` | 0 | 1.26 s | 3.02 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Swap` | 0 | 1.34 s | 3.00 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Component` | 0 | 1.36 s | 3.03 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseD` | 0 | 1.48 s | 3.12 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Dual` | 0 | 1.26 s | 3.03 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Structure` | 0 | 1.35 s | 3.11 GB |
| `MathProofs.PosetSharedMiddle.ACPP.ChooseTriple` | 0 | 1.36 s | 3.12 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Displacement` | 0 | 1.48 s | 3.12 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Theorem13` | 0 | 1.30 s | 3.12 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseA` | 0 | 1.29 s | 3.02 GB |
| `MathProofs.PosetSharedMiddle.ACPP.PackedMono` | 0 | 1.40 s | 2.44 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseC` | 0 | 1.40 s | 3.12 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseDIneq` | 0 | 2.17 s | 3.12 GB |
| `MathProofs.PosetSharedMiddle.ACPP.ListExt` | 0 | 0.90 s | 1.47 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Fishburn` | 0 | 1.21 s | 1.98 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Positions` | 0 | 1.05 s | 1.98 GB |
| `MathProofs.PosetSharedMiddle.ACPP.LinExtList` | 0 | 1.04 s | 1.86 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CrossProduct` | 0 | 1.27 s | 3.03 GB |
| `MathProofs.PosetSharedMiddle.ACPP.LogConcave` | 0 | 1.07 s | 1.62 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseBIneq` | 0 | 1.23 s | 2.44 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Shift` | 0 | 1.38 s | 3.01 GB |
| `MathProofs.PosetSharedMiddle.ACPP.PairSeq` | 0 | 1.56 s | 3.00 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Promotion` | 0 | 1.34 s | 3.01 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Lemma23` | 0 | 1.39 s | 3.01 GB |
| `MathProofs.PosetSharedMiddle.ACPP.KSSeq` | 0 | 1.25 s | 3.02 GB |
| `MathProofs.PosetSharedMiddle.ACPP.PackingSeq` | 0 | 1.20 s | 2.07 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Packing` | 0 | 1.28 s | 3.11 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseB` | 0 | 1.36 s | 3.11 GB |
| `MathProofs.PosetSharedMiddle.ACPP.KahnLinialSeq` | 0 | 1.12 s | 2.18 GB |
| `MathProofs.PosetSharedMiddle.ACPP.KahnLinial` | 0 | 1.25 s | 3.03 GB |
| `MathProofs.PosetSharedMiddle.ACPP.AlexandrovFenchel` | 0 | 1.17 s | 2.62 GB |
| `MathProofs.PosetSharedMiddle.ACPP.ChainVolume` | 0 | 1.19 s | 2.62 GB |
| `MathProofs.PosetSharedMiddle.ACPP.OrderSlice` | 0 | 1.05 s | 1.90 GB |
| `MathProofs.PosetSharedMiddle.ACPP.SliceVolume` | 0 | 1.39 s | 3.12 GB |
| `MathProofs.PosetSharedMiddle.ACPP.KahnSaks` | 0 | 1.37 s | 3.14 GB |
| `MathProofs.PosetSharedMiddle.Main` | 0 | 1.29 s | 3.23 GB |
| `MathProofs.PosetSharedMiddle.NoSuchModule` | 1 | 0.53 s | 0.13 GB |

All 49 modules exit 0; the largest RSS was 3.23 GB. The control, a module that does not exist, exits 1 with `uncaught exception: Could not find any oleans for: MathProofs.PosetSharedMiddle.NoSuchModule`, so a module that was not checked cannot pass silently.

## VII.8 Negative control and continuous integration

`Neg318g.lean` (Appendix W, SHA-256 `a4a038da…ffea`) postulates `AlexandrovFenchelTwoBodies` as an axiom, proves it a second time with `sorry`, and derives `Headline` from each with `headline_of_alexandrovFenchel`. Same command as §VII.5; exit 0 (1.23 s, 3.63 GB). Output:

```
Neg318g.lean:5:8: warning: declaration uses `sorry`
'neg_headline' depends on axioms: [neg_alexandrovFenchel, propext, Classical.choice, Quot.sound]
'neg_headline_sorry' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_alexandrovFenchel' depends on axioms: [propext, Classical.choice, Quot.sound]
```

So a postulated or `sorry`-proved hypothesis shows up in `#print axioms`, and `headline_of_alexandrovFenchel` itself uses neither.

**Continuous integration.** The same workflow as §I.8. Every push of this lane passed, on both events.

| Commit | Event | Run | Conclusion | Created → updated (UTC) |
|---|---|---|---|---|
| `739469678` (Part VI's last) | push | [48662819537](https://github.com/derekblair/math-proofs/actions/runs/48662819537) | success | 2026-12-10 22:29:03 → 22:31:44 |
| `739469678` | pull_request | [48662829012](https://github.com/derekblair/math-proofs/actions/runs/48662829012) | success | 2026-12-10 22:29:06 → 22:30:50 |
| `9703f7285` | push | [48676667289](https://github.com/derekblair/math-proofs/actions/runs/48676667289) | success | 2026-12-10 23:53:39 → 2026-12-11 00:25:16 |
| `9703f7285` | pull_request | [48676674484](https://github.com/derekblair/math-proofs/actions/runs/48676674484) | success | 2026-12-10 23:53:42 → 2026-12-11 00:19:50 |
| `a273e816f` (final Lean sources) | push | [48679979641](https://github.com/derekblair/math-proofs/actions/runs/48679979641) | success | 2026-12-11 00:15:43 → 00:47:08 |
| `a273e816f` | pull_request | [48679987230](https://github.com/derekblair/math-proofs/actions/runs/48679987230) | success | 2026-12-11 00:15:46 → 00:38:43 |

The logs of runs 48679979641 and 48679987230 (final Lean sources) were downloaded with `gh run view <run> --log` and checked with `logcheck5.py` (Appendix Q, unchanged) against the module list of §VII.4. Each gave:

- Its build step ends with `Build completed successfully (18624 jobs).`
- It builds exactly the 49 modules of the PR: `MathProofs.PosetPairShuffle` and the 48 `MathProofs.PosetSharedMiddle` modules, the five new ones among them.
- It contains no `declaration uses 'sorry'` and no `error:`.
- On these files it shows only two kinds of line:
  - Lake's repository-wide module-system notice (§I.8), on the 24 modules that import Mathlib directly (the 20 of §VI.8 and the new `ACPP/AlexandrovFenchel`, `ACPP/ChainVolume`, `ACPP/OrderSlice` and `ACPP/KahnSaks`);
  - the `info:` lines of the two `#print axioms` commands in `PosetPairShuffle.lean` (PR #122), which list `[propext, Classical.choice, Quot.sound]`.

The logs of runs 48676667289 and 48676674484 on `9703f7285` gave the same results.

The commit that adds this Part VII changes no Lean file, so its own CI runs are not listed.

## VII.9 What Mathlib provides

Over the `Mathlib/` sources at `56a005855ea1`, the searches of §VI.11 give the same results:

- `grep -rlni "Aleksandrov\|Alexandrov.Fenchel\|mixedVolume\|mixed volume\|Lorentzian"` finds nothing (exit 1);
- `grep -rli "Alexandrov"` finds eight files, all under `Mathlib/Topology/`;
- `grep -rln "Brunn"` finds only `Analysis/Convex/Intrinsic.lean`, where it is a bibliography entry.

Mathlib has Lebesgue measure on `ι → ℝ`, its invariance under permutations of coordinates and translations, the product structure behind the shear (`MeasurePreserving.skew_product`), the nullity of proper affine subspaces, convexity, compactness and the roots of polynomials. These are all that §VII.3 uses. But Mathlib has no mixed volumes and no Alexandrov–Fenchel inequality, so `AlexandrovFenchelTwoBodies` cannot be discharged from Mathlib as it stands.

## VII.10 Paper

`preprints/poset-shared-middle-budget/paper.tex` gains Section 16, "The Kahn–Saks inequality from mixed volumes":

- Definition 16.1 (`AlexandrovFenchelTwoBodies`, with its derivation from [CP22]);
- Lemma 16.2 (the slices and their Minkowski combinations);
- Lemma 16.3 (the volume of a chain);
- Theorem 16.4 (the slice volume, cf. [KS84, (2.14)] and [vHYZ, Lemma 3.2]), with the `√2` remark of §VII.2;
- Lemma 16.5 (Bernstein coefficients);
- Theorem 16.6 (`ksLogConcave_of_alexandrovFenchel`), whose proof notes where [vHYZ, Lemma 3.2] appears;
- Corollary 16.7 (`headline_of_alexandrovFenchel`);
- Remark 16.8 (the gap).

The abstract, the list of results, "What Lean proves", the attribution after Definition 14.1, Remark 15.5 and "What is not claimed" are updated to match: the margin is proved from Minkowski's theorem and the Alexandrov–Fenchel inequality for two convex bodies, these are not formalized, and so the margin is not formally proved. The second table of Section 17 gains six rows, for Section 16. The bibliography gains [CP22], [SvH22] and [vHYZ], the PDF subject names the new result, and "Aleksandrov" is now spelled "Alexandrov" throughout, as in the sources. The source is ASCII. Built in `preprints/poset-shared-middle-budget/` with

```
$ SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --untrusted paper.tex > out.txt 2>&1
```

(Tectonic 0.17.0 with its offline cache, as in §I.12; nothing was downloaded): exit 0, 22 pages (19 before). Its standard output, which lists the warnings of every TeX pass (§V.10), has no line with `warning`. A second build of the same source in a scratch directory, with `--keep-logs`, gave a byte-identical PDF, no `warning` line, and no overfull or underfull box in its `paper.log`. Diagnostic builds before the final one found two warnings, both fixed before the final build:

- the header of Theorem 16.6 was 28 pt too wide, fixed by shortening its attribution;
- a bibliography line was underfull, fixed with an explicit line break.

`paper.tex` SHA-256 `b9064c2aae77d1c54a0f658273a0cb8bf018f9f7df272b06c4dbfe2d4be0a64f`, `paper.pdf` SHA-256 `60ae76f1d6d405982e60d2b677fccc4d2049d498cc484659376df9f85f00ea71`. All 22 pages of an earlier build were rendered with `pdftoppm -r 70` and read. The final source differs from that build's only in the attributions of Theorem 16.4 and the proof of Theorem 16.6 (the "cf." and the sentence on [vHYZ, Lemma 3.2]), added after the sources were read again. In the final PDF the text of every page other than pp. 17–18 is identical to that build's, page by page (`pdftotext -layout`), and pp. 17–18 were rendered again and read. No line runs into the margin, and the new rows of the table on p. 20 fit their columns. Section 16 is on pp. 16–18, and pp. 1, 3 and 21 say that the margin is not formally proved.

## VII.11 The exact remaining gap

`Headline` follows from one statement (`headline_of_alexandrovFenchel`), stated in `ACPP/AlexandrovFenchel.lean` and printed in §VII.5:

- `AlexandrovFenchelTwoBodies`, Minkowski's theorem on mixed volumes and the Alexandrov–Fenchel inequality for two convex bodies, as [CP22, Thms 6.1, 6.2] state them (§VII.2). For every `n ≥ 1` and all nonempty compact convex `K, L ⊆ ℝⁿ` there are reals `V_0, …, V_n` such that:
  - `vol(aK + bL) = ∑_i C(n, i) a^{n−i} b^i V_i` for all `a, b > 0`;
  - `V_{i−1} V_{i+1} ≤ V_i²` for `1 ≤ i ≤ n − 1`.

These are classical theorems with published proofs. Minkowski's theorem is in textbooks ([CP22, §6.1] lists [Ale50, §8.3], [BuZ88, §19.1], [Sch14, §5.1] and [HG20, §3.3]). The Alexandrov–Fenchel inequality is proved in [CP22, §6], after [SvH19], for polytopes and then, by approximation, for convex bodies. Mathlib at the pinned commit has neither (§VII.9). Closing the gap means formalizing mixed volumes, at least for two bodies, and the Alexandrov–Fenchel inequality. That is a substantial project in convex geometry, outside the scope of this PR; it was not attempted in this tranche.

Compared with §VI.11:

- `KSLogConcave` is proved from `AlexandrovFenchelTwoBodies` (`ksLogConcave_of_alexandrovFenchel`); it is no longer a hypothesis of the headline.
- The earlier forms remain proved, unchanged: `headline_of_logConcave` from `KSLogConcave`, `headline_of_kahnLinial_logConcave`, `headline_of_kahnLinial_packing_logConcave`, `headline_of_kahnLinial_packing_caseB`, `headline_of_bft` and `headline_of_cited`.
- As a formula, `AlexandrovFenchelTwoBodies` is not weaker than `KSLogConcave`, which it implies. It is a statement about convex bodies, and nothing here derives it from `KSLogConcave`.
- What is strictly smaller is the mathematics that is not kernel-checked. Part VI's gap was the Kahn–Saks inequality, a theorem about linear extensions. Its published proof constructs the order polytope and its slices, relates their volumes to the numbers `N_k` ([KS84, (2.14)], [vHYZ, Lemma 3.2]), and applies Minkowski's theorem and the Alexandrov–Fenchel inequality. Everything in that proof except the last step is now kernel-checked, and what remains are the two cited theorems of convex geometry, for two bodies only.
- The brief asks for a strictly smaller explicit hypothesis. In logical strength this one is not smaller, for the reason above, and no hypothesis strictly weaker than `KSLogConcave` was found from which Lean derives `Headline`. In what remains unformalized it is strictly smaller.

## VII.12 Files changed by this lane

- `lean/MathProofs/PosetSharedMiddle/ACPP/` (new): `ChainVolume`, `OrderSlice`, `SliceVolume`, `AlexandrovFenchel`, `KahnSaks`; `OrderSlice` and `SliceVolume` again in `a273e816f`, comments only.
- `lean/MathProofs/PosetSharedMiddle/ACPP/Defs.lean`: docstrings only (the module header and `KSLogConcave`).
- `lean/MathProofs/PosetSharedMiddle/Main.lean`: imports `ACPP/KahnSaks`; adds `headline_of_alexandrovFenchel`; updates the module docstring (again in `a273e816f`).
- `CONTENTS.md`: the #318 entry names `headline_of_alexandrovFenchel` and the two classical theorems left, lists the slice volumes among the results proved, and says that the Kahn–Saks inequality is proved from them.
- `lean/docs/poset-shared-middle-budget.md`, `preprints/poset-shared-middle-budget/paper.tex` and `paper.pdf`, and `VERIFY-318.md` (this Part VII, its row in the verdict history, and the note that Part VII supersedes Part VI).

The scratchpad scripts `build.sh`, `fresh-build.sh`, `leanchecker-all.sh`, `audit.sh` and `tables7.py` are those of Part VI with the paths, file names and module counts changed. `clash.sh` is new; it runs `gen_names.py` and `Clash.lean` as in §V.6 and records the exit codes. `gen_order.py` (Appendix U), `gen_names.py` and `Clash.lean` (Appendix P) and `logcheck5.py` (Appendix Q) are unchanged.

## Appendix V: `Audit318g.lean` (SHA-256 `d332fb2ac628d8c670685c270bf584dcfadee2b9f6874946a19e07219e11c0ba`)

```lean
import MathProofs.PosetSharedMiddle.Main
open PosetSharedMiddle
#print axioms headline_of_alexandrovFenchel
#print axioms ksLogConcave_of_alexandrovFenchel
#print axioms pairSeq_mul_le_sq
#print axioms slice_sum_eq_bernstein
#print axioms bernstein_coeff_eq
#print axioms AlexandrovFenchelTwoBodies.of_fintype
#print axioms image_smul_add_smul
#print axioms volume_orderSlice
#print axioms volume_orderSlice_eq_sum
#print axioms volume_sliceCell
#print axioms sliceCell_eq_empty
#print axioms sliceCell_eq_preimage
#print axioms card_between
#print axioms card_ne
#print axioms volume_sliceExt_not_injective
#print axioms orderSlice_subset_union
#print axioms sliceCell_disjoint
#print axioms orderSlice_minkowski
#print axioms isCompact_orderSlice
#print axioms convex_orderSlice
#print axioms zero_mem_orderSlice_zero
#print axioms upperIndicator_mem_orderSlice_one
#print axioms volume_chainSet
#print axioms sum_volume_chainSet
#print axioms volume_chainSet_equiv_eq
#print axioms volume_not_injective
#print axioms volume_eq_add_eq_zero
#print axioms measurePreserving_shear
#print axioms volume_subtype_prod
#print axioms val_eq_lowerCount
#print axioms headline_of_logConcave
#print axioms kahnLinial_of_logConcave
#print axioms sum_le_one_sub_exp_mul
#print axioms exists_one_add_pow_le_exp_mul
#print axioms one_add_pow_le_exp_mul
#print axioms IsLCSeq.mul_sub_le_sq
#print axioms headline_of_kahnLinial_logConcave
#print axioms headline_of_kahnLinial_packing_logConcave
#print axioms ksPacking_of_logConcave
#print axioms bftCaseB_of_logConcave
#print axioms caseB_height_bound
#print axioms one_third_le_of_isLCSeq
#print axioms exists_one_add_pow_lt
#print axioms pow_lt_of_mem_Icc
#print axioms exists_isPacked
#print axioms IsPacked.seqHeight_le
#print axioms IsPacked.seqHeight_le_of_isLCSeq
#print axioms IsLCSeq.sum_mul_le_sq_div
#print axioms IsLCSeq.sum_mul_le
#print axioms IsLCSeq.mul_tail_le
#print axioms IsLCSeq.le_geom
#print axioms sum_mul_ge_of_le_geom
#print axioms isLCSeq_pairSeq
#print axioms pairSeq_succ_le_add
#print axioms prob_promote
#print axioms PromSteps.inj
#print axioms PromSteps.exists_of_lt
#print axioms LinExt.exists_moveRight
#print axioms pairSeq_noGap
#print axioms pairSeq_one_pos
#print axioms pairSeq_two_add_le
#print axioms sum_pairSeq
#print axioms height_sub_eq_sum
#print axioms prob_succ_eq_prob_succ
#print axioms headline_of_kahnLinial_packing_caseB
#print axioms headline_of_bft
#print axioms headline_of_cited
#print axioms bftCaseDIneq
#print axioms bftCrossProduct
#print axioms components
#check @headline_of_alexandrovFenchel
#check @ksLogConcave_of_alexandrovFenchel
#check @AlexandrovFenchelTwoBodies.of_fintype
#check @bernstein_coeff_eq
#check @volume_orderSlice
#check @orderSlice_minkowski
#check @volume_chainSet
#check @headline_of_logConcave
#check @kahnLinial_of_logConcave
#check @sum_le_one_sub_exp_mul
#check @exists_one_add_pow_le_exp_mul
#check @headline_of_kahnLinial_logConcave
#check @headline_of_kahnLinial_packing_logConcave
#check @ksPacking_of_logConcave
#check @bftCaseB_of_logConcave
#check @isLCSeq_pairSeq
#check @pairSeq_succ_le_add
#check @exists_isPacked
#check @IsPacked.seqHeight_le_of_isLCSeq
#check @one_third_le_of_isLCSeq
#print IsConvexBody
#print AlexandrovFenchelTwoBodies
#print orderPolytope
#print orderSlice
#print sliceExt
#print Headline
#print KSLogConcave
#print KahnLinial
#print KSPacking
#print BFTCaseB
#print pairSeq
#print IsLCSeq
#print prob
#print LinExt
```

## Appendix W: `Neg318g.lean` (SHA-256 `a4a038dabb8df9e9f2c655f08e1d1656d51ec54232cff936d31562177fc6ffea`)

```lean
import MathProofs.PosetSharedMiddle.Main
open PosetSharedMiddle
axiom neg_alexandrovFenchel : AlexandrovFenchelTwoBodies
theorem neg_headline : Headline := headline_of_alexandrovFenchel neg_alexandrovFenchel
theorem neg_sorryAlexandrovFenchel : AlexandrovFenchelTwoBodies := sorry
theorem neg_headline_sorry : Headline := headline_of_alexandrovFenchel neg_sorryAlexandrovFenchel
#print axioms neg_headline
#print axioms neg_headline_sorry
#print axioms headline_of_alexandrovFenchel
```

# Part VIII: formalization lane `math-formalize8-318` (nibbles), 2026-12-10

- **Brief.** Tranche 8, after Part VII's PARTIAL verdict. In order:
  1. merge current `master` if it has moved, resolving conflicts by union; push; confirm CI green;
  2. discharge `AlexandrovFenchelTwoBodies`, largest faithful increment first, the transcription checked against its source verbatim before proving. If it is infeasible this tranche, deliver the largest proved increment and restate the gap as a strictly smaller explicit hypothesis, PARTIAL. Never weaken `Headline` or the earlier hypotheses;
  3. update the paper to claim exactly what Lean proves, and the `CONTENTS.md` entry.
- **Start.** PR #318 at `8b90bfdaa` (Part VII's report commit), draft, MERGEABLE. CI was green on both events of `8b90bfdaa` (runs [48684750491](https://github.com/derekblair/math-proofs/actions/runs/48684750491), push, and [48684757601](https://github.com/derekblair/math-proofs/actions/runs/48684757601), pull_request, both `success`). The paper had 22 pages (`paper.pdf` SHA-256 `60ae76f1d6d405982e60d2b677fccc4d2049d498cc484659376df9f85f00ea71`). `origin/master` was `07cd3e281`, already merged (§VI.1); it did not move during the lane (§VIII.1).
- **Lane commits.**
  - `83b6816aa`: three new modules, `ACPP/Subdivision`, `ACPP/StronglyIsomorphic` and `ACPP/SlicePolytope`. `ACPP/KahnSaks` proves the Kahn–Saks inequality from a new hypothesis, `AlexandrovFenchelStronglyIsomorphic`, and `Main` proves `headline_of_alexandrovFenchelStronglyIsomorphic`. `ksLogConcave_of_alexandrovFenchel` and `headline_of_alexandrovFenchel` keep their statements and are now proved through `alexandrovFenchelStronglyIsomorphic_of_twoBodies`. `bernstein_coeff_eq` moves from `ACPP/KahnSaks` to `ACPP/Subdivision` (its code is unchanged except that `Ioo` is written `Set.Ioo`), and `image_smul_add_smul` from `ACPP/AlexandrovFenchel` to `ACPP/StronglyIsomorphic` (unchanged). `AlexandrovFenchelTwoBodies.of_fintype`, no longer used, is removed. The docstrings of `ACPP/Defs`, `ACPP/AlexandrovFenchel` and `Main` name the new hypothesis. The Lean sources are final as of this commit.
  - A last commit adds this Part VIII, updates `lean/docs/poset-shared-middle-budget.md` and `CONTENTS.md`, and rebuilds the paper (§VIII.10). It makes no Lean change.
- **Toolchain.** Unchanged: Lean 4.35.0, Mathlib `56a005855ea1`. Nothing was installed. Modules were built one at a time under `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0`; the largest RSS in the runs recorded here was 3.64 GB, in the fresh build (§VIII.4). Free disk was 486 GB whenever it was checked, above the brief's floor of 100 GB.

## Verdict: PARTIAL

**Proved in Lean** (namespace `PosetSharedMiddle`), with only the standard axioms. Here `F(K, u)` is the set of points of `K` at which `⟨u, ·⟩` is largest (`normalFace`), `S_c` is the slice of the order polytope of §VII.3 (`orderSlice`), and two sets are strongly isomorphic if their faces `F(·, u)` have the same dimension for every `u ≠ 0` (`StronglyIsomorphic`, §VIII.2):

| Source | Lean | Hypotheses |
|---|---|---|
| [CP22, Lemma 6.18], for all sets: for `K, L ⊆ ℝ^ι` and `a, b > 0`, `F(aK + bL, u) = aF(K, u) + bF(L, u)`, and `aK + bL` and `a′K + b′L` are strongly isomorphic for all `a′, b′ > 0` | `normalFace_smul_add_smul`, `stronglyIsomorphic_smul_add_smul` | none |
| `S_0` and `S_1` are the convex hulls of their points with coordinates in `{0, 1}`; if `y ≰ x` and `0 < c < 1`, `S_c` is a polytope | `orderSlice_eq_convexHull`, `isPolytope_orderSlice` | none |
| For incomparable `x, y` and `0 < c < 1`, `S_c` has nonempty interior | `interior_orderSlice_nonempty` | none |
| For `x ≠ y` and `0 < c, c′ < 1`, `S_c` and `S_{c′}` are strongly isomorphic | `stronglyIsomorphic_orderSlice` | none |
| For `x ≠ y`, `P` with `m + 1` elements, `0 < ε < 1` and `a, b > 0`: `vol(a S_ε + b S_{1−ε}) = ∑_i C(m, i) a^{m−i} b^i V_i(ε)`, where `V_i(ε) = subdivCoeff m W ε i` and `W_j = e(P) a_{j+1}/m!` | `volume_smul_orderSlice_add_smul` | none |
| The `V_i(ε)` are polynomials in `ε` with `V_i(0) = W_i`; if `V_{i−1}(ε) V_{i+1}(ε) ≤ V_i(ε)²` for all `0 < ε < 1`, then `W_{i−1} W_{i+1} ≤ W_i²` | `sum_subdivCoeff`, `subdivCoeff_zero`, `continuous_subdivCoeff`, `mul_le_sq_of_subdivCoeff` | none |
| Minkowski's theorem and the Alexandrov–Fenchel inequality for two convex bodies imply the Alexandrov–Fenchel inequality for two strongly isomorphic polytopes with nonempty interior | `alexandrovFenchelStronglyIsomorphic_of_twoBodies : AlexandrovFenchelTwoBodies → AlexandrovFenchelStronglyIsomorphic` | none |
| The Kahn–Saks inequality ([KS84, Thm 2.5], as [FT93, Thm 2.4] states it) | `ksLogConcave_of_alexandrovFenchelStronglyIsomorphic : AlexandrovFenchelStronglyIsomorphic → KSLogConcave` | the Alexandrov–Fenchel inequality for two strongly isomorphic polytopes with nonempty interior |
| PR #318's headline | `headline_of_alexandrovFenchelStronglyIsomorphic : AlexandrovFenchelStronglyIsomorphic → Headline` | the same |

`Headline`, `ACPPParametric`, `CitedInputs`, `ACPPLemma23`, and the hypotheses `KahnLinial`, `KSPacking`, `BFTCaseB`, `BFTCrossProduct`, `KSLogConcave` and `AlexandrovFenchelTwoBodies` are unchanged from Part VII. `git diff 8b90bfdaa 83b6816aa -- lean/MathProofs/PosetSharedMiddle/Statement.lean` is empty. With comments and docstrings removed (`strip_comments.py`, Appendix Z), `ACPP/Defs.lean` is identical at the two commits; `ACPP/AlexandrovFenchel.lean` differs only by the two theorems moved or removed; and `Main.lean` differs only by the three lines of `headline_of_alexandrovFenchelStronglyIsomorphic` and the proof of `headline_of_alexandrovFenchel`. The 14 definitions printed in both §VII.5 and §VIII.5 (`Headline`, `KSLogConcave`, `KahnLinial`, `KSPacking`, `BFTCaseB`, `pairSeq`, `IsLCSeq`, `prob`, `LinExt`, `IsConvexBody`, `AlexandrovFenchelTwoBodies`, `orderPolytope`, `orderSlice`, `sliceExt`) are byte for byte identical in the two outputs, and so are the types of the 19 theorems checked (`#check`) in both. `Headline` is **not** proved: it rests on one explicit hypothesis, `AlexandrovFenchelStronglyIsomorphic`, a case of the Alexandrov–Fenchel inequality that Mathlib does not have (§VIII.11).

Against the brief's list:

- `AlexandrovFenchelTwoBodies`: not discharged. Mathlib has no mixed volumes (§VIII.9), and the published proofs of the Alexandrov–Fenchel inequality that were read, [CP22, §6] and [SvH19, §5], are built on mixed volumes of polytopes (§VIII.2). The largest faithful increment found is to formalize the steps by which the Kahn–Saks argument can be reduced to the strongly isomorphic polytopes for which these proofs establish the inequality. The slices `S_ε` and `S_{1−ε}` near the two ends are polytopes with nonempty interior and strongly isomorphic ([CP22, Lemma 6.18]); the volumes of their Minkowski combinations are computed outright, so Minkowski's theorem is not used; and the limit `ε → 0` recovers the inequality for `S_0` and `S_1`. All of this is kernel-checked.
- The gap. `Headline` now follows from `AlexandrovFenchelStronglyIsomorphic` alone (`headline_of_alexandrovFenchelStronglyIsomorphic`). Unlike the hypotheses of Parts V–VII, this one is weaker as a formula than the one it replaces: `AlexandrovFenchelTwoBodies` implies it (`alexandrovFenchelStronglyIsomorphic_of_twoBodies`, kernel-checked). It asserts strictly less: it is restricted to strongly isomorphic polytopes with nonempty interior, and it asserts the inequality only for coefficients that satisfy the volume identity, not that such coefficients exist (which is Minkowski's theorem). Lean does not derive `AlexandrovFenchelTwoBodies` from it; that would need Minkowski's theorem and the approximation of convex bodies by polytopes. Both statements are classical theorems, so "strictly smaller" here compares what each asserts and what is derived from what; it does not mean that one could fail while the other holds (§VIII.11).

## VIII.1 Merging `master`

At the start of the lane, and again before the push of `83b6816aa`, `git fetch origin master` gave `07cd3e281`, the commit merged in §VI.1 and an ancestor of `8b90bfdaa`. So there was nothing to merge. Before the push, `git merge-base --is-ancestor` succeeded for `origin/master` and for `origin/brian/poset-shared-middle-budget-20261207` (`8b90bfdaa`). The push `8b90bfdaa..83b6816aa` was a fast-forward; the report commit is pushed the same way.

## VIII.2 Reading the sources

The six sources of §VII.2, the same files with the same SHA-256, were read again on their `pdftotext -layout` text. Each passage quoted below was checked against that text before the Lean statements were written, and again for this report. The text layer of [SvH22] maps some mathematical symbols to other glyphs, and that of [CP22] renders the primes of `P′`, `λ′` and `µ′` as `0`; the quotations restore them.

- **Polytopes, faces and strong isomorphism.**
  - [CP22, §6.2], p. 17: "Let W ⊆ Rn be a linear subspace of dimension dim(W) = m ≥ 1. All polytopes in this paper are assumed to be convex. A convex polytope P ⊂ W is called m-dimensional if it has nonempty interior. An m-dimensional polytope P ⊂ W is simple if each vertex is contained in exactly m facets." And: "Denote by F(P, u) the face of the polytope P with normal direction u ∈ Sn−1. We say that polytopes P, P′ ⊂ W are strongly isomorphic if dim F(P, u) = dim F(P′, u) for all u ∈ Sn−1 ∩ W."
  - [SvH19, §5], p. 13: "we will call polytopes P1, . . . , Pn strongly isomorphic if dim F(P1, u) = dim F(P2, u) = · · · = dim F(Pn, u) for all u ∈ Sn−1", and "a polytope P in Rn is called simple if it has nonempty interior and each vertex is contained in exactly n facets".
  - [SvH22, §2.1.1], p. 5: "A (convex) polytope is the convex hull of a finite number of points. To each convex body K, we associate its support function hK(u) := sup_{y∈K} ⟨y, u⟩." [SvH22, §2.1.2], p. 6: "For any vector u ∈ Rn, let F(K, u) := {x ∈ K : ⟨u, x⟩ = hK(u)} (2.2) be the unique face of K with outer normal direction u."
  - [vHYZ, §4], p. 13: "we denote by aff′ K the centered affine hull of a set K, that is, aff′ K := span(K − K). In particular, note that aff′ (K + L) = aff′ K + aff′ L and that dim K = dim(aff′ K) for any convex bodies K, L."
- **`AlexandrovFenchelStronglyIsomorphic`** (`ACPP/StronglyIsomorphic.lean`, printed in §VIII.5) says: for every `n ≥ 1`, all `K, L ⊆ Fin n → ℝ` that are polytopes (`IsPolytope`: the convex hull of a finite nonempty set), have nonempty interior and are strongly isomorphic (`StronglyIsomorphic`: `finrank (vectorSpan (normalFace K u)) = finrank (vectorSpan (normalFace L u))` for every `u ≠ 0`), and every `V : ℕ → ℝ` with `volume (a • K + b • L) = ENNReal.ofReal (∑_{i ≤ n} C(n, i) a^{n−i} b^i V i)` for all `a, b > 0`, it holds that `V (i − 1) V (i + 1) ≤ V i ^ 2` for `1 ≤ i` and `i + 1 ≤ n`. Against the sources:
  - `normalFace K u = {x ∈ K : ∀ y ∈ K, ⟨u, y⟩ ≤ ⟨u, x⟩}`. For compact `K` it is `{x ∈ K : ⟨u, x⟩ = sup_{y ∈ K} ⟨u, y⟩}`, the face `F(K, u)` of (2.2) (`normalFace_eq_sSup`), and it is nonempty if `K` is (`normalFace_nonempty`).
  - `vectorSpan ℝ F` is the span of `F − F`, the centered affine hull `aff′ F` of [vHYZ, §4], and its `finrank` is `dim F`. The faces of a nonempty compact set are nonempty, so the convention for the dimension of the empty set does not arise.
  - The sources take unit vectors `u ∈ S^{n−1}`, Lean all `u ≠ 0`. This is equivalent, since `F(K, ru) = F(K, u)` for `r > 0` (`normalFace_smul`). [CP22]'s `W` is `ℝⁿ` here, so "m-dimensional" is "nonempty interior".
  - A polytope is the convex hull of a finite nonempty set. The empty set, the convex hull of no points, is excluded; this only narrows the hypothesis.
  - The inequality is [CP22, Thm 6.2] with `A = K`, `B = L` and `(K₁, …, K_{n−2}) = (K[n − i − 1], L[i − 1])` for `1 ≤ i ≤ n − 1`, as in §VII.2, with coefficients `V_i` of the volume polynomial in place of the mixed volumes `V(K[n − i], L[i])`. By Minkowski's theorem ([CP22, Thm 6.1], §VII.2) the mixed volumes are such coefficients, and they are the only ones: `vol(aK + bL) > 0` for `a, b > 0` when `K` has nonempty interior and `L` is nonempty (`volume_smul_add_smul_pos`, since `aK + bL` contains a translate of `aK`), so the identity holds in `ℝ`, and coefficients that satisfy it for all `a, b > 0` are unique (`bernstein_coeff_eq`). The hypothesis does not assert that such `V_i` exist.
  - In Lean the identity reads `vol(aK + bL) = max(0, ∑_i C(n, i) a^{n−i} b^i V_i)` (`ENNReal.ofReal`). For these polytopes this is equivalent to the identity in `ℝ`, by the same positivity.

  Lean proves that `AlexandrovFenchelTwoBodies` implies `AlexandrovFenchelStronglyIsomorphic` (`alexandrovFenchelStronglyIsomorphic_of_twoBodies`): polytopes are convex bodies (`IsPolytope.isConvexBody`), and the coefficients that `AlexandrovFenchelTwoBodies` provides agree with any `V` that satisfies the identity, by positivity and `bernstein_coeff_eq`. So the new hypothesis is not stronger than [CP22, Thms 6.1, 6.2], whose transcription §VII.2 checked, and `ksLogConcave_of_alexandrovFenchelStronglyIsomorphic` and `headline_of_alexandrovFenchelStronglyIsomorphic` are not vacuous for that reason.
- **How the sources prove this case.**
  - [CP22, §6.5], p. 24, "Proof of Theorem 6.2", in full: "Let A, B, P1, . . . , . . . Pn−2 ∈ Rn be arbitrary simple strongly isomorphic polytopes with a-type A. By Theorem 6.15 with m = n and W = Rn, combined with (6.10), we obtain the Alexandrov–Fenchel inequality (AF) in this case: (6.18) V(A, B, P1, . . . , Pn−2)² ≥ V(A, A, P1, . . . , Pn−2) V(B, B, P1, . . . , Pn−2). Suppose now that A, B, P1, . . . , . . . Pn−2 ∈ Rn are general simple convex polytopes. Let ε > 0, and define Q := A + B + P1 + . . . + Pn−2. By Lemma 6.18, polytopes A + εQ, B + εQ, P1 + εQ, . . . , Pn−2 + εQ are all strongly isomorphic. Note that they are not necessarily simple; in that case use Q ← Q + Q0 where Q0 is a generic polytope obtained as a Minkowski sum of vectors orthogonal to unit vectors u for which F(Q, u) is a non-simple vertex. Taking the limit ε → 0 and using monotonicity of mixed volumes, we obtain (6.18) for general polytopes. We omit the details. Finally, recall that general convex bodies can be approximated to an arbitrary precision by collections of convex polytopes. The theorem now follows by taking continuous limits of (6.18)."
  - [CP22, §6.5], p. 23: "Theorem 6.15. Let W ⊆ Rn be a linear subspace of dimension m ≥ 2, let A be an a-type of W, and let P1, . . . , Pm−2 ⊂ W be simple, strongly isomorphic polytopes in A. Then the matrix M(W, A, P1, . . . , Pm−2) satisfies (Hyp)." Its proof is "by induction on m", from "Lemma 6.17. Theorem 6.15 holds for m = 2", which rests on the Brunn–Minkowski inequality in the plane (Theorem 6.16, proved in §6.6).
  - [CP22, §6.5], p. 24: "Lemma 6.18 (cf. [Sch14, Lemma 2.4.12]). Let P, Q ∈ Rn be convex polytopes, and suppose we have λ, λ′, µ, µ′ > 0. Then polytopes λP + µQ and λ′P + µ′Q are strongly isomorphic." Its proof computes `dim F(A + B, u)` as the dimension of the span of `F(A, u)` and `F(B, u)`, "only if both F(A, u) and F(B, u) contain the origin, which we can assume without loss of generality by translating the polytopes". Lean proves the lemma for all sets, not only polytopes (`stronglyIsomorphic_smul_add_smul`); it measures dimension by `aff′`, which does not change under translation, so no translation is needed.
  - [SvH19, §5], p. 14: "Theorem 5.2. Let P, P3, . . . , Pn be simple strongly isomorphic polytopes in Rn with common facet directions Ω ⊂ Sn−1. Then for every x ∈ R|Ω| V(x, P, P3, . . . , Pn)² ≥ V(x, x, P3, . . . , Pn)V(P, P, P3, . . . , Pn)."

  So both proofs establish the inequality first for simple strongly isomorphic polytopes. [CP22] then reaches general polytopes, through Lemma 6.18, a perturbation that makes the polytopes simple and a limit whose details it omits, and then convex bodies by approximation. `AlexandrovFenchelStronglyIsomorphic` lies between the first two steps: strongly isomorphic polytopes with nonempty interior, not necessarily simple. Lean does not show that the slices are simple, and restricting the hypothesis to simple polytopes would need [CP22]'s perturbation, which uses the monotonicity of mixed volumes.
- **Why the slices at `ε` and `1 − ε`.** [vHYZ, §3.1] applies the Alexandrov–Fenchel inequality to `K = S_0` and `L = S_1` (§VII.2). `AlexandrovFenchelStronglyIsomorphic` does not apply to them: `S_1` lies in the hyperplane `s(x) = 0`, since `t(y) = t(x) + 1 ≤ 1` forces `t(x) = 0`, so it has empty interior. For `0 < ε < 1` and incomparable `x, y`, the slices `S_ε` and `S_{1−ε}` are polytopes with nonempty interior and strongly isomorphic, since `S_c = (1 − c) S_0 + c S_1` (`orderSlice_minkowski`) and by [CP22, Lemma 6.18]. Their Minkowski combinations are again slices, `a S_ε + b S_{1−ε} = (a + b) S_{c″}` with `c″ = (aε + b(1 − ε))/(a + b)`, so their volume polynomial is known (`volume_orderSlice`, §VII.3). Its coefficients `V_i(ε)` are polynomials in `ε` with `V_i(0) = W_i`, the coefficients for `S_0` and `S_1`, and the inequality for every `ε ∈ (0, 1)` passes to `ε = 0` by continuity. This is the device of [CP22]'s proof, `A + εQ` with `Q = A + B`, up to scaling. The limit needs no monotonicity of mixed volumes here, because the coefficients are explicit polynomials in `ε`.
- **Whether more could be closed in this tranche.** Both proofs of the strongly isomorphic case work with mixed volumes of polytopes: [CP22] through the hyperbolicity of the mixed volume matrix (Theorem 6.15), [SvH19, §5] through a quadratic form on the support vectors of the polytopes. Mathlib has no mixed volumes (§VIII.9). Formalizing either proof would mean building that theory in Lean first; it was not attempted in this tranche.

## VIII.3 Proof architecture

`lean/docs/poset-shared-middle-budget.md` has the module table. The three new modules, all in `lean/MathProofs/PosetSharedMiddle/ACPP/`, are:

- `Subdivision` (imports Mathlib only):
  - `bernstein_coeff_eq` (moved from `KahnSaks`);
  - `subdivPoly m W`, the polynomial `∑_j C(m, j) W_j ((1 − ε) + ετ)^{m−j} (ε + (1 − ε)τ)^j` in `τ` with coefficients in `ℝ[ε]`, and `subdivCoeff m W ε i`, the value at `ε` of its coefficient of `τ^i`, divided by `C(m, i)`;
  - `map_subdivPoly`, `natDegree_linear_pow_le`, `natDegree_map_subdivPoly_le` and `eval_map_subdivPoly`, for `sum_subdivCoeff`: for `a ≠ 0`, `∑_i C(m, i) a^{m−i} b^i subdivCoeff m W ε i = ∑_j C(m, j) ((1 − ε)a + εb)^{m−j} (εa + (1 − ε)b)^j W_j`;
  - `subdivCoeff_zero` (`subdivCoeff m W 0 i = W i` for `i ≤ m`), `continuous_subdivCoeff` and `mul_le_sq_of_subdivCoeff`.
- `StronglyIsomorphic` (imports `AlexandrovFenchel`, `Subdivision` and Mathlib):
  - `vectorSpan_smul_add_smul`: for nonempty `s, t` and `a, b ≠ 0`, `vectorSpan (a • s + b • t) = vectorSpan s ⊔ vectorSpan t`;
  - `normalFace`, `normalFace_eq_sSup`, `normalFace_nonempty`, `normalFace_smul` and `normalFace_smul_add_smul`;
  - `StronglyIsomorphic` and `stronglyIsomorphic_smul_add_smul`;
  - `IsPolytope`, `IsPolytope.isConvexBody` and `IsPolytope.smul_add_smul`;
  - the relabelling of coordinates along a bijection `ι ≃ Fin n` (`LinearEquiv.funCongrLeft`): `image_smul_add_smul` (moved from `AlexandrovFenchel`), `volume_image_funCongrLeft`, `dotProduct_funCongrLeft`, `normalFace_image`, `finrank_vectorSpan_image`, `StronglyIsomorphic.image`, `IsPolytope.image` and `interior_image_nonempty`;
  - `AlexandrovFenchelStronglyIsomorphic`, its transfer to `ι → ℝ` (`AlexandrovFenchelStronglyIsomorphic.of_fintype`), `volume_smul_add_smul_pos` and `alexandrovFenchelStronglyIsomorphic_of_twoBodies`.
- `SlicePolytope` (imports `StronglyIsomorphic`, `SliceVolume` and Mathlib):
  - `exists_levelShift_mem`, `zeroOneSet`, `zeroOneSet_finite`, `mem_zeroOneSet_of_mem_extremePoints`, `orderSlice_eq_convexHull` and `isPolytope_orderSlice`;
  - `interior_orderSlice_nonempty` and `stronglyIsomorphic_orderSlice`;
  - `weightedMean_mem_Ioo` and `smul_orderSlice_add_smul`.

`KahnSaks` now imports `SlicePolytope` and `Defs` only. It adds `volume_smul_orderSlice_add_smul` and `ksLogConcave_of_alexandrovFenchelStronglyIsomorphic`; `pairSeq_mul_le_sq` now assumes `AlexandrovFenchelStronglyIsomorphic`; `slice_sum_eq_bernstein` is unchanged. `Main` adds `headline_of_alexandrovFenchelStronglyIsomorphic hAF := headline_of_logConcave (ksLogConcave_of_alexandrovFenchelStronglyIsomorphic hAF)` and proves `headline_of_alexandrovFenchel` from it. The earlier theorems of `Main` are kept unchanged. `lean/Mathproofs.lean`, the lakefile, the toolchain, the manifest and the workflow are unchanged; the lakefile builds every submodule of `MathProofs`, so it picks up the new modules.

The proofs (Section 16 of the paper has them in full):

- **Faces of Minkowski combinations** (`stronglyIsomorphic_smul_add_smul`). For `a, b > 0`, a point `ak + bl` with `k ∈ K` and `l ∈ L` maximizes `⟨u, ·⟩` on `aK + bL` exactly when `k` maximizes it on `K` and `l` on `L`, so `F(aK + bL, u) = aF(K, u) + bF(L, u)` (`normalFace_smul_add_smul`). If both faces are nonempty, `aff′ (aF + bG) = aff′ F + aff′ G` (`vectorSpan_smul_add_smul`), which does not depend on `a` and `b`; if one is empty, so are the faces of every such combination.
- **The slices are polytopes** (`orderSlice_eq_convexHull`, `isPolytope_orderSlice`). Let `c ∈ {0, 1}` and `s ∈ S_c` with a coordinate `v = s(z₀) ∈ (0, 1)`, and let `t = s^c`. For some `δ > 0` and all `|σ| ≤ δ`, moving all values of `t` equal to `v` by `σ` stays in `O_P` (`exists_levelShift_mem`). This is `(s + σd)^c` for the indicator function `d ≠ 0` of `{z : s(z) = v}`: at `y` it needs `t(y) = v` exactly when `s(x) = v`, which holds for `c = 0`, and for `c = 1` neither holds, because `t(x) = 0` and `t(y) = 1`. So `s` is the midpoint of `s ± δd ∈ S_c` and is not extreme, and the extreme points of `S_c` lie in the finite set of points with coordinates in `{0, 1}` (`mem_zeroOneSet_of_mem_extremePoints`, `zeroOneSet_finite`). By the Krein–Milman theorem (Mathlib's `closure_convexHull_extremePoints`), `S_c` is the closure of the convex hull of these points; that hull is compact, so `S_c` is the hull. If `y ≰ x`, these sets of points are nonempty (`0 ∈ S_0`, `upperIndicator y ∈ S_1`, §VII.3), and `S_c = (1 − c) S_0 + c S_1` is a polytope (`IsPolytope.smul_add_smul`).
- **Interiors** (`interior_orderSlice_nonempty`). `vol(S_c) > 0` by `volume_orderSlice` (§VII.3) and `a_1 > 0` (`pairSeq_one_pos`). A proper affine subspace is a null set, so the affine span of `S_c` is the whole space, and a convex set with this affine span has nonempty interior.
- **Strong isomorphism** (`stronglyIsomorphic_orderSlice`): from `stronglyIsomorphic_smul_add_smul` and `orderSlice_minkowski`.
- **Combinations of slices** (`smul_orderSlice_add_smul`, `volume_smul_orderSlice_add_smul`). For `a, b > 0` and `0 < c, c′ < 1`, `a S_c + b S_{c′} = (a + b) S_{c″}` with `c″ = (ac + bc′)/(a + b) ∈ (0, 1)` (`weightedMean_mem_Ioo`), by `orderSlice_minkowski` and the convexity of `S_0` and `S_1`. With `c = ε` and `c′ = 1 − ε` the volume is `(a + b)^m vol(S_{c″})`, which `volume_orderSlice` and `slice_sum_eq_bernstein` write as `∑_j C(m, j) ((1 − ε)a + εb)^{m−j} (εa + (1 − ε)b)^j W_j`, and `sum_subdivCoeff` writes in the form of the hypothesis.
- **Kahn–Saks** (`pairSeq_mul_le_sq`). If `i + 2 ≥ n`, then `a_{i+2} = 0`. Otherwise `m = n − 1 ≥ i + 2`. For each `ε ∈ (0, 1)`, `AlexandrovFenchelStronglyIsomorphic`, transferred to `ℝ^{P∖{y}}` (`AlexandrovFenchelStronglyIsomorphic.of_fintype`), applies to `S_ε` and `S_{1−ε}` with `V = subdivCoeff m W ε` and gives `V_{i−1}(ε) V_{i+1}(ε) ≤ V_i(ε)²`. `mul_le_sq_of_subdivCoeff` gives `W_{i−1} W_{i+1} ≤ W_i²`, which is `a_i a_{i+2} ≤ a_{i+1}²` multiplied by `(e(P)/m!)² > 0`. The inequality for `b` is the one for the pair `(y, x)`.

## VIII.4 Fresh build (final sources, empty output directory, warnings as errors)

The module list is the closure of `MathProofs.PosetSharedMiddle.Main` under its `MathProofs` imports, in dependency order, computed from the sources by `gen_order.py` (Appendix U, unchanged): Part VII's 49 modules and the three new ones. Every module was compiled with `lean -DwarningAsError=true -R . -o … -i …`, one at a time, into a new empty directory, on the sources of `83b6816aa` (log start `2026-12-11T01:51:26Z`, end `01:52:58Z`, 52 oleans). The `LEAN_PATH` holds the toolchain, Mathlib and its dependencies, and this directory; no other directory on it contains `MathProofs` oleans.

| Module | exit | wall | max RSS | source SHA-256 (prefix) |
|---|---|---|---|---|
| `PosetSharedMiddle/Statement` | 0 | 0.99 s | 2.16 GB | `95ef323ddb1c4031` |
| `MathProofs/PosetPairShuffle` | 0 | 1.84 s | 3.41 GB | `00b4895d1f46c3ff` |
| `PosetSharedMiddle/Extension` | 0 | 1.43 s | 3.37 GB | `6aaeafaba8286c13` |
| `PosetSharedMiddle/Imposed` | 0 | 1.43 s | 3.37 GB | `cbda6f0724a27dbb` |
| `PosetSharedMiddle/Chain` | 0 | 1.99 s | 3.38 GB | `85f9ab35613e2537` |
| `PosetSharedMiddle/Binomial` | 0 | 1.28 s | 2.26 GB | `98e46d8e4a20641b` |
| `PosetSharedMiddle/SharedMiddle` | 0 | 1.45 s | 3.34 GB | `bf455cee747e1ace` |
| `PosetSharedMiddle/MarkedPath` | 0 | 1.47 s | 3.38 GB | `cbd24ec039422490` |
| `PosetSharedMiddle/FirstVertex` | 0 | 1.27 s | 3.36 GB | `805184897e068ea1` |
| `PosetSharedMiddle/Margin` | 0 | 0.96 s | 2.24 GB | `142e6d9d1300d0d0` |
| `PosetSharedMiddle/Balance` | 0 | 1.35 s | 3.37 GB | `c37db6d06b264720` |
| `PosetSharedMiddle/ACPP/Expect` | 0 | 1.55 s | 3.39 GB | `352335474b90415b` |
| `PosetSharedMiddle/ACPP/Packed` | 0 | 4.58 s | 2.46 GB | `5698f96a9cfbf636` |
| `PosetSharedMiddle/ACPP/Defs` | 0 | 1.61 s | 3.39 GB | `212a9deca100574f` |
| `PosetSharedMiddle/ACPP/Swap` | 0 | 1.66 s | 3.40 GB | `91ab1980747bd741` |
| `PosetSharedMiddle/ACPP/Component` | 0 | 1.63 s | 3.43 GB | `415ba7c1ef187eb4` |
| `PosetSharedMiddle/ACPP/CaseD` | 0 | 3.94 s | 3.61 GB | `acccbef50f230734` |
| `PosetSharedMiddle/ACPP/Dual` | 0 | 1.34 s | 3.42 GB | `77c58f96f790df77` |
| `PosetSharedMiddle/ACPP/Structure` | 0 | 1.56 s | 3.56 GB | `c3cd5f3d62fc2d27` |
| `PosetSharedMiddle/ACPP/ChooseTriple` | 0 | 2.14 s | 3.54 GB | `9f7e232b4117ff5b` |
| `PosetSharedMiddle/ACPP/Displacement` | 0 | 2.67 s | 3.62 GB | `068807fd3d6bb45b` |
| `PosetSharedMiddle/ACPP/Theorem13` | 0 | 1.40 s | 3.53 GB | `2709f0fcdaee4019` |
| `PosetSharedMiddle/ACPP/CaseA` | 0 | 1.63 s | 3.43 GB | `3d56f2723700bdfa` |
| `PosetSharedMiddle/ACPP/PackedMono` | 0 | 3.52 s | 2.95 GB | `f17ce9447b202c70` |
| `PosetSharedMiddle/ACPP/CaseC` | 0 | 2.72 s | 3.59 GB | `314888e10879bc36` |
| `PosetSharedMiddle/ACPP/CaseDIneq` | 0 | 4.05 s | 3.63 GB | `b6269e0281fda5fa` |
| `PosetSharedMiddle/ACPP/ListExt` | 0 | 0.85 s | 1.77 GB | `06c88e37df7ede77` |
| `PosetSharedMiddle/ACPP/Fishburn` | 0 | 1.92 s | 2.34 GB | `9c65ab0077009109` |
| `PosetSharedMiddle/ACPP/Positions` | 0 | 1.12 s | 2.32 GB | `248fa533df60cca1` |
| `PosetSharedMiddle/ACPP/LinExtList` | 0 | 0.95 s | 2.17 GB | `2400d6f33bad58d5` |
| `PosetSharedMiddle/ACPP/CrossProduct` | 0 | 1.55 s | 3.43 GB | `c6d348ca9a7ac7eb` |
| `PosetSharedMiddle/ACPP/LogConcave` | 0 | 1.11 s | 1.95 GB | `d8ea3be2df12632c` |
| `PosetSharedMiddle/ACPP/CaseBIneq` | 0 | 3.63 s | 2.86 GB | `4381f80fb941db32` |
| `PosetSharedMiddle/ACPP/Shift` | 0 | 1.47 s | 3.39 GB | `23112cc0f6eb5ef9` |
| `PosetSharedMiddle/ACPP/PairSeq` | 0 | 1.84 s | 3.44 GB | `f4e5cbe67acf1004` |
| `PosetSharedMiddle/ACPP/Promotion` | 0 | 1.38 s | 3.41 GB | `8fdf30b86f12cfb1` |
| `PosetSharedMiddle/ACPP/Lemma23` | 0 | 1.65 s | 3.43 GB | `708459c9a9433748` |
| `PosetSharedMiddle/ACPP/KSSeq` | 0 | 1.19 s | 3.39 GB | `3c654bac734992f8` |
| `PosetSharedMiddle/ACPP/PackingSeq` | 0 | 2.41 s | 2.44 GB | `8acf8ac29c0d5aaa` |
| `PosetSharedMiddle/ACPP/Packing` | 0 | 1.39 s | 3.51 GB | `045213baea7792a3` |
| `PosetSharedMiddle/ACPP/CaseB` | 0 | 1.82 s | 3.51 GB | `b0b85bf3181119c8` |
| `PosetSharedMiddle/ACPP/KahnLinialSeq` | 0 | 1.32 s | 2.52 GB | `82702931caa95c54` |
| `PosetSharedMiddle/ACPP/KahnLinial` | 0 | 1.25 s | 3.41 GB | `fbb242d80eda8a97` |
| `PosetSharedMiddle/ACPP/AlexandrovFenchel` | 0 | 1.34 s | 2.96 GB | `98088dd717310913` |
| `PosetSharedMiddle/ACPP/ChainVolume` | 0 | 1.47 s | 3.02 GB | `c9c8c4677690bae1` |
| `PosetSharedMiddle/ACPP/OrderSlice` | 0 | 1.07 s | 2.26 GB | `f51d71a758b133cd` |
| `PosetSharedMiddle/ACPP/SliceVolume` | 0 | 1.99 s | 3.57 GB | `cf7867ab3fe8cffb` |
| `PosetSharedMiddle/ACPP/Subdivision` | 0 | 1.23 s | 2.46 GB | `3f61848adace934e` |
| `PosetSharedMiddle/ACPP/StronglyIsomorphic` | 0 | 1.43 s | 3.04 GB | `0981329f5f48273a` |
| `PosetSharedMiddle/ACPP/SlicePolytope` | 0 | 1.52 s | 3.56 GB | `e0b07a87696c8e3a` |
| `PosetSharedMiddle/ACPP/KahnSaks` | 0 | 1.80 s | 3.57 GB | `a30b101e8c86151a` |
| `PosetSharedMiddle/Main` | 0 | 1.31 s | 3.64 GB | `78d60592e0645a5e` |

All 52 sources are byte-identical to the blobs of `83b6816aa` (`tables8.py` compares each file with `git show 83b6816aa:lean/<path>`). The log records `HEAD` = `83b6816aa` and one uncommitted change under `lean/` (`git status --porcelain -- lean`): the documentation file `lean/docs/poset-shared-middle-budget.md` of the report commit, which is not compiled. The 45 modules that this lane did not change have the same hashes as in §VII.4. `ACPP/Defs`, `ACPP/AlexandrovFenchel`, `ACPP/KahnSaks` and `Main` changed as described in §VIII.3, and the three modules `Subdivision`, `StronglyIsomorphic` and `SlicePolytope` are new. The per-module logs contain no warning or error. Their only output is that of the two `#print axioms` commands in `PosetPairShuffle.lean` (PR #122), which list `[propext, Classical.choice, Quot.sound]`.

## VIII.5 Axiom audit

The driver `Audit318h.lean` (Appendix X, SHA-256 `09c94efcd68ca3865cd4100bdc2451581b9fe1f9fd515c358aa97c86d79cad17`) imports `MathProofs.PosetSharedMiddle.Main`. It prints:

- the axioms of all 38 new theorems of this lane and of 69 of the 70 declarations of `Audit318g.lean` (Appendix V), all but the removed `AlexandrovFenchelTwoBodies.of_fintype`;
- the types of 14 new theorems and of 19 of the 20 of Appendix V, all but that one;
- the definitions of the new hypothesis and of the notions it is stated with (`StronglyIsomorphic`, `normalFace`, `IsPolytope`), of `subdivPoly`, `subdivCoeff` and `zeroOneSet`, and the 14 definitions of Appendix V.

`#print axioms` follows dependencies transitively, so the line for `headline_of_alexandrovFenchelStronglyIsomorphic` covers every lemma that it uses. It was run against the oleans of §VIII.4:

```
$ systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 \
    env LEAN_PATH=<toolchain lib>:<Mathlib and its dependencies>:<oleans of §VIII.4> lean Audit318h.lean
```

Exit 0 (1.52 s, 3.62 GB). Output:

```
'PosetSharedMiddle.headline_of_alexandrovFenchelStronglyIsomorphic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.headline_of_alexandrovFenchel' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.alexandrovFenchelStronglyIsomorphic_of_twoBodies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.ksLogConcave_of_alexandrovFenchelStronglyIsomorphic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.ksLogConcave_of_alexandrovFenchel' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pairSeq_mul_le_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_smul_orderSlice_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.slice_sum_eq_bernstein' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.AlexandrovFenchelStronglyIsomorphic.of_fintype' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.volume_smul_add_smul_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bernstein_coeff_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.map_subdivPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.natDegree_linear_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.natDegree_map_subdivPoly_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.eval_map_subdivPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.sum_subdivCoeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.subdivCoeff_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.continuous_subdivCoeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.mul_le_sq_of_subdivCoeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.vectorSpan_smul_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.normalFace_eq_sSup' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.normalFace_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.normalFace_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.normalFace_smul_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.stronglyIsomorphic_smul_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsPolytope.isConvexBody' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsPolytope.smul_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.image_smul_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_image_funCongrLeft' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.dotProduct_funCongrLeft' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.normalFace_image' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.finrank_vectorSpan_image' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.StronglyIsomorphic.image' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsPolytope.image' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.interior_image_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.exists_levelShift_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.zeroOneSet_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.mem_zeroOneSet_of_mem_extremePoints' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.orderSlice_eq_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.isPolytope_orderSlice' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.interior_orderSlice_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.stronglyIsomorphic_orderSlice' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.weightedMean_mem_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.smul_orderSlice_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_orderSlice' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_orderSlice_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_sliceCell' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.sliceCell_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.sliceCell_eq_preimage' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.card_between' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.card_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_sliceExt_not_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.orderSlice_subset_union' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.sliceCell_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.orderSlice_minkowski' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.isCompact_orderSlice' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.convex_orderSlice' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.zero_mem_orderSlice_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.upperIndicator_mem_orderSlice_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_chainSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.sum_volume_chainSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_chainSet_equiv_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_not_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_eq_add_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.measurePreserving_shear' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_subtype_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.val_eq_lowerCount' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.kahnLinial_of_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.sum_le_one_sub_exp_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.exists_one_add_pow_le_exp_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.one_add_pow_le_exp_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsLCSeq.mul_sub_le_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_kahnLinial_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_kahnLinial_packing_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.ksPacking_of_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftCaseB_of_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.caseB_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.one_third_le_of_isLCSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.exists_one_add_pow_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pow_lt_of_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.exists_isPacked' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsPacked.seqHeight_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsPacked.seqHeight_le_of_isLCSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsLCSeq.sum_mul_le_sq_div' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsLCSeq.sum_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsLCSeq.mul_tail_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsLCSeq.le_geom' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.sum_mul_ge_of_le_geom' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.isLCSeq_pairSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pairSeq_succ_le_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.prob_promote' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.PromSteps.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.PromSteps.exists_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.LinExt.exists_moveRight' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pairSeq_noGap' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pairSeq_one_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pairSeq_two_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.sum_pairSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.height_sub_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.prob_succ_eq_prob_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_kahnLinial_packing_caseB' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_bft' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_cited' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftCaseDIneq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftCrossProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.components' depends on axioms: [propext, Classical.choice, Quot.sound]
headline_of_alexandrovFenchelStronglyIsomorphic : AlexandrovFenchelStronglyIsomorphic → Headline
ksLogConcave_of_alexandrovFenchelStronglyIsomorphic : AlexandrovFenchelStronglyIsomorphic → KSLogConcave
alexandrovFenchelStronglyIsomorphic_of_twoBodies : AlexandrovFenchelTwoBodies → AlexandrovFenchelStronglyIsomorphic
AlexandrovFenchelStronglyIsomorphic.of_fintype : AlexandrovFenchelStronglyIsomorphic →
  ∀ {ι : Type u_1} [inst : Fintype ι],
    1 ≤ Fintype.card ι →
      ∀ {K L : Set (ι → ℝ)},
        IsPolytope K →
          IsPolytope L →
            (interior K).Nonempty →
              (interior L).Nonempty →
                StronglyIsomorphic K L →
                  ∀ (V : ℕ → ℝ),
                    (∀ (a b : ℝ),
                        0 < a →
                          0 < b →
                            MeasureTheory.volume (a • K + b • L) =
                              ENNReal.ofReal
                                (∑ i ∈ Finset.range (Fintype.card ι + 1),
                                  ↑((Fintype.card ι).choose i) * a ^ (Fintype.card ι - i) * b ^ i * V i)) →
                      ∀ (i : ℕ), 1 ≤ i → i + 1 ≤ Fintype.card ι → V (i - 1) * V (i + 1) ≤ V i ^ 2
@pairSeq_mul_le_sq : ∀ {β : Type u_1} [inst : PartialOrder β] [inst_1 : Fintype β],
  AlexandrovFenchelStronglyIsomorphic →
    ∀ {x y : β}, Incomp x y → ∀ {i : ℕ}, 1 ≤ i → pairSeq x y i * pairSeq x y (i + 2) ≤ pairSeq x y (i + 1) ^ 2
@volume_smul_orderSlice_add_smul : ∀ {β : Type u_1} [inst : PartialOrder β] [inst_1 : Fintype β]
  [inst_2 : DecidableEq β] {x y : β} (hxy : x ≠ y) {m : ℕ},
  Fintype.card β = m + 1 →
    ∀ {ε : ℝ},
      0 < ε →
        ε < 1 →
          ∀ {a b : ℝ},
            0 < a →
              0 < b →
                MeasureTheory.volume (a • orderSlice hxy ε + b • orderSlice hxy (1 - ε)) =
                  ENNReal.ofReal
                    (∑ i ∈ Finset.range (m + 1),
                      ↑(m.choose i) * a ^ (m - i) * b ^ i *
                        subdivCoeff m (fun j => ↑(Nat.card (LinExt β)) * pairSeq x y (j + 1) / ↑m.factorial) ε i)
mul_le_sq_of_subdivCoeff : ∀ (m : ℕ) (W : ℕ → ℝ) {i : ℕ},
  1 ≤ i →
    i + 1 ≤ m →
      (∀ ε ∈ Set.Ioo 0 1, subdivCoeff m W ε (i - 1) * subdivCoeff m W ε (i + 1) ≤ subdivCoeff m W ε i ^ 2) →
        W (i - 1) * W (i + 1) ≤ W i ^ 2
sum_subdivCoeff : ∀ (m : ℕ) (W : ℕ → ℝ) (ε : ℝ) {a : ℝ},
  a ≠ 0 →
    ∀ (b : ℝ),
      ∑ i ∈ Finset.range (m + 1), ↑(m.choose i) * a ^ (m - i) * b ^ i * subdivCoeff m W ε i =
        ∑ j ∈ Finset.range (m + 1), ↑(m.choose j) * ((1 - ε) * a + ε * b) ^ (m - j) * (ε * a + (1 - ε) * b) ^ j * W j
subdivCoeff_zero : ∀ (m : ℕ) (W : ℕ → ℝ) {i : ℕ}, i ≤ m → subdivCoeff m W 0 i = W i
@stronglyIsomorphic_smul_add_smul : ∀ {ι : Type u_1} [inst : Fintype ι] (K L : Set (ι → ℝ)) {a b a' b' : ℝ},
  0 < a → 0 < b → 0 < a' → 0 < b' → StronglyIsomorphic (a • K + b • L) (a' • K + b' • L)
@isPolytope_orderSlice : ∀ {β : Type u_1} [inst : PartialOrder β] [Fintype β] [inst_2 : DecidableEq β] {x y : β}
  (hxy : x ≠ y), ¬y ≤ x → ∀ {c : ℝ}, 0 < c → c < 1 → IsPolytope (orderSlice hxy c)
@interior_orderSlice_nonempty : ∀ {β : Type u_1} [inst : PartialOrder β] [Fintype β] [inst_2 : DecidableEq β] {x y : β}
  (hxy : Incomp x y) {c : ℝ}, 0 < c → c < 1 → (interior (orderSlice ⋯ c)).Nonempty
@stronglyIsomorphic_orderSlice : ∀ {β : Type u_1} [inst : PartialOrder β] [inst_1 : Fintype β] [inst_2 : DecidableEq β]
  {x y : β} (hxy : x ≠ y) {c c' : ℝ},
  0 < c → c < 1 → 0 < c' → c' < 1 → StronglyIsomorphic (orderSlice hxy c) (orderSlice hxy c')
@orderSlice_eq_convexHull : ∀ {β : Type u_1} [inst : PartialOrder β] [Fintype β] [inst_2 : DecidableEq β] {x y : β}
  (hxy : x ≠ y) {c : ℝ},
  c = 0 ∨ c = 1 → orderSlice hxy c = (convexHull ℝ) (orderSlice hxy c ∩ zeroOneSet { z // z ≠ y })
headline_of_alexandrovFenchel : AlexandrovFenchelTwoBodies → Headline
ksLogConcave_of_alexandrovFenchel : AlexandrovFenchelTwoBodies → KSLogConcave
@bernstein_coeff_eq : ∀ {m : ℕ} {V W : ℕ → ℝ},
  (∀ c ∈ Set.Ioo 0 1,
      ∑ j ∈ Finset.range (m + 1), ↑(m.choose j) * (1 - c) ^ (m - j) * c ^ j * V j =
        ∑ j ∈ Finset.range (m + 1), ↑(m.choose j) * (1 - c) ^ (m - j) * c ^ j * W j) →
    ∀ j ≤ m, V j = W j
@volume_orderSlice : ∀ {β : Type u_1} [inst : PartialOrder β] [inst_1 : Fintype β] [inst_2 : DecidableEq β] {x y : β}
  (hxy : x ≠ y) {c : ℝ},
  0 < c →
    c < 1 →
      MeasureTheory.volume (orderSlice hxy c) =
        ENNReal.ofReal
          (↑(Nat.card (LinExt β)) *
            ∑ k ∈ Finset.Ico 1 (Fintype.card β), sliceCoeff (Fintype.card β) k c * pairSeq x y k)
@orderSlice_minkowski : ∀ {β : Type u_1} [inst : PartialOrder β] [inst_1 : DecidableEq β] {x y : β} (hxy : x ≠ y)
  {c : ℝ}, 0 < c → c < 1 → (1 - c) • orderSlice hxy 0 + c • orderSlice hxy 1 = orderSlice hxy c
@volume_chainSet : ∀ {ι : Type u_1} [inst : Fintype ι] {p : ι → ℕ},
  Function.Injective p →
    ∀ {S : Set ℝ},
      MeasurableSet S →
        MeasureTheory.volume (chainSet p S) = MeasureTheory.volume S ^ Fintype.card ι / ↑(Fintype.card ι).factorial
headline_of_logConcave : KSLogConcave → Headline
kahnLinial_of_logConcave : KSLogConcave → KahnLinial
@sum_le_one_sub_exp_mul : ∀ {a b : ℕ → ℝ},
  IsLCSeq a →
    IsLCSeq b →
      ∀ {N : ℕ},
        (∀ (i : ℕ), N ≤ i → a i = 0) →
          a 1 = b 1 →
            0 < a 1 →
              a 2 + b 2 ≤ a 1 + b 1 →
                ∑ i ∈ Finset.Ico 1 N, ↑i * b i ≤ ∑ i ∈ Finset.Ico 1 N, ↑i * a i →
                  ∑ i ∈ Finset.Ico 1 N, b i ≤
                    (1 - Real.exp (-1)) * (∑ i ∈ Finset.Ico 1 N, a i + ∑ i ∈ Finset.Ico 1 N, b i)
@exists_one_add_pow_le_exp_mul : ∀ {d : ℝ}, 0 < d → ∃ J, 0 < ↑J * d ∧ (1 + d) ^ J ≤ Real.exp 1 * (↑J * d)
headline_of_kahnLinial_logConcave : KahnLinial → KSLogConcave → Headline
headline_of_kahnLinial_packing_logConcave : KahnLinial → KSPacking → KSLogConcave → Headline
ksPacking_of_logConcave : KSLogConcave → KSPacking
bftCaseB_of_logConcave : KSLogConcave → BFTCaseB
@isLCSeq_pairSeq : ∀ {α : Type} [inst : PartialOrder α] [inst_1 : Fintype α],
  KSLogConcave → ∀ {x y : α}, Incomp x y → IsLCSeq (pairSeq x y)
@pairSeq_succ_le_add : ∀ {α : Type u_1} [inst : PartialOrder α] [inst_1 : Fintype α] {x y : α},
  Incomp x y → ∀ {i : ℕ}, 1 ≤ i → pairSeq x y (i + 1) ≤ pairSeq x y i + pairSeq x y (i + 2)
@exists_isPacked : ∀ {l : ℕ} {q u : ℝ}, 0 < q → 0 < u → u ≤ 1 → PackLevel l q u → ∃ a b, IsPacked q u a b
@IsPacked.seqHeight_le_of_isLCSeq : ∀ {q u : ℝ} {a' b' : ℕ → ℝ},
  IsPacked q u a' b' →
    ∀ {a b : ℕ → ℝ},
      IsLCSeq a →
        IsLCSeq b →
          ∀ {N : ℕ},
            (∀ (i : ℕ), N ≤ i → a i = 0) →
              (∀ (i : ℕ), N ≤ i → b i = 0) →
                ∑ i ∈ Finset.Ico 1 N, b i = q →
                  b 1 = q * u →
                    ∑ i ∈ Finset.Ico 1 N, a i + ∑ i ∈ Finset.Ico 1 N, b i = 1 →
                      a 1 = b 1 →
                        a 2 + b 2 ≤ a 1 + b 1 →
                          (∀ (i : ℕ), 1 ≤ i → a (i + 1) ≤ a i + a (i + 2)) →
                            seqHeight a' b' ≤ ∑ i ∈ Finset.Ico 1 N, ↑i * a i - ∑ i ∈ Finset.Ico 1 N, ↑i * b i
@one_third_le_of_isLCSeq : ∀ {a b : ℕ → ℝ},
  IsLCSeq a →
    IsLCSeq b →
      ∀ {N : ℕ},
        (∀ (i : ℕ), N ≤ i → b i = 0) →
          a 1 = b 1 →
            0 < b 1 →
              ∑ i ∈ Finset.Ico 1 N, a i + ∑ i ∈ Finset.Ico 1 N, b i = 1 →
                a 2 + b 2 ≤ a 1 + b 1 →
                  ∑ i ∈ Finset.Ico 1 N, ↑i * a i - ∑ i ∈ Finset.Ico 1 N, ↑i * b i ≤ 1 - 3 * b 1 + 2 * b 2 →
                    1 / 3 ≤ ∑ i ∈ Finset.Ico 1 N, b i
def PosetSharedMiddle.AlexandrovFenchelStronglyIsomorphic : Prop :=
∀ (n : ℕ),
  1 ≤ n →
    ∀ (K L : Set (Fin n → ℝ)),
      IsPolytope K →
        IsPolytope L →
          (interior K).Nonempty →
            (interior L).Nonempty →
              StronglyIsomorphic K L →
                ∀ (V : ℕ → ℝ),
                  (∀ (a b : ℝ),
                      0 < a →
                        0 < b →
                          MeasureTheory.volume (a • K + b • L) =
                            ENNReal.ofReal (∑ i ∈ Finset.range (n + 1), ↑(n.choose i) * a ^ (n - i) * b ^ i * V i)) →
                    ∀ (i : ℕ), 1 ≤ i → i + 1 ≤ n → V (i - 1) * V (i + 1) ≤ V i ^ 2
def PosetSharedMiddle.StronglyIsomorphic.{u_1} : {ι : Type u_1} → [Fintype ι] → Set (ι → ℝ) → Set (ι → ℝ) → Prop :=
fun {ι} [Fintype ι] K L =>
  ∀ (u : ι → ℝ),
    u ≠ 0 → Module.finrank ℝ ↥(vectorSpan ℝ (normalFace K u)) = Module.finrank ℝ ↥(vectorSpan ℝ (normalFace L u))
def PosetSharedMiddle.normalFace.{u_1} : {ι : Type u_1} → [Fintype ι] → Set (ι → ℝ) → (ι → ℝ) → Set (ι → ℝ) :=
fun {ι} [Fintype ι] K u => {x | x ∈ K ∧ ∀ y ∈ K, u ⬝ᵥ y ≤ u ⬝ᵥ x}
def PosetSharedMiddle.IsPolytope.{u_1} : {ι : Type u_1} → Set (ι → ℝ) → Prop :=
fun {ι} K => ∃ A, A.Finite ∧ A.Nonempty ∧ K = (convexHull ℝ) A
def PosetSharedMiddle.subdivPoly : ℕ → (ℕ → ℝ) → Polynomial (Polynomial ℝ) :=
fun m W =>
  ∑ j ∈ Finset.range (m + 1),
    Polynomial.C (Polynomial.C (↑(m.choose j) * W j)) *
        (Polynomial.C (1 - Polynomial.X) + Polynomial.C Polynomial.X * Polynomial.X) ^ (m - j) *
      (Polynomial.C Polynomial.X + Polynomial.C (1 - Polynomial.X) * Polynomial.X) ^ j
def PosetSharedMiddle.subdivCoeff : ℕ → (ℕ → ℝ) → ℝ → ℕ → ℝ :=
fun m W ε i => Polynomial.eval ε ((subdivPoly m W).coeff i) / ↑(m.choose i)
def PosetSharedMiddle.zeroOneSet.{u_1} : (ι : Type u_1) → Set (ι → ℝ) :=
fun ι => {s | ∀ (z : ι), s z = 0 ∨ s z = 1}
def PosetSharedMiddle.IsConvexBody.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [Module ℝ E] → [TopologicalSpace E] → Set E → Prop :=
fun {E} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] K => K.Nonempty ∧ IsCompact K ∧ Convex ℝ K
def PosetSharedMiddle.AlexandrovFenchelTwoBodies : Prop :=
∀ (n : ℕ),
  1 ≤ n →
    ∀ (K L : Set (Fin n → ℝ)),
      IsConvexBody K →
        IsConvexBody L →
          ∃ V,
            (∀ (a b : ℝ),
                0 < a →
                  0 < b →
                    MeasureTheory.volume (a • K + b • L) =
                      ENNReal.ofReal (∑ i ∈ Finset.range (n + 1), ↑(n.choose i) * a ^ (n - i) * b ^ i * V i)) ∧
              ∀ (i : ℕ), 1 ≤ i → i + 1 ≤ n → V (i - 1) * V (i + 1) ≤ V i ^ 2
def PosetSharedMiddle.orderPolytope.{u_1} : (β : Type u_1) → [PartialOrder β] → Set (β → ℝ) :=
fun β [PartialOrder β] => {t | (∀ (z w : β), z < w → t z ≤ t w) ∧ ∀ (z : β), t z ∈ Set.Icc 0 1}
def PosetSharedMiddle.orderSlice.{u_1} : {β : Type u_1} →
  [PartialOrder β] → [DecidableEq β] → {x y : β} → x ≠ y → ℝ → Set ({ z // z ≠ y } → ℝ) :=
fun {β} [PartialOrder β] [DecidableEq β] {x y} hxy c => {s | sliceExt hxy c s ∈ orderPolytope β}
def PosetSharedMiddle.sliceExt.{u_1} : {β : Type u_1} →
  [DecidableEq β] → {x y : β} → x ≠ y → ℝ → ({ z // z ≠ y } → ℝ) → β → ℝ :=
fun {β} [DecidableEq β] {x y} hxy c s z => if h : z = y then s ⟨x, hxy⟩ + c else s ⟨z, h⟩
def PosetSharedMiddle.Headline : Prop :=
∀ (D : ℕ),
  4 ≤ D →
    ∀ (α : Type) [inst : PartialOrder α] [inst_1 : Fintype α],
      (∃ x y, Incomp x y) → IsThin α D → c0 + 1 / (12 * ↑(F D)) < balance α
def PosetSharedMiddle.KSLogConcave : Prop :=
∀ (β : Type) [inst : PartialOrder β] [inst_1 : Fintype β] (x y : β),
  Incomp x y →
    ∀ (i : ℕ),
      1 ≤ i →
        ((prob fun L => ↑(↑L y) = ↑(↑L x) + i) * prob fun L => ↑(↑L y) = ↑(↑L x) + (i + 2)) ≤
            (prob fun L => ↑(↑L y) = ↑(↑L x) + (i + 1)) ^ 2 ∧
          ((prob fun L => ↑(↑L x) = ↑(↑L y) + i) * prob fun L => ↑(↑L x) = ↑(↑L y) + (i + 2)) ≤
            (prob fun L => ↑(↑L x) = ↑(↑L y) + (i + 1)) ^ 2
def PosetSharedMiddle.KahnLinial : Prop :=
∀ (β : Type) [inst : PartialOrder β] [inst_1 : Fintype β] (x y : β),
  x ≠ y → height x ≤ height y → (prob fun L => L.Before y x) ≤ 1 - Real.exp (-1)
def PosetSharedMiddle.KSPacking : Prop :=
∀ (β : Type) [inst : PartialOrder β] [inst_1 : Fintype β] (x y : β),
  Incomp x y →
    (prob fun L => L.Before y x) ≤ 67 / 242 →
      ∃ a b,
        IsPacked (prob fun L => L.Before y x) ((prob fun L => ↑(↑L x) = ↑(↑L y) + 1) / prob fun L => L.Before y x) a b ∧
          seqHeight a b ≤ height y - height x
def PosetSharedMiddle.BFTCaseB : Prop :=
∀ (β : Type) [inst : PartialOrder β] [inst_1 : Fintype β] (x y z : β),
  IsBFTTriple x y z → CaseB x y z → 1 / 3 ≤ prob fun L => L.Before y x
def PosetSharedMiddle.pairSeq.{u} : {α : Type u} → [PartialOrder α] → [Fintype α] → α → α → ℕ → ℝ :=
fun {α} [PartialOrder α] [Fintype α] x y i => prob fun L => ↑(↑L y) = ↑(↑L x) + i
structure PosetSharedMiddle.IsLCSeq (f : ℕ → ℝ) : Prop
number of parameters: 1
fields:
  PosetSharedMiddle.IsLCSeq.nonneg : ∀ (i : ℕ), 0 ≤ f i
  PosetSharedMiddle.IsLCSeq.logConcave : ∀ (i : ℕ), 1 ≤ i → f i * f (i + 2) ≤ f (i + 1) ^ 2
  PosetSharedMiddle.IsLCSeq.noGap : ∀ (i : ℕ), 1 ≤ i → f i = 0 → f (i + 1) = 0
constructor:
  PosetSharedMiddle.IsLCSeq.mk {f : ℕ → ℝ} (nonneg : ∀ (i : ℕ), 0 ≤ f i)
    (logConcave : ∀ (i : ℕ), 1 ≤ i → f i * f (i + 2) ≤ f (i + 1) ^ 2)
    (noGap : ∀ (i : ℕ), 1 ≤ i → f i = 0 → f (i + 1) = 0) : IsLCSeq f
def PosetSharedMiddle.prob.{u} : {α : Type u} →
  [inst : PartialOrder α] → [inst_1 : Fintype α] → (LinExt α → Prop) → ℝ :=
fun {α} [PartialOrder α] [Fintype α] E => ↑(Nat.card { L // E L }) / ↑(Nat.card (LinExt α))
def PosetSharedMiddle.LinExt.{u} : (α : Type u) → [PartialOrder α] → [Fintype α] → Type u :=
fun α [PartialOrder α] [Fintype α] => { r // StrictMono ⇑r }
```

All 107 declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. The 14 definitions printed both here and in §VII.5 are byte for byte identical in the two outputs, and so are the types of the 19 theorems checked in both. `AlexandrovFenchelStronglyIsomorphic`, `StronglyIsomorphic`, `normalFace`, `IsPolytope`, `subdivPoly`, `subdivCoeff` and `zeroOneSet` are printed for the first time.

## VIII.6 Source scan (forbidden constructs) and names

```
$ grep -rnw "sorry\|admit\|native_decide" lean/MathProofs/PosetSharedMiddle/
$ grep -rnE "^\s*(axiom|unsafe|@\[implemented_by|@\[extern)" lean/MathProofs/PosetSharedMiddle/
$ grep -rnw "sorry\|admit\|native_decide" lean/MathProofs/PosetPairShuffle.lean
```

No match; each exits 1. The new modules contain no `set_option`.

The name check of §V.6 (`gen_names.py` and `Clash.lean`, Appendix P, both unchanged) now lists 728 declarations (`names.txt` SHA-256 `717f7c66b487a35cd77bdc6551e3b857e565c6418ab4e72dd21e296dfe60f691`). These are the 684 of §VII.6, less `AlexandrovFenchelTwoBodies.of_fintype` and the entries of the two moved theorems under their old files, plus 47 entries: `Subdivision` 11, `StronglyIsomorphic` 23 and `SlicePolytope` 10 (the moved theorems among them), two new theorems of `KahnSaks` and one of `Main`. Against the oleans of §VIII.4 the check exits 0 (1.39 s) and prints:

```
ROOT CLASH: DependsOn Statement.lean
checked 728 names
```

The only match is `DependsOn` (`Statement.lean`), as in §V.6. None of the new names (`subdivPoly`, `subdivCoeff`, `normalFace`, `StronglyIsomorphic`, `IsPolytope`, `zeroOneSet`, …) is a root-level name.

## VIII.7 Independent kernel replay (`leanchecker`)

The command of §I.6 (`MemoryMax=4G`, `timeout 600`), against the oleans of §VIII.4, for all 52 modules and a control (log start `2026-12-11T01:53:06Z`, end `01:54:15Z`):

| Module | exit | wall | max RSS |
|---|---|---|---|
| `MathProofs.PosetSharedMiddle.Statement` | 0 | 1.48 s | 1.84 GB |
| `MathProofs.PosetPairShuffle` | 0 | 1.47 s | 2.98 GB |
| `MathProofs.PosetSharedMiddle.Extension` | 0 | 1.29 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.Imposed` | 0 | 1.28 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.Chain` | 0 | 1.33 s | 2.98 GB |
| `MathProofs.PosetSharedMiddle.Binomial` | 0 | 1.16 s | 1.90 GB |
| `MathProofs.PosetSharedMiddle.SharedMiddle` | 0 | 1.28 s | 2.98 GB |
| `MathProofs.PosetSharedMiddle.MarkedPath` | 0 | 1.29 s | 2.98 GB |
| `MathProofs.PosetSharedMiddle.FirstVertex` | 0 | 1.30 s | 2.97 GB |
| `MathProofs.PosetSharedMiddle.Margin` | 0 | 1.05 s | 1.90 GB |
| `MathProofs.PosetSharedMiddle.Balance` | 0 | 1.27 s | 2.98 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Expect` | 0 | 1.31 s | 2.98 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Packed` | 0 | 1.22 s | 2.07 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Defs` | 0 | 1.28 s | 2.99 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Swap` | 0 | 1.35 s | 2.98 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Component` | 0 | 1.39 s | 3.00 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseD` | 0 | 1.50 s | 3.10 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Dual` | 0 | 1.28 s | 3.00 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Structure` | 0 | 1.38 s | 3.08 GB |
| `MathProofs.PosetSharedMiddle.ACPP.ChooseTriple` | 0 | 1.38 s | 3.09 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Displacement` | 0 | 1.52 s | 3.09 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Theorem13` | 0 | 1.31 s | 3.09 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseA` | 0 | 1.34 s | 3.00 GB |
| `MathProofs.PosetSharedMiddle.ACPP.PackedMono` | 0 | 1.42 s | 2.42 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseC` | 0 | 1.38 s | 3.09 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseDIneq` | 0 | 2.20 s | 3.09 GB |
| `MathProofs.PosetSharedMiddle.ACPP.ListExt` | 0 | 0.92 s | 1.47 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Fishburn` | 0 | 1.22 s | 1.97 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Positions` | 0 | 1.06 s | 1.97 GB |
| `MathProofs.PosetSharedMiddle.ACPP.LinExtList` | 0 | 1.04 s | 1.85 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CrossProduct` | 0 | 1.30 s | 3.01 GB |
| `MathProofs.PosetSharedMiddle.ACPP.LogConcave` | 0 | 1.04 s | 1.61 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseBIneq` | 0 | 1.26 s | 2.43 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Shift` | 0 | 1.43 s | 2.98 GB |
| `MathProofs.PosetSharedMiddle.ACPP.PairSeq` | 0 | 1.58 s | 2.98 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Promotion` | 0 | 1.38 s | 2.98 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Lemma23` | 0 | 1.43 s | 2.98 GB |
| `MathProofs.PosetSharedMiddle.ACPP.KSSeq` | 0 | 1.27 s | 3.00 GB |
| `MathProofs.PosetSharedMiddle.ACPP.PackingSeq` | 0 | 1.20 s | 2.06 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Packing` | 0 | 1.29 s | 3.08 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseB` | 0 | 1.39 s | 3.09 GB |
| `MathProofs.PosetSharedMiddle.ACPP.KahnLinialSeq` | 0 | 1.09 s | 2.16 GB |
| `MathProofs.PosetSharedMiddle.ACPP.KahnLinial` | 0 | 1.27 s | 3.00 GB |
| `MathProofs.PosetSharedMiddle.ACPP.AlexandrovFenchel` | 0 | 1.19 s | 2.60 GB |
| `MathProofs.PosetSharedMiddle.ACPP.ChainVolume` | 0 | 1.22 s | 2.60 GB |
| `MathProofs.PosetSharedMiddle.ACPP.OrderSlice` | 0 | 1.05 s | 1.89 GB |
| `MathProofs.PosetSharedMiddle.ACPP.SliceVolume` | 0 | 1.41 s | 3.10 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Subdivision` | 0 | 1.12 s | 2.10 GB |
| `MathProofs.PosetSharedMiddle.ACPP.StronglyIsomorphic` | 0 | 1.26 s | 2.62 GB |
| `MathProofs.PosetSharedMiddle.ACPP.SlicePolytope` | 0 | 1.36 s | 3.10 GB |
| `MathProofs.PosetSharedMiddle.ACPP.KahnSaks` | 0 | 1.36 s | 3.13 GB |
| `MathProofs.PosetSharedMiddle.Main` | 0 | 1.34 s | 3.21 GB |
| `MathProofs.PosetSharedMiddle.NoSuchModule` | 1 | 0.54 s | 0.13 GB |

All 52 modules exit 0; the largest RSS was 3.21 GB. The control, a module that does not exist, exits 1 with `uncaught exception: Could not find any oleans for: MathProofs.PosetSharedMiddle.NoSuchModule`, so a module that was not checked cannot pass silently.

## VIII.8 Negative control and continuous integration

`Neg318h.lean` (Appendix Y, SHA-256 `ea14c085ee4c995f946858a0d03c46fad05212b8494c29ea0b5a51d6444d2d86`) postulates `AlexandrovFenchelStronglyIsomorphic` as an axiom, proves it a second time with `sorry`, and derives `Headline` from each with `headline_of_alexandrovFenchelStronglyIsomorphic`. Same command as §VIII.5; exit 0 (1.10 s, 3.61 GB). Output:

```
Neg318h.lean:6:8: warning: declaration uses `sorry`
'neg_headline' depends on axioms: [neg_alexandrovFenchelSI, propext, Classical.choice, Quot.sound]
'neg_headline_sorry' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_alexandrovFenchelStronglyIsomorphic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

So a postulated or `sorry`-proved hypothesis shows up in `#print axioms`, and `headline_of_alexandrovFenchelStronglyIsomorphic` itself uses neither.

**Continuous integration.** The same workflow as §I.8. Every push of this lane passed, on both events.

| Commit | Event | Run | Conclusion | Created → updated (UTC) |
|---|---|---|---|---|
| `8b90bfdaa` (Part VII's last) | push | [48684750491](https://github.com/derekblair/math-proofs/actions/runs/48684750491) | success | 2026-12-11 00:48:09 → 00:50:35 |
| `8b90bfdaa` | pull_request | [48684757601](https://github.com/derekblair/math-proofs/actions/runs/48684757601) | success | 2026-12-11 00:48:12 → 00:50:30 |
| `83b6816aa` (final Lean sources) | push | [48693406313](https://github.com/derekblair/math-proofs/actions/runs/48693406313) | success | 2026-12-11 01:50:36 → 01:53:51 |
| `83b6816aa` | pull_request | [48693412326](https://github.com/derekblair/math-proofs/actions/runs/48693412326) | success | 2026-12-11 01:50:38 → 02:21:47 |

The logs of the two runs on `83b6816aa` were downloaded with `gh run view <run> --log` and checked with `logcheck8.py` (Appendix Z) against the module list of §VIII.4. `logcheck8.py` is `logcheck5.py` (Appendix Q) with one change. Lake prints `Built <module> (<time>)` for a module that it compiles, `Replayed <module>`, without a time, for a module whose olean is up to date and has messages to replay, and nothing for a module that is up to date and has none. `logcheck5.py` counts only the lines with a time; `logcheck8.py` counts both kinds and lists the modules with no line.

- The pull_request run found no Lake cache for its key (`Cache not found for input keys: lake-Linux-X64-…`) and compiled all 52 modules. `logcheck8.py` reports 52 built, none replayed and none without a line, and `logcheck5.py` reports 52 of 52.
- The push run restored the Lake cache that the CI of `8b90bfdaa` had saved (`Cache hit for restore-key: lake-Linux-X64-…-8b90bfdaaef493ad131428482044124b223de5e8`), which is why it took three minutes. It compiled 22 modules: the seven that this lane changed or added, and the 15 that import one of them, directly or through other modules (`CaseA`, `CaseB`, `CaseC`, `CaseD`, `CaseDIneq`, `ChooseTriple`, `Component`, `CrossProduct`, `Displacement`, `Dual`, `KSSeq`, `KahnLinial`, `Packing`, `Structure`, `Theorem13`). These 22 are exactly the modules that the import graph makes depend on the changes. It replayed 19 modules and printed no line for the other 11, whose oleans are up to date and have no messages. `logcheck5.py` alone would have reported 22 of 52.

In both logs:

- the build step ends with `Build completed successfully (18630 jobs).`;
- there is no `declaration uses 'sorry'` and no `error:`;
- on the files of the PR there are only two kinds of line:
  - Lake's repository-wide module-system notice (§I.8), on exactly the 26 modules that import Mathlib directly: the 24 of §VII.8 less `ACPP/KahnSaks`, which now imports only modules of this repository, plus the three new modules;
  - the `info:` lines of the two `#print axioms` commands in `PosetPairShuffle.lean` (PR #122), which list `[propext, Classical.choice, Quot.sound]`.

The commit that adds this Part VIII changes no Lean file, so its own CI runs are not listed.

## VIII.9 What Mathlib provides

Over the `Mathlib/` sources at `56a005855ea1`, the searches of §VII.9 give the same results:

- `grep -rlni "Aleksandrov\|Alexandrov.Fenchel\|mixedVolume\|mixed volume\|Lorentzian"` finds nothing (exit 1);
- `grep -rli "Alexandrov"` finds eight files, all under `Mathlib/Topology/`;
- `grep -rln "Brunn"` finds only `Analysis/Convex/Intrinsic.lean`, where it is a bibliography entry.

`grep -rln "strongly isomorphic\|StronglyIsomorphic\|normal fan\|normalFan"` finds nothing either (exit 1). Mathlib has the Krein–Milman theorem (`closure_convexHull_extremePoints`, `Analysis/Convex/KreinMilman.lean`), convex hulls, vector spans and their dimensions, the nonempty interior of a convex set whose affine span is the whole space, the nullity of proper affine subspaces, and polynomials as continuous functions. These are all that §VIII.3 uses beyond §VII.3. But Mathlib has no mixed volumes and no Alexandrov–Fenchel inequality, so `AlexandrovFenchelStronglyIsomorphic` cannot be discharged from Mathlib as it stands.

## VIII.10 Paper

`preprints/poset-shared-middle-budget/paper.tex`: Section 16 is now "The Kahn–Saks inequality from the Alexandrov–Fenchel inequality". It has:

- Definition 16.1 (`AlexandrovFenchelTwoBodies`) and Lemma 16.2 (Bernstein coefficients, moved up);
- a paragraph on polytopes, faces, their dimensions and strong isomorphism, with the sources of §VIII.2; Definition 16.3 (`AlexandrovFenchelStronglyIsomorphic`), followed by its relation to [CP22, §6.5] and the `max(0, ·)` form of the Lean statement; Lemma 16.4 (`alexandrovFenchelStronglyIsomorphic_of_twoBodies`), and the relabelling of coordinates;
- Lemmas 16.5 and 16.6 and Theorem 16.7 (the slices, chains and slice volumes of Part VII), unchanged;
- a paragraph on why the hypothesis is applied to `S_ε` and `S_{1−ε}`, and Lemmas 16.8 (the slices are polytopes), 16.9 (interiors), 16.10 ([CP22, Lemma 6.18]), 16.11 (the coefficients `V_i(ε)`) and 16.12 (combinations of slices);
- Theorem 16.13 (`pairSeq_mul_le_sq`), Corollary 16.14 (the margin from Definition 16.3, or from Definition 16.1) and Remark 16.15 (the gap, as in §VIII.11).

The abstract, the list of results, "What Lean proves" and "What is not claimed" are updated to match: the margin is proved from the Alexandrov–Fenchel inequality for two strongly isomorphic polytopes with nonempty interior, that inequality is not formalized, and so the margin is not formally proved. The bibliography gains [SvH19], and the PDF subject names the new hypothesis. The rows for Section 16 move to a third table in Section 17, with rows for Definitions 16.1 and 16.3 and for every lemma, theorem and corollary of the section. The source is ASCII.

Two more changes concern the rest of the paper:

- The row of Lemma 3.2 named `card_imposed_eq`, `incompDeg_up_le` and `incompDeg_up_b_add_le`, which do not exist at the root of the namespace; the theorems are `Imposed.card_imposed_eq`, `Imposed.incompDeg_up_le` and `Imposed.incompDeg_up_b_add_le`, and the row now says so. The error dates from the paper of Part I (`7f5625702`) and was found by the name audit below.
- The macro for Lean names now allows a line break after an underscore, without a hyphen, where no other break is possible. In the text of pp. 1–15 the only break it adds is on p. 3.

Built in `preprints/poset-shared-middle-budget/` with

```
$ SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --untrusted paper.tex > out.txt 2>&1
```

(Tectonic 0.17.0 with its offline cache, as in §I.12; nothing was downloaded): exit 0, 25 pages (22 before). Its standard output, which lists the warnings of every TeX pass (§V.10), has no line with `warning`. A second build of the same source in a scratch directory, with `--keep-logs`, gave a byte-identical PDF, no `warning` line, and no `LaTeX Warning`, overfull or underfull box in its `paper.log`. Diagnostic builds before the final one found these warnings, all fixed before the final build:

- theorem headers 21–96 pt too wide, from long Lean names in their attributions, and underfull lines next to long names: fixed by citing some names in the proofs instead of the headers, and by the line breaks after underscores;
- the second table too tall for its page ("Float too large for page by 146.26pt", only in `paper.log`), with two `xdvipdfmx` warnings "Annotation out of page boundary" that it caused, and one table 7 pt too wide: fixed by moving the rows of Section 16 to a third table.

`paper.tex` SHA-256 `dcd303899308513f71953b6e90c1aa8e384881d386870e71fb07aca67bc102f4`, `paper.pdf` SHA-256 `da9a6f997482b19117e989cf196c9875edefd335558009afc478210af95532ed`.

Pages read: the PDF of the last diagnostic build was rendered with `pdftoppm -r 70`, and pp. 1, 3, 16–21, 24 and 25 were read. The final PDF differs from it in text (`pdftotext -layout`, page by page) only on p. 21 (the sentence on axioms) and p. 22 (the row of Lemma 3.2), and its pp. 2, 22 and 23 were rendered and read. Compared with the PDF of Part VII, the text of pp. 8–15 is identical, and pp. 1–7 differ only by the new abstract and results, the reflowed lines and citation numbers that follow from them, and the line break of p. 3. Section 16 is on pp. 16–20, Section 17 on pp. 21–24 and the references on p. 25. Pages 1, 3 and 21 say that the margin is not formally proved. No line runs into the margin on the pages read.

**Names in the paper.** `paper_names.py` (Appendix Z) collects the argument of every `\lean{…}` after `\begin{document}`, leaves out module names, formulas, paths and the names of axioms, tactics and tools, and writes one `#print axioms` line per name. The 178 names (`Paper318h.lean`, SHA-256 `ea0ca9443732c75d54037982ea1f5ae25af741322614ecdcce3083e299d0e59b`) all resolve against the oleans of §VIII.4 (same command as §VIII.5; exit 0, 1.54 s; output SHA-256 `2bcd9ca5baeef17f9c74d4b78af3f338b07a04bb14840ce8b11c3098d2bdcc2c`): 176 depend on `[propext, Classical.choice, Quot.sound]`, and the definitions `Imposed` and `F_four` on no axioms. A first check, of the names in the tables before the fix above, found the three names of the row of Lemma 3.2 unknown and every other name resolved.

## VIII.11 The exact remaining gap

`Headline` follows from one statement (`headline_of_alexandrovFenchelStronglyIsomorphic`), stated in `ACPP/StronglyIsomorphic.lean` and printed in §VIII.5:

- `AlexandrovFenchelStronglyIsomorphic`, the Alexandrov–Fenchel inequality for two strongly isomorphic polytopes with nonempty interior, for given coefficients (§VIII.2). For every `n ≥ 1`, all strongly isomorphic polytopes `K, L ⊆ ℝⁿ` with nonempty interior, and all reals `V_0, …, V_n` with `vol(aK + bL) = ∑_i C(n, i) a^{n−i} b^i V_i` for all `a, b > 0`:
  - `V_{i−1} V_{i+1} ≤ V_i²` for `1 ≤ i ≤ n − 1`.

This is a case of [CP22, Thm 6.2], a classical theorem with published proofs. A formal proof along [CP22, §6] would need, in Lean:

- mixed volumes of polytopes and the basic properties that [CP22, §6.2] collects, and the identification of the given `V_i` with the mixed volumes `V(K[n − i], L[i])`, that is, Minkowski's theorem for these polytopes, which [CP22] cites without proof ("We will not prove Minkowski's theorem which is elementary and well presented in a number of textbooks", §6.1);
- [CP22, Thm 6.15] for simple strongly isomorphic polytopes, proved by induction on the dimension with the combinatorial atlas, from the Brunn–Minkowski inequality in the plane (Lemma 6.17, Theorem 6.16 and §6.6); [SvH19, Thm 5.2] is another proof of this case;
- the passage from simple to all strongly isomorphic polytopes with nonempty interior, by [CP22]'s perturbation and a limit that uses the monotonicity of mixed volumes, whose details [CP22] omits.

Mathlib at the pinned commit has none of this (§VIII.9). It is a substantial project in convex geometry, outside the scope of this PR, and it was not attempted in this tranche.

Compared with §VII.11:

- `KSLogConcave` and `Headline` are now proved from `AlexandrovFenchelStronglyIsomorphic` (`ksLogConcave_of_alexandrovFenchelStronglyIsomorphic`, `headline_of_alexandrovFenchelStronglyIsomorphic`), and `AlexandrovFenchelTwoBodies` is no longer a hypothesis of the headline.
- The earlier forms remain proved, with the same statements: `headline_of_alexandrovFenchel` from `AlexandrovFenchelTwoBodies`, `headline_of_logConcave`, `headline_of_kahnLinial_logConcave`, `headline_of_kahnLinial_packing_logConcave`, `headline_of_kahnLinial_packing_caseB`, `headline_of_bft` and `headline_of_cited`.
- As a formula, `AlexandrovFenchelStronglyIsomorphic` is weaker than `AlexandrovFenchelTwoBodies`, which implies it (`alexandrovFenchelStronglyIsomorphic_of_twoBodies`, kernel-checked). It asserts strictly less: the bodies are restricted to strongly isomorphic polytopes with nonempty interior, and the coefficients are given, not asserted to exist. The converse is not derived here; it would need Minkowski's theorem and the approximation of convex bodies by polytopes. Both are classical theorems, so this compares what each asserts and what is derived from what, not whether one could fail while the other holds.
- What remains unformalized is strictly smaller. Part VII left Minkowski's theorem and the Alexandrov–Fenchel inequality for two convex bodies. Of [CP22]'s proof of the inequality, the approximation of convex bodies by polytopes is no longer needed, because the slices are polytopes, and the reduction to strongly isomorphic polytopes ([CP22, Lemma 6.18] and a limit) is kernel-checked for the slices. Minkowski's theorem is no longer assumed for convex bodies; a proof along [CP22] would still need it for the polytopes concerned, as listed above.
- The brief asks for a strictly smaller explicit hypothesis. This one is: a special case of `AlexandrovFenchelTwoBodies`, with the implication kernel-checked, from which Lean derives `Headline`.

## VIII.12 Files changed by this lane

- `lean/MathProofs/PosetSharedMiddle/ACPP/` (new): `Subdivision`, `StronglyIsomorphic`, `SlicePolytope`.
- `lean/MathProofs/PosetSharedMiddle/ACPP/KahnSaks.lean`: as in §VIII.3.
- `lean/MathProofs/PosetSharedMiddle/ACPP/AlexandrovFenchel.lean`: `image_smul_add_smul` moved out and `AlexandrovFenchelTwoBodies.of_fintype` removed; docstrings.
- `lean/MathProofs/PosetSharedMiddle/ACPP/Defs.lean`: docstrings only.
- `lean/MathProofs/PosetSharedMiddle/Main.lean`: adds `headline_of_alexandrovFenchelStronglyIsomorphic` and proves `headline_of_alexandrovFenchel` from it; updates the module docstring.
- `CONTENTS.md`: the #318 entry names `headline_of_alexandrovFenchelStronglyIsomorphic` and the remaining case of the Alexandrov–Fenchel inequality, and lists among the results proved that the slices are polytopes with nonempty interior, any two of them strongly isomorphic.
- `lean/docs/poset-shared-middle-budget.md`, `preprints/poset-shared-middle-budget/paper.tex` and `paper.pdf`, and `VERIFY-318.md` (this Part VIII, its row in the verdict history, and the note that Part VIII supersedes Part VII).

The scratchpad scripts `fresh-build.sh`, `leanchecker-all.sh`, `audit.sh`, `clash.sh` and `tables8.py` are those of Part VII with the paths, file names and module counts changed. `gen_order.py` (Appendix U), `gen_names.py` and `Clash.lean` (Appendix P) and `logcheck5.py` (Appendix Q) are unchanged. `paper_names.py`, `logcheck8.py` and `strip_comments.py` are new (Appendix Z).

## Appendix X: `Audit318h.lean` (SHA-256 `09c94efcd68ca3865cd4100bdc2451581b9fe1f9fd515c358aa97c86d79cad17`)

```lean
import MathProofs.PosetSharedMiddle.Main
open PosetSharedMiddle
#print axioms headline_of_alexandrovFenchelStronglyIsomorphic
#print axioms headline_of_alexandrovFenchel
#print axioms alexandrovFenchelStronglyIsomorphic_of_twoBodies
#print axioms ksLogConcave_of_alexandrovFenchelStronglyIsomorphic
#print axioms ksLogConcave_of_alexandrovFenchel
#print axioms pairSeq_mul_le_sq
#print axioms volume_smul_orderSlice_add_smul
#print axioms slice_sum_eq_bernstein
#print axioms AlexandrovFenchelStronglyIsomorphic.of_fintype
#print axioms volume_smul_add_smul_pos
#print axioms bernstein_coeff_eq
#print axioms map_subdivPoly
#print axioms natDegree_linear_pow_le
#print axioms natDegree_map_subdivPoly_le
#print axioms eval_map_subdivPoly
#print axioms sum_subdivCoeff
#print axioms subdivCoeff_zero
#print axioms continuous_subdivCoeff
#print axioms mul_le_sq_of_subdivCoeff
#print axioms vectorSpan_smul_add_smul
#print axioms normalFace_eq_sSup
#print axioms normalFace_nonempty
#print axioms normalFace_smul
#print axioms normalFace_smul_add_smul
#print axioms stronglyIsomorphic_smul_add_smul
#print axioms IsPolytope.isConvexBody
#print axioms IsPolytope.smul_add_smul
#print axioms image_smul_add_smul
#print axioms volume_image_funCongrLeft
#print axioms dotProduct_funCongrLeft
#print axioms normalFace_image
#print axioms finrank_vectorSpan_image
#print axioms StronglyIsomorphic.image
#print axioms IsPolytope.image
#print axioms interior_image_nonempty
#print axioms exists_levelShift_mem
#print axioms zeroOneSet_finite
#print axioms mem_zeroOneSet_of_mem_extremePoints
#print axioms orderSlice_eq_convexHull
#print axioms isPolytope_orderSlice
#print axioms interior_orderSlice_nonempty
#print axioms stronglyIsomorphic_orderSlice
#print axioms weightedMean_mem_Ioo
#print axioms smul_orderSlice_add_smul
#print axioms volume_orderSlice
#print axioms volume_orderSlice_eq_sum
#print axioms volume_sliceCell
#print axioms sliceCell_eq_empty
#print axioms sliceCell_eq_preimage
#print axioms card_between
#print axioms card_ne
#print axioms volume_sliceExt_not_injective
#print axioms orderSlice_subset_union
#print axioms sliceCell_disjoint
#print axioms orderSlice_minkowski
#print axioms isCompact_orderSlice
#print axioms convex_orderSlice
#print axioms zero_mem_orderSlice_zero
#print axioms upperIndicator_mem_orderSlice_one
#print axioms volume_chainSet
#print axioms sum_volume_chainSet
#print axioms volume_chainSet_equiv_eq
#print axioms volume_not_injective
#print axioms volume_eq_add_eq_zero
#print axioms measurePreserving_shear
#print axioms volume_subtype_prod
#print axioms val_eq_lowerCount
#print axioms headline_of_logConcave
#print axioms kahnLinial_of_logConcave
#print axioms sum_le_one_sub_exp_mul
#print axioms exists_one_add_pow_le_exp_mul
#print axioms one_add_pow_le_exp_mul
#print axioms IsLCSeq.mul_sub_le_sq
#print axioms headline_of_kahnLinial_logConcave
#print axioms headline_of_kahnLinial_packing_logConcave
#print axioms ksPacking_of_logConcave
#print axioms bftCaseB_of_logConcave
#print axioms caseB_height_bound
#print axioms one_third_le_of_isLCSeq
#print axioms exists_one_add_pow_lt
#print axioms pow_lt_of_mem_Icc
#print axioms exists_isPacked
#print axioms IsPacked.seqHeight_le
#print axioms IsPacked.seqHeight_le_of_isLCSeq
#print axioms IsLCSeq.sum_mul_le_sq_div
#print axioms IsLCSeq.sum_mul_le
#print axioms IsLCSeq.mul_tail_le
#print axioms IsLCSeq.le_geom
#print axioms sum_mul_ge_of_le_geom
#print axioms isLCSeq_pairSeq
#print axioms pairSeq_succ_le_add
#print axioms prob_promote
#print axioms PromSteps.inj
#print axioms PromSteps.exists_of_lt
#print axioms LinExt.exists_moveRight
#print axioms pairSeq_noGap
#print axioms pairSeq_one_pos
#print axioms pairSeq_two_add_le
#print axioms sum_pairSeq
#print axioms height_sub_eq_sum
#print axioms prob_succ_eq_prob_succ
#print axioms headline_of_kahnLinial_packing_caseB
#print axioms headline_of_bft
#print axioms headline_of_cited
#print axioms bftCaseDIneq
#print axioms bftCrossProduct
#print axioms components
#check @headline_of_alexandrovFenchelStronglyIsomorphic
#check @ksLogConcave_of_alexandrovFenchelStronglyIsomorphic
#check @alexandrovFenchelStronglyIsomorphic_of_twoBodies
#check @AlexandrovFenchelStronglyIsomorphic.of_fintype
#check @pairSeq_mul_le_sq
#check @volume_smul_orderSlice_add_smul
#check @mul_le_sq_of_subdivCoeff
#check @sum_subdivCoeff
#check @subdivCoeff_zero
#check @stronglyIsomorphic_smul_add_smul
#check @isPolytope_orderSlice
#check @interior_orderSlice_nonempty
#check @stronglyIsomorphic_orderSlice
#check @orderSlice_eq_convexHull
#check @headline_of_alexandrovFenchel
#check @ksLogConcave_of_alexandrovFenchel
#check @bernstein_coeff_eq
#check @volume_orderSlice
#check @orderSlice_minkowski
#check @volume_chainSet
#check @headline_of_logConcave
#check @kahnLinial_of_logConcave
#check @sum_le_one_sub_exp_mul
#check @exists_one_add_pow_le_exp_mul
#check @headline_of_kahnLinial_logConcave
#check @headline_of_kahnLinial_packing_logConcave
#check @ksPacking_of_logConcave
#check @bftCaseB_of_logConcave
#check @isLCSeq_pairSeq
#check @pairSeq_succ_le_add
#check @exists_isPacked
#check @IsPacked.seqHeight_le_of_isLCSeq
#check @one_third_le_of_isLCSeq
#print AlexandrovFenchelStronglyIsomorphic
#print StronglyIsomorphic
#print normalFace
#print IsPolytope
#print subdivPoly
#print subdivCoeff
#print zeroOneSet
#print IsConvexBody
#print AlexandrovFenchelTwoBodies
#print orderPolytope
#print orderSlice
#print sliceExt
#print Headline
#print KSLogConcave
#print KahnLinial
#print KSPacking
#print BFTCaseB
#print pairSeq
#print IsLCSeq
#print prob
#print LinExt
```

## Appendix Y: `Neg318h.lean` (SHA-256 `ea14c085ee4c995f946858a0d03c46fad05212b8494c29ea0b5a51d6444d2d86`)

```lean
import MathProofs.PosetSharedMiddle.Main
open PosetSharedMiddle
axiom neg_alexandrovFenchelSI : AlexandrovFenchelStronglyIsomorphic
theorem neg_headline : Headline :=
  headline_of_alexandrovFenchelStronglyIsomorphic neg_alexandrovFenchelSI
theorem neg_sorryAlexandrovFenchelSI : AlexandrovFenchelStronglyIsomorphic := sorry
theorem neg_headline_sorry : Headline :=
  headline_of_alexandrovFenchelStronglyIsomorphic neg_sorryAlexandrovFenchelSI
#print axioms neg_headline
#print axioms neg_headline_sorry
#print axioms headline_of_alexandrovFenchelStronglyIsomorphic
```

## Appendix Z: `paper_names.py`, `logcheck8.py` and `strip_comments.py`

`paper_names.py` (SHA-256 `d5d57315ca07a7097ed3dffa76d12d34423b06e8f9ad5532eff23eb3b88de9ca`):

```python
r"""Write a Lean file that prints the axioms of every Lean name the paper mentions.
Usage: python3 -I paper_names.py <paper.tex> <PosetSharedMiddle source dir> <out.lean>
A name is the argument of a \lean{...} after \begin{document}. Skipped: module names (the
.lean files of the source dir, as dotted paths), arguments with a space or a slash (formulas,
paths), and the words below, which name axioms, tactics, commands or tools. The definition
Imposed shares its name with the module Imposed.lean and is added back."""
import os, re, sys
paper, root, out = sys.argv[1:4]
mods = set()
for d, _, fs in os.walk(root):
    for f in fs:
        if f.endswith('.lean'):
            mods.add(os.path.relpath(os.path.join(d, f), root)[:-5].replace(os.sep, '.'))
skip = {'sorry', 'admit', 'native_decide', 'axiom', 'propext', 'Classical.choice', 'Quot.sound',
        '#print axioms', 'PosetSharedMiddle', 'MathProofs.PosetPairShuffle', 'leanchecker'}
t = open(paper, encoding='utf-8').read()
t = t[t.index('\\begin{document}'):]
names = []
for n in re.findall(r'\\lean\{([^}]*)\}', t):
    n = n.replace('\\_', '_').replace('\\#', '#')
    if (n in mods and n != 'Imposed') or n in skip or ' ' in n or '/' in n or n in names:
        continue
    names.append(n)
lines = ['import MathProofs.PosetSharedMiddle.Main', 'open PosetSharedMiddle']
lines += ['#print axioms ' + n for n in names]
open(out, 'w', encoding='utf-8').write('\n'.join(lines) + '\n')
print(len(names), 'names')
```

`logcheck8.py` (SHA-256 `dacc473ddfa0b31dee9dc26867aa8a3d3be8eca656fd7762f44209722928c945`):

```python
"""Check a `gh run view <id> --log` file of the math-proofs CI for the modules of PR #318.

usage: python3 -I logcheck8.py <run.log> <fresh-order.txt>

logcheck5.py (VERIFY-318.md Appendix Q) with one change: a module line of Lake counts with or
without the timing in parentheses. Lake prints `Built <module> (<time>)` for a module that it
compiles, `Replayed <module>` without a time for one whose olean is up to date and which has
messages to replay, and no line for one that is up to date and has none. So a run that restores
a Lake cache lists each module of the PR as built, replayed or absent.
"""
import re, sys

log = open(sys.argv[1], encoding='utf-8', errors='replace').read().split('\n')
order = [l.strip().removesuffix('.lean').replace('/', '.') for l in open(sys.argv[2]) if l.strip()]
mods = set(order)
done = [l for l in log if 'Build completed successfully' in l]
print('build completed lines:', [re.sub(r'^.*Z ', '', l) for l in done])
seen = {}
for l in log:
    m = re.search(r'(✔|⚠|✖) \[\d+/\d+\] (Built|Replayed) (MathProofs\.[\w.]+)( \(|$)', l)
    if m and m.group(3) in mods:
        seen[m.group(3)] = (m.group(1), m.group(2))
built = sorted(k for k, v in seen.items() if v[1] == 'Built')
replayed = sorted(k for k, v in seen.items() if v[1] == 'Replayed')
print('PR modules: %d; built: %d; replayed: %d; no line: %d'
      % (len(mods), len(built), len(replayed), len(mods) - len(seen)))
print('built:', [k.removeprefix('MathProofs.') for k in built])
print('no line:', sorted(k.removeprefix('MathProofs.') for k in mods - set(seen)))
print('marks:', {k: sum(1 for v in seen.values() if v[0] == k) for k in '✔⚠✖'})
print("lines with \"declaration uses 'sorry'\":", sum("declaration uses 'sorry'" in l for l in log))
print('lines with "error:":', sum('error:' in l for l in log))
files = re.compile(r'MathProofs/(PosetPairShuffle|PosetSharedMiddle/[\w/]+)\.lean')
notice, axioms, other = set(), [], []
for l in log:
    m = files.search(l)
    if not m or not re.search(r'Z (warning|info|error|trace)\b', l):
        continue
    if 'designed for use with the module system' in l:
        notice.add(m.group(0))
    elif re.search(r"Z info: .*depends on axioms: \[propext, Classical\.choice, Quot\.sound\]$", l):
        axioms.append(re.sub(r'^.*Z info: ', '', l))
    else:
        other.append(l)
print('module-system notice on %d PR files' % len(notice))
print('axiom info lines:', axioms)
print('other message lines on PR files:', other)
```

`strip_comments.py` (SHA-256 `55a28bbce39be3a591f7f604bef028bfbd2cfe6ac99cce0a735bd14d559eefba`):

```python
"""Print a Lean source with comments and docstrings removed and blank lines dropped, for
comparing the code of two versions."""
import re, sys
s = sys.stdin.read()
out, i, depth = [], 0, 0
while i < len(s):
    if s.startswith('/-', i):
        depth += 1; i += 2; continue
    if depth and s.startswith('-/', i):
        depth -= 1; i += 2; continue
    if depth:
        i += 1; continue
    if s.startswith('--', i):
        j = s.find('\n', i); i = len(s) if j < 0 else j; continue
    out.append(s[i]); i += 1
for line in ''.join(out).split('\n'):
    if line.strip():
        print(line.rstrip())
```

# Part IX: formalization lane `math-formalize9-318` (nibbles), 2026-12-10

- **Brief.** Tranche 9, after Part VIII's PARTIAL verdict. In order:
  1. merge current `master` if it has moved, resolving conflicts by union; push; confirm CI green;
  2. discharge `AlexandrovFenchelStronglyIsomorphic`, largest faithful increment first (after §VIII.11: mixed volumes of polytopes and the identification of the given coefficients with them; the simple strongly isomorphic case, [CP22, Thm 6.15], from the planar Brunn–Minkowski inequality; the passage from simple to general polytopes by perturbation and a limit), the transcription checked against its source verbatim before proving. If it is infeasible this tranche, deliver the largest proved increment and restate the gap as a strictly smaller explicit hypothesis, PARTIAL. Never weaken `Headline` or the earlier hypotheses;
  3. update the paper to claim exactly what Lean proves, and the `CONTENTS.md` entry.
- **Start.** PR #318 at `3d9b87d44` (Part VIII's report commit), draft, MERGEABLE. CI was green on both events of `3d9b87d44` (runs [48698397226](https://github.com/derekblair/math-proofs/actions/runs/48698397226), push, and [48698403184](https://github.com/derekblair/math-proofs/actions/runs/48698403184), pull_request, both `success`). The paper had 25 pages (`paper.pdf` SHA-256 `da9a6f997482b19117e989cf196c9875edefd335558009afc478210af95532ed`). `origin/master` was `07cd3e281`, already merged (§VI.1); it did not move during the lane (§IX.1).
- **Lane commits.**
  - `8d37ed539`: three new modules, `ACPP/PrekopaLeindler`, `ACPP/BrunnMinkowski` and `ACPP/MinkowskiQuadratic`. They prove the Brunn–Minkowski inequality, Minkowski's quadratic inequality for the coefficients of `vol(aK + bL)`, and so the inequalities of `AlexandrovFenchelStronglyIsomorphic` for the first and last indices. `ACPP/MinkowskiQuadratic` states the rest as a new hypothesis, `AlexandrovFenchelStronglyIsomorphicInner`, and `Main` proves `headline_of_alexandrovFenchelStronglyIsomorphicInner`. The docstrings of `ACPP/Defs`, `ACPP/StronglyIsomorphic` and `Main` name the new hypothesis. No earlier declaration changes.
  - `8bcdc440b`: corrects the docstring of `prekopaLeindler_line`, which said that both sides vanish when `sup f` or `sup g` is `0`; only `(∫ f)^{1−θ} (∫ g)^θ` does. Docstring only. The Lean sources are final as of this commit.
  - A last commit adds this Part IX, updates `lean/docs/poset-shared-middle-budget.md` and `CONTENTS.md`, and rebuilds the paper (§IX.10). It makes no Lean change.
- **Toolchain.** Unchanged: Lean 4.35.0, Mathlib `56a005855ea1`. Nothing was installed. Modules were built one at a time under `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0`, and each run of §§IX.4–IX.7 and §IX.10 started only when no other Lean build was running on the machine; the largest RSS in the runs recorded here was 3.70 GB, in the fresh build (§IX.4). Free disk was between 476 and 486 GB whenever it was checked, above the brief's floor of 100 GB.

## Verdict: PARTIAL

**Proved in Lean** (namespace `PosetSharedMiddle`), with only the standard axioms. Here `vol` is Lebesgue measure on `ℝⁿ = Fin n → ℝ`, `aK + bL = {ax + by : x ∈ K, y ∈ L}`, and a convex body is a nonempty compact convex set (`IsConvexBody`, §VII.2):

| Source | Lean | Hypotheses |
|---|---|---|
| [Ball, proof of Thm 5.4]: the one-dimensional Brunn–Minkowski inequality. For nonempty measurable `S, T ⊆ ℝ`, `0 ≤ θ ≤ 1` and every `U ⊇ (1 − θ)S + θT`, the outer measure of `U` is at least `(1 − θ) vol(S) + θ vol(T)` | `brunnMinkowski_line_of_isCompact` (compact `S, T`), `brunnMinkowski_line` | none |
| [Ball, Thm 5.4] for `n = 1`, the Prékopa–Leindler inequality on the line, for bounded `f, g` | `prekopaLeindler_line_normalized` (`sup f = sup g = 1`, in the form `∫ h ≥ (1 − θ) ∫ f + θ ∫ g`), `prekopaLeindler_line` | none |
| [Ball, (5.1)]: `vol(C) ≥ vol(A)^{1−θ} vol(B)^θ` for compact `A, B ⊆ ℝⁿ`, `0 < θ < 1` and measurable `C ⊇ (1 − θ)A + θB` | `brunnMinkowski_mul` | none |
| [Ball, Thm 5.2], the Brunn–Minkowski inequality, for nonempty compact sets; `vol(A + B)^{1/n} ≥ vol(A)^{1/n} + vol(B)^{1/n}` for `n ≥ 1`; [CP22, Thm 6.16] for nonempty compact subsets of the plane | `brunnMinkowski`, `brunnMinkowski_add`, `brunnMinkowski_plane` | none |
| If `n ≥ 2` and `P(t) = ∑_i C(n, i) t^i V_i` is positive on `(0, ∞)` with `P^{1/n}` concave there, then `V_0 V_2 ≤ V_1²`; with the comparison of low-order coefficients that it rests on | `binomPoly_mul_le_sq`, `nonneg_of_binomPoly_nonneg` | none |
| Minkowski's quadratic inequality ([SvH22, §14]) with `M = K` and with `M = L`: for convex bodies `K, L ⊆ ℝⁿ`, `n ≥ 2`, and reals `V_i` with `vol(aK + bL) = ∑_i C(n, i) a^{n−i} b^i V_i` for all `a, b > 0`, `V_0 V_2 ≤ V_1²` if `K` has nonempty interior, and `V_{n−2} V_n ≤ V_{n−1}²` if `L` has. So, when both have, `V_{i−1} V_{i+1} ≤ V_i²` for `i = 1` and `i = n − 1`, which for `n ≤ 3` are all `1 ≤ i ≤ n − 1`. For `n = 2` the first is [CP22, (6.15)] | `minkowskiQuadratic`, `minkowskiQuadratic_symm`, `mul_le_sq_of_first_or_last`, `mul_le_sq_of_le_three` | none |
| `AlexandrovFenchelStronglyIsomorphic` is equivalent to its inequalities for the indices `2 ≤ i ≤ n − 2` (`AlexandrovFenchelStronglyIsomorphicInner`) | `alexandrovFenchelStronglyIsomorphic_of_inner : AlexandrovFenchelStronglyIsomorphicInner → AlexandrovFenchelStronglyIsomorphic`, `AlexandrovFenchelStronglyIsomorphic.inner` | none |
| PR #318's headline | `headline_of_alexandrovFenchelStronglyIsomorphicInner : AlexandrovFenchelStronglyIsomorphicInner → Headline` | the Alexandrov–Fenchel inequality for two strongly isomorphic polytopes with nonempty interior, for the indices `2 ≤ i ≤ n − 2` |

`Headline`, `ACPPParametric`, `CitedInputs`, `ACPPLemma23`, and the hypotheses `KahnLinial`, `KSPacking`, `BFTCaseB`, `BFTCrossProduct`, `KSLogConcave`, `AlexandrovFenchelTwoBodies` and `AlexandrovFenchelStronglyIsomorphic` are unchanged from Part VIII. `git diff 3d9b87d44 8bcdc440b -- lean/MathProofs/PosetSharedMiddle/Statement.lean` is empty. With comments and docstrings removed (`strip_comments.py`, Appendix Z), `ACPP/Defs.lean` and `ACPP/StronglyIsomorphic.lean` are identical at the two commits, and `Main.lean` differs only by the import of `ACPP.MinkowskiQuadratic` and the four lines of `headline_of_alexandrovFenchelStronglyIsomorphicInner`. The 21 definitions printed in both §VIII.5 and §IX.5 are byte for byte identical in the two outputs, and so are the types of the 33 theorems checked (`#check`) in both. `Headline` is **not** proved: it rests on one explicit hypothesis, `AlexandrovFenchelStronglyIsomorphicInner`, the cases of the Alexandrov–Fenchel inequality that the Brunn–Minkowski inequality does not give and that Mathlib does not have (§IX.11).

Against the brief's list:

- `AlexandrovFenchelStronglyIsomorphic`: not discharged. Of the three parts of [CP22]'s proof that §VIII.11 lists, the first and the third rest on mixed volumes of polytopes, which Mathlib does not have (§IX.9), and so does the second, [CP22, Thm 6.15], a statement about mixed volume matrices, proved by induction on the dimension. What that induction starts from needs no mixed volumes: the Brunn–Minkowski inequality in the plane (Thm 6.16), from which the proof of Lemma 6.17, the case `m = 2` of Thm 6.15, first derives the Alexandrov–Fenchel inequality in the plane, (6.15). The largest faithful increment found is that starting point, in every dimension. The Brunn–Minkowski inequality is proved in `ℝⁿ` by Ball's proof, and the derivation of (6.15) is carried out for every `n ≥ 2`, for given coefficients as in `AlexandrovFenchelStronglyIsomorphic`. It gives the inequalities of `AlexandrovFenchelStronglyIsomorphic` for `i = 1` and `i = n − 1`, which are cases of Minkowski's quadratic inequality. These hold for any two convex bodies with nonempty interior, not only for strongly isomorphic polytopes, and in dimension at most 3 they are all of the inequalities. All of this is kernel-checked. The rest of Lemma 6.17, the property (NDC) of the mixed volume matrix in the plane, and the induction of Thm 6.15 are not formalized.
- The gap. `Headline` now follows from `AlexandrovFenchelStronglyIsomorphicInner` alone (`headline_of_alexandrovFenchelStronglyIsomorphicInner`). It is `AlexandrovFenchelStronglyIsomorphic` with the index range `1 ≤ i ≤ n − 1` replaced by `2 ≤ i ≤ n − 2`, and nothing else changed. It asserts strictly less: it consists of some of the inequalities of `AlexandrovFenchelStronglyIsomorphic` (`AlexandrovFenchelStronglyIsomorphic.inner`, kernel-checked), and it asserts nothing in dimensions 2 and 3, where `AlexandrovFenchelStronglyIsomorphic` asserts `V_0 V_2 ≤ V_1²` and `V_{n−2} V_n ≤ V_{n−1}²`. Lean derives `AlexandrovFenchelStronglyIsomorphic` from it (`alexandrovFenchelStronglyIsomorphic_of_inner`), so the two are equivalent. Both are classical theorems, so "strictly smaller" compares what each asserts and what is derived from what, as in §VIII.11; it does not mean that one could fail while the other holds.

## IX.1 Merging `master`

At the start of the lane (2026-12-11T03:04Z), and again before the pushes of `8d37ed539` (03:44Z) and `8bcdc440b` (04:05Z), `git fetch origin master` gave `07cd3e281`, the commit merged in §VI.1 and an ancestor of `3d9b87d44`. So there was nothing to merge. Before each push, `git merge-base --is-ancestor` succeeded for `origin/master` and for `origin/brian/poset-shared-middle-budget-20261207` (`3d9b87d44`, then `8d37ed539`). The pushes `3d9b87d44..8d37ed539` and `8d37ed539..8bcdc440b` were fast-forwards; the report commit is pushed the same way.

## IX.2 Reading the sources

One new source was read: K. Ball's lecture notes, which prove the Brunn–Minkowski inequality through the Prékopa–Leindler inequality. It was downloaded into its own new directory and read on its `pdftotext -layout` text:

| Key | Source | URL | Pages | Bytes | SHA-256 |
|---|---|---|---|---|---|
| [Ball] | K. Ball, *An elementary introduction to modern convex geometry*, in *Flavors of Geometry*, MSRI Publications 31 (1997), pp. 1–58 | `https://library.slmath.org/books/Book31/files/ball.pdf` | 58 | 595747 | `e39f47bcf28af0cb730e3deab8f42ee688922049cc0b0ce1c55fe3665456a101` |

Two earlier attempts gave nothing usable. The AMS PDF of R. Gardner's survey of the Brunn–Minkowski inequality (Bull. Amer. Math. Soc. 39 (2002), no. 3) came back as an HTML page titled "Verifying your connection" (28683 bytes), not as the PDF, and was not used. `library.msri.org`, the old address of Ball's notes, could not be reached (`curl` exit 28, "Failed to connect … after 134060 ms"). [CP22], [SvH19] and [SvH22] are the files of §VII.2, with the same SHA-256. Each passage quoted below was checked against the text before the Lean statements were written, and again for this report. Page numbers are those of the PDF; Ball's printed page numbers agree with them.

- **The Brunn–Minkowski inequality.**
  - [Ball, Lecture 5], p. 27, fixes `λ`: "Consider three parallel slices of a convex body in Rn at positions r, s and t, where s = (1 − λ)r + λt for some λ ∈ (0, 1)."
  - p. 28: "Theorem 5.2 (Brunn–Minkowski inequality). If A and B are nonempty compact subsets of Rn then vol ((1 − λ)A + λB)^{1/n} ≥ (1 − λ) vol (A)^{1/n} + λ vol (B)^{1/n}."
  - p. 29: "So the Brunn–Minkowski inequality implies that, for compact sets A and B and λ ∈ (0, 1), vol((1 − λ)A + λB) ≥ vol(A)^{1−λ} vol(B)^λ. (5.1) Although this multiplicative Brunn–Minkowski inequality is weaker than the Brunn–Minkowski inequality for particular A, B, and λ, if one knows (5.1) for all A, B, and λ one can easily deduce the Brunn–Minkowski inequality for all A, B, and λ. This deduction will be left for the reader."
  - p. 30: "Theorem 5.4 (The Prékopa–Leindler inequality). If f, g and m are nonnegative measurable functions on Rn, λ ∈ (0, 1) and for all x and y in Rn, m((1 − λ)x + λy) ≥ f(x)^{1−λ} g(y)^λ (5.2) then ∫ m ≥ (∫ f)^{1−λ} (∫ g)^λ."
  - pp. 30–31, its proof in dimension one: "We start by checking the one-dimensional Brunn–Minkowski inequality. Suppose A and B are nonempty measurable subsets of the line. Using | · | to denote length, we want to show that |(1 − λ)A + λB| ≥ (1 − λ)|A| + λ|B|. We may assume that A and B are compact and we may shift them so that the right-hand end of A and the left-hand end of B are both at 0. The set (1 − λ)A + λB now includes the essentially disjoint sets (1 − λ)A and λB, so its length is at least the sum of the lengths of these sets. Now suppose we have nonnegative integrable functions f, g, and m on the line, satisfying condition (5.2). We may assume that f and g are bounded. Since the inequality to be proved has the same homogeneity as the hypothesis (5.2), we may also assume that f and g are normalised so that sup f = sup g = 1. By Fubini's Theorem, we can write the integrals of f and g as integrals of the lengths of their level sets: ∫ f(x) dx = ∫₀¹ |(f ≥ t)| dt, and similarly for g. If f(x) ≥ t and g(y) ≥ t then m((1 − λ)x + λy) ≥ t. So we have the inclusion (m ≥ t) ⊃ (1 − λ)(f ≥ t) + λ(g ≥ t). For 0 ≤ t < 1 the sets on the right are nonempty so the one-dimensional Brunn–Minkowski inequality shows that |(m ≥ t)| ≥ (1 − λ)|(f ≥ t)| + λ|(g ≥ t)|. Integrating this inequality from 0 to 1 we get ∫ m ≥ (1 − λ) ∫ f + λ ∫ g, and the latter expression is at least (∫ f)^{1−λ} (∫ g)^λ by the AM/GM inequality. This does the one-dimensional case."
  - pp. 31–32, the induction: "Suppose A and B are two such sets and, for convenience, write C = (1 − λ)A + λB. Choose a unit vector u and, as before, let H_r be the hyperplane {x ∈ Rn : ⟨x, u⟩ = r} perpendicular to u at "position" r. Let A_r denote the slice A ∩ H_r and similarly for B and C, and regard these as subsets of Rn−1. If r and t are real numbers, and if s = (1−λ)r+λt, the slice C_s includes (1−λ)A_r + λB_t. […] By the inductive hypothesis in Rn−1, vol(C_s) ≥ vol(A_r)^{1−λ} . vol(B_t)^λ. Let f, g, and m be the functions on the line, given by f(x) = vol(A_x), g(x) = vol(B_x), m(x) = vol(C_x). Then, for r, s, and t as above, m(s) ≥ f(r)^{1−λ} g(t)^λ. By the one-dimensional Prékopa–Leindler inequality, ∫ m ≥ (∫ f)^{1−λ} (∫ g)^λ. But this is exactly the statement vol(C) ≥ vol(A)^{1−λ} vol(B)^λ, so the inductive step is complete."
  - [CP22, §6.5], p. 23: "Theorem 6.16 (Brunn–Minkowski inequality in R2). Let A, B ⊂ R2 be two convex polygons in the plane. Then √area(A + B) ≥ √area(A) + √area(B)."
- **Against the Lean statements.**
  - `brunnMinkowski_line` is Ball's one-dimensional Brunn–Minkowski inequality with `λ = θ`. It allows `θ ∈ {0, 1}`, and any `U ⊇ (1 − θ)S + θT` in place of `(1 − θ)S + θT`, measured by Lebesgue outer measure, so no measurability of the sum is needed. The compact case shifts nothing: it places `(1 − θ)S + θ min T` and `(1 − θ) max S + θT` inside `U`, and they meet in one point.
  - `prekopaLeindler_line` is Theorem 5.4 for `n = 1` with `λ = θ`, for bounded `f` and `g` (`⨆ x, f x ≠ ∞`), the case to which Ball's proof reduces. The reduction "We may assume that f and g are bounded" is not formalized, and nothing here needs it, since the slices of compact sets have bounded volumes. The functions take values in `[0, ∞]` and the integrals are lower Lebesgue integrals (`lintegral`), so integrability is not assumed. The level sets are the strict ones, `{f > t}`, and the layer-cake formula is Mathlib's `lintegral_eq_lintegral_meas_lt`.
  - `brunnMinkowski_mul` is (5.1) for compact `A, B`, with any measurable `C ⊇ (1 − θ)A + θB`, proved by Ball's induction with `u` the first coordinate vector. `brunnMinkowski` is Theorem 5.2 with `λ = θ`; for `n = 0`, where Lean's `(0 : ℝ)⁻¹` is `0`, both sides are `1`. Its proof from (5.1) is the deduction that Ball leaves to the reader. `brunnMinkowski_plane` is [CP22, Thm 6.16] for all nonempty compact sets in the plane, convex polygons among them.
- **Minkowski's quadratic inequality.**
  - [CP22, §6.5], p. 23: "Lemma 6.17. Theorem 6.15 holds for m = 2." In Theorem 6.15, `m ≥ 2` is the dimension of a linear subspace `W ⊆ Rn`. The proof of Lemma 6.17 begins: "First, observe that the Brunn–Minkowski inequality implies the Alexandrov–Fenchel inequality in the plane. Indeed, let A, B ⊂ R2 be convex polygons. Then: (6.13) area(λA + µB) =(6.1) λ² V(A, A) + 2λµ V(A, B) + µ² V(B, B). On the other hand, (6.14) [√area(λA) + √area(µB)]² = λ² area(A) + 2λµ √(area(A) area(B)) + µ² area(B). Taking the difference of (6.13) and (6.14) and applying Theorem 6.16, we conclude that (6.15) V(A, B)² ≥ V(A, A) V(B, B), as desired." It goes on to show that the matrix `M(W, A)` satisfies (NDC), and so (Hyp).
  - [SvH19, §1], p. 2: "The cases n = 2, 3 are special in that they can be derived from the Brunn-Minkowski inequality, as was already shown by Minkowski himself [15, p. 261]. However, this approach only yields special cases of Theorem 1.1 in higher dimension." Their Theorem 1.1 is the Alexandrov–Fenchel inequality. [SvH19, proof of Thm 5.2], p. 14: "For n = 2, the Alexandrov-Fenchel inequality V(K, L)² ≥ V(K, K) V(L, L) follows easily from the Brunn-Minkowski theorem [16, Theorem 7.2.1]."
  - [SvH22, §14], p. 65, after fixing `C = (M, …, M, C_{m+1}, …, C_{n−2})` with `m` copies of `M` (14.1), for the extremals of `V_n(K, L, C)² ≥ V_n(K, K, C) V_n(L, L, C)`: "We may therefore use the gluing argument together with Proposition 14.1 to reduce to the case m = n−2. The latter case, known as Minkowski's quadratic inequality, was settled in complete generality in [32]".
- **`AlexandrovFenchelStronglyIsomorphic` at the first and last indices.** With `V_i = V(K[n − i], L[i])` (§VII.2), the inequality of `AlexandrovFenchelStronglyIsomorphic` at `i = 1`, `V_0 V_2 ≤ V_1²`, is `V(K, L, K[n − 2])² ≥ V(K, K, K[n − 2]) V(L, L, K[n − 2])`, Minkowski's quadratic inequality with `M = K`; at `i = n − 1` it is the case `M = L`. For `n = 2` the first is (6.15) of [CP22] with `A = K`, `B = L`. The Lean statements `minkowskiQuadratic` and `minkowskiQuadratic_symm` assume `n ≥ 2`, two convex bodies (`IsConvexBody`), one of them with nonempty interior, and any reals `V_i` with the volume identity in the form `volume (a • K + b • L) = ENNReal.ofReal (∑ …)` of `AlexandrovFenchelStronglyIsomorphic` (§VIII.2). They assume neither polytopes nor strong isomorphism, so they apply to the bodies of `AlexandrovFenchelStronglyIsomorphic`, which are polytopes (`IsPolytope.isConvexBody`) with nonempty interior.
- **`AlexandrovFenchelStronglyIsomorphicInner`** (`ACPP/MinkowskiQuadratic.lean`, printed in §IX.5) is the text of `AlexandrovFenchelStronglyIsomorphic` with its last line `∀ i, 1 ≤ i → i + 1 ≤ n → V (i - 1) * V (i + 1) ≤ V i ^ 2` replaced by `∀ i, 2 ≤ i → i + 2 ≤ n → V (i - 1) * V (i + 1) ≤ V i ^ 2`; the two definitions in the output of §IX.5 differ only in their names and in that line. Its transcription is therefore that of `AlexandrovFenchelStronglyIsomorphic`, checked in §VIII.2.

## IX.3 Proof architecture

`lean/docs/poset-shared-middle-budget.md` has the module table. The three new modules, all in `lean/MathProofs/PosetSharedMiddle/ACPP/`, are:

- `PrekopaLeindler` (imports Mathlib only):
  - `brunnMinkowski_line_of_isCompact` and `brunnMinkowski_line`;
  - `lintegral_eq_lintegral_volume_lt` (the layer-cake formula for `f : ℝ → [0, ∞)`) and `measurable_volume_levelSet`;
  - `prekopaLeindler_line_normalized` and `prekopaLeindler_line`.
- `BrunnMinkowski` (imports `PrekopaLeindler` and Mathlib):
  - `finCons_smul_add_smul`, for the slices;
  - `brunnMinkowski_mul`;
  - `volume_smul_fin` and `ofReal_pow_rpow_inv`, for the rescaling;
  - `brunnMinkowski`, `brunnMinkowski_add` and `brunnMinkowski_plane`.
- `MinkowskiQuadratic` (imports `BrunnMinkowski` and `StronglyIsomorphic`):
  - `binomPoly n V t = ∑_{i ≤ n} C(n, i) t^i V_i`, with `binomPoly_zero`, `continuous_binomPoly`, `binomPoly_sub` and `add_mul_pow_eq_binomPoly` (the binomial theorem in this form);
  - `nonneg_of_binomPoly_nonneg` and `binomPoly_mul_le_sq`;
  - `minkowskiQuadratic`, `minkowskiQuadratic_symm`, `mul_le_sq_of_first_or_last` and `mul_le_sq_of_le_three`;
  - `AlexandrovFenchelStronglyIsomorphicInner`, `alexandrovFenchelStronglyIsomorphic_of_inner` and `AlexandrovFenchelStronglyIsomorphic.inner`.

`Main` imports `MinkowskiQuadratic` and adds `headline_of_alexandrovFenchelStronglyIsomorphicInner hAF := headline_of_alexandrovFenchelStronglyIsomorphic (alexandrovFenchelStronglyIsomorphic_of_inner hAF)`. The earlier theorems of `Main` are kept unchanged. `lean/Mathproofs.lean`, the lakefile, the toolchain, the manifest and the workflow are unchanged; the lakefile builds every submodule of `MathProofs`, so it picks up the new modules.

The proofs (Section 17 of the paper has them in full):

- **The line** (`brunnMinkowski_line`). For compact nonempty `S, T` with `p = max S` and `q = min T`, the sets `X = (1 − θ)S + θq` and `Y = (1 − θ)p + θT` lie in `U`, and `X ∩ Y ⊆ {(1 − θ)p + θq}`, so `vol*(U) ≥ vol(X) + vol(Y) = (1 − θ) vol(S) + θ vol(T)` (`measure_union_add_inter`). For measurable `S, T`, Lebesgue measure on `ℝ` is inner regular, so `vol(S)` and `vol(T)` are suprema over compact subsets, which stay nonempty after adding a point of `S` or `T`.
- **Prékopa–Leindler on the line** (`prekopaLeindler_line`). If `sup f = 0` or `sup g = 0`, then `f = 0` or `g = 0`, and `(∫ f)^{1−θ} (∫ g)^θ = 0`. Otherwise `f`, `g` and `h` are divided by `a = sup f`, `b = sup g` and `a^{1−θ} b^θ`. For normalised `f, g` and `0 < t < 1`, the level sets `{f > t}` and `{g > t}` are nonempty and `(1 − θ){f > t} + θ{g > t} ⊆ {h > t}`, so the line inequality applies; for `t ≥ 1` the level sets of `f` and `g` are empty. Integrating over `t > 0` with the layer-cake formula, for `f`, `g` and `min(h, 1)`, gives `∫ h ≥ (1 − θ) ∫ f + θ ∫ g`, and the weighted AM–GM inequality (`ENNReal.geom_mean_le_arith_mean2_weighted`) gives the claim.
- **Dimension `n`** (`brunnMinkowski_mul`), by induction on `n`. `ℝ⁰` is a point of volume `1`. For `n + 1`, `MeasurableEquiv.piFinSuccAbove` with `i = 0` identifies `ℝ^{n+1}` with `ℝ × ℝⁿ` and preserves volume (`volume_preserving_piFinSuccAbove`), so `vol(S) = ∫ vol(S_s) ds` with `S_s = {x : Fin.cons s x ∈ S}`. If `s = (1 − θ)r + θt`, then `C_s ⊇ (1 − θ)A_r + θB_t` (`finCons_smul_add_smul`). The slices of `A` and `B` are closed subsets of the compact images `Fin.tail '' A` and `Fin.tail '' B`, hence compact, so `r ↦ vol(A_r)` and `t ↦ vol(B_t)` are bounded. The induction hypothesis and `prekopaLeindler_line` give the step.
- **Theorem 5.2** (`brunnMinkowski`). If `vol(A) = 0`, then `(1 − θ)A + θB` contains a translate of `θB`, of volume `θⁿ vol(B)` (`Measure.addHaar_smul`), which gives the inequality; similarly if `vol(B) = 0`. Otherwise, with `α = vol(A)^{1/n}`, `β = vol(B)^{1/n}`, `κ = (1 − θ)α + θβ` and `μ = θβ/κ`, `(1 − θ)A + θB = κ((1 − μ)α⁻¹A + μβ⁻¹B)`, and `brunnMinkowski_mul` for `α⁻¹A` and `β⁻¹B`, which have volume `1`, gives `vol((1 − θ)A + θB) ≥ κⁿ`. `brunnMinkowski_add` is the case `θ = 1/2`, since `A + B = 2(½A + ½B)`; `brunnMinkowski_plane` is `brunnMinkowski_add` for `n = 2`, with `√x = x^{1/2}`.
- **The coefficient lemma** (`nonneg_of_binomPoly_nonneg`): if `V_j = 0` for `j < k ≤ n` and `∑_i C(n, i) t^i V_i ≥ 0` for `0 < t < ε`, then `V_k ≥ 0`, since the sum is `t^k Q(t)` for the polynomial `Q(t) = ∑_i C(n, i) t^{i−k} V_i`, which is continuous with `Q(0) = C(n, k) V_k`, and `Q(t) ≥ 0` for `0 < t < ε`.
- **Concavity to the inequality** (`binomPoly_mul_le_sq`). `V_0 = P(0) ≥ 0` by continuity; if `V_0 = 0` there is nothing to prove. Otherwise let `α = V_0^{1/n}` and `φ = P^{1/n}`. For `0 < s < t < u`, concavity with weight `(t − s)/(u − s)` and the limit `s → 0⁺` give the chord bound `φ(t) ≥ (1 − t/u)α + (t/u)φ(u)`. For fixed `u` and `c = (φ(u) − α)/u`, this says `0 ≤ α + ct ≤ φ(t)` for `0 < t < u`, so `P(t) − (α + ct)ⁿ ≥ 0` there; its constant coefficient vanishes (`αⁿ = V_0`), and the coefficient lemma with `k = 1` gives `c ≤ γ := V_1/α^{n−1}`. So `φ(u) ≤ α + γu` for all `u > 0`, and `(α + γu)ⁿ − P(u) ≥ 0`; its coefficients of `u⁰` and `u¹` vanish, and the coefficient lemma with `k = 2` gives `V_2 ≤ α^{n−2}γ²`. Multiplying by `V_0 = αⁿ` gives `V_0 V_2 ≤ V_1²`.
- **Minkowski's quadratic inequality** (`minkowskiQuadratic`). For `t > 0`, `vol(K + tL) = ofReal(P(t))` is positive (`volume_smul_add_smul_pos`, §VIII.3), so `P(t) > 0`. For `s, u > 0` and `0 < θ < 1`, `(1 − θ)(K + sL) + θ(K + uL) = K + ((1 − θ)s + θu)L`, because `pK + qK = (p + q)K` for convex `K` and `p, q ≥ 0` (`Convex.add_smul`); the sets `K + sL` and `K + uL` are nonempty and compact, so `brunnMinkowski` makes `P^{1/n}` concave on `(0, ∞)`, and `binomPoly_mul_le_sq` applies. `minkowskiQuadratic_symm` applies `minkowskiQuadratic` to `L`, `K` and `W_i = V_{n−i}`: `vol(aL + bK) = ∑_i C(n, i) a^{n−i} b^i V_{n−i}` by `Finset.sum_range_reflect` and `Nat.choose_symm`.
- **The equivalence** (`alexandrovFenchelStronglyIsomorphic_of_inner`). For `1 ≤ i ≤ n − 1`: if `i = 1` or `i = n − 1`, `mul_le_sq_of_first_or_last` applies (polytopes are convex bodies); otherwise `2 ≤ i ≤ n − 2` and the hypothesis applies.

## IX.4 Fresh build (final sources, empty output directory, warnings as errors)

The module list is the closure of `MathProofs.PosetSharedMiddle.Main` under its `MathProofs` imports, in dependency order, computed from the sources by `gen_order.py` (Appendix U, unchanged): Part VIII's 52 modules and the three new ones. Every module was compiled with `lean -DwarningAsError=true -R . -o … -i …`, one at a time, into a new empty directory, on the sources of `8bcdc440b` (log start `2026-12-11T04:27:51Z`, end `2026-12-11T04:29:41Z`, 55 oleans). The `LEAN_PATH` holds the toolchain, Mathlib and its dependencies, and this directory; no other directory on it contains `MathProofs` oleans.

| Module | exit | wall | max RSS | source SHA-256 (prefix) |
|---|---|---|---|---|
| `PosetSharedMiddle/Statement` | 0 | 4.17 s | 2.14 GB | `95ef323ddb1c4031` |
| `MathProofs/PosetPairShuffle` | 0 | 5.70 s | 3.42 GB | `00b4895d1f46c3ff` |
| `PosetSharedMiddle/Extension` | 0 | 1.22 s | 3.39 GB | `6aaeafaba8286c13` |
| `PosetSharedMiddle/Imposed` | 0 | 1.29 s | 3.39 GB | `cbda6f0724a27dbb` |
| `PosetSharedMiddle/Chain` | 0 | 1.75 s | 3.41 GB | `85f9ab35613e2537` |
| `PosetSharedMiddle/Binomial` | 0 | 1.23 s | 2.24 GB | `98e46d8e4a20641b` |
| `PosetSharedMiddle/SharedMiddle` | 0 | 1.23 s | 3.38 GB | `bf455cee747e1ace` |
| `PosetSharedMiddle/MarkedPath` | 0 | 1.31 s | 3.41 GB | `cbd24ec039422490` |
| `PosetSharedMiddle/FirstVertex` | 0 | 1.21 s | 3.39 GB | `805184897e068ea1` |
| `PosetSharedMiddle/Margin` | 0 | 0.96 s | 2.22 GB | `142e6d9d1300d0d0` |
| `PosetSharedMiddle/Balance` | 0 | 1.21 s | 3.39 GB | `c37db6d06b264720` |
| `PosetSharedMiddle/ACPP/Expect` | 0 | 1.35 s | 3.43 GB | `352335474b90415b` |
| `PosetSharedMiddle/ACPP/Packed` | 0 | 4.80 s | 2.45 GB | `5698f96a9cfbf636` |
| `PosetSharedMiddle/ACPP/Defs` | 0 | 2.30 s | 3.37 GB | `35bee9d382966dc9` |
| `PosetSharedMiddle/ACPP/Swap` | 0 | 1.65 s | 3.40 GB | `91ab1980747bd741` |
| `PosetSharedMiddle/ACPP/Component` | 0 | 1.82 s | 3.42 GB | `415ba7c1ef187eb4` |
| `PosetSharedMiddle/ACPP/CaseD` | 0 | 4.72 s | 3.59 GB | `acccbef50f230734` |
| `PosetSharedMiddle/ACPP/Dual` | 0 | 1.30 s | 3.42 GB | `77c58f96f790df77` |
| `PosetSharedMiddle/ACPP/Structure` | 0 | 1.57 s | 3.57 GB | `c3cd5f3d62fc2d27` |
| `PosetSharedMiddle/ACPP/ChooseTriple` | 0 | 2.16 s | 3.54 GB | `9f7e232b4117ff5b` |
| `PosetSharedMiddle/ACPP/Displacement` | 0 | 2.60 s | 3.64 GB | `068807fd3d6bb45b` |
| `PosetSharedMiddle/ACPP/Theorem13` | 0 | 1.39 s | 3.53 GB | `2709f0fcdaee4019` |
| `PosetSharedMiddle/ACPP/CaseA` | 0 | 2.18 s | 3.41 GB | `3d56f2723700bdfa` |
| `PosetSharedMiddle/ACPP/PackedMono` | 0 | 6.29 s | 2.92 GB | `f17ce9447b202c70` |
| `PosetSharedMiddle/ACPP/CaseC` | 0 | 2.93 s | 3.59 GB | `314888e10879bc36` |
| `PosetSharedMiddle/ACPP/CaseDIneq` | 0 | 4.19 s | 3.66 GB | `b6269e0281fda5fa` |
| `PosetSharedMiddle/ACPP/ListExt` | 0 | 0.85 s | 1.75 GB | `06c88e37df7ede77` |
| `PosetSharedMiddle/ACPP/Fishburn` | 0 | 2.09 s | 2.32 GB | `9c65ab0077009109` |
| `PosetSharedMiddle/ACPP/Positions` | 0 | 1.12 s | 2.31 GB | `248fa533df60cca1` |
| `PosetSharedMiddle/ACPP/LinExtList` | 0 | 0.95 s | 2.15 GB | `2400d6f33bad58d5` |
| `PosetSharedMiddle/ACPP/CrossProduct` | 0 | 1.48 s | 3.43 GB | `c6d348ca9a7ac7eb` |
| `PosetSharedMiddle/ACPP/LogConcave` | 0 | 1.08 s | 1.94 GB | `d8ea3be2df12632c` |
| `PosetSharedMiddle/ACPP/CaseBIneq` | 0 | 3.86 s | 2.85 GB | `4381f80fb941db32` |
| `PosetSharedMiddle/ACPP/Shift` | 0 | 1.44 s | 3.39 GB | `23112cc0f6eb5ef9` |
| `PosetSharedMiddle/ACPP/PairSeq` | 0 | 1.78 s | 3.44 GB | `f4e5cbe67acf1004` |
| `PosetSharedMiddle/ACPP/Promotion` | 0 | 1.32 s | 3.41 GB | `8fdf30b86f12cfb1` |
| `PosetSharedMiddle/ACPP/Lemma23` | 0 | 1.59 s | 3.43 GB | `708459c9a9433748` |
| `PosetSharedMiddle/ACPP/KSSeq` | 0 | 1.15 s | 3.40 GB | `3c654bac734992f8` |
| `PosetSharedMiddle/ACPP/PackingSeq` | 0 | 2.56 s | 2.44 GB | `8acf8ac29c0d5aaa` |
| `PosetSharedMiddle/ACPP/Packing` | 0 | 1.30 s | 3.51 GB | `045213baea7792a3` |
| `PosetSharedMiddle/ACPP/CaseB` | 0 | 1.81 s | 3.52 GB | `b0b85bf3181119c8` |
| `PosetSharedMiddle/ACPP/KahnLinialSeq` | 0 | 1.27 s | 2.51 GB | `82702931caa95c54` |
| `PosetSharedMiddle/ACPP/KahnLinial` | 0 | 1.21 s | 3.41 GB | `fbb242d80eda8a97` |
| `PosetSharedMiddle/ACPP/AlexandrovFenchel` | 0 | 1.47 s | 2.95 GB | `98088dd717310913` |
| `PosetSharedMiddle/ACPP/ChainVolume` | 0 | 1.45 s | 3.00 GB | `c9c8c4677690bae1` |
| `PosetSharedMiddle/ACPP/OrderSlice` | 0 | 1.06 s | 2.24 GB | `f51d71a758b133cd` |
| `PosetSharedMiddle/ACPP/SliceVolume` | 0 | 2.10 s | 3.58 GB | `cf7867ab3fe8cffb` |
| `PosetSharedMiddle/ACPP/Subdivision` | 0 | 1.23 s | 2.44 GB | `3f61848adace934e` |
| `PosetSharedMiddle/ACPP/StronglyIsomorphic` | 0 | 1.48 s | 3.03 GB | `127dd1f19a65a49e` |
| `PosetSharedMiddle/ACPP/SlicePolytope` | 0 | 1.59 s | 3.57 GB | `e0b07a87696c8e3a` |
| `PosetSharedMiddle/ACPP/KahnSaks` | 0 | 1.81 s | 3.57 GB | `a30b101e8c86151a` |
| `PosetSharedMiddle/ACPP/PrekopaLeindler` | 0 | 1.69 s | 3.06 GB | `d8c11f864aeebce2` |
| `PosetSharedMiddle/ACPP/BrunnMinkowski` | 0 | 1.90 s | 3.08 GB | `b6770d56fea94dfc` |
| `PosetSharedMiddle/ACPP/MinkowskiQuadratic` | 0 | 2.32 s | 3.13 GB | `df39ab64a9745959` |
| `PosetSharedMiddle/Main` | 0 | 1.28 s | 3.70 GB | `ce6bbeadc9e492c8` |

All 55 sources are byte-identical to the blobs of `8bcdc440b` (`tables9.py` compares each file with `git show 8bcdc440b:lean/<path>`). The log records `HEAD` = `8bcdc440b` and no uncommitted change under `lean/` outside `lean/docs/` (`git status --porcelain -- lean ':(exclude)lean/docs'`); the only uncommitted file under `lean/` was `lean/docs/poset-shared-middle-budget.md`, which the report commit updates. The 49 modules that this lane did not change have the same hashes as in §VIII.4. `ACPP/Defs`, `ACPP/StronglyIsomorphic` and `Main` changed as described in §IX.3, and the three modules `PrekopaLeindler`, `BrunnMinkowski` and `MinkowskiQuadratic` are new. The per-module logs contain no warning or error. Besides the timing line, their only output is that of the two `#print axioms` commands in `PosetPairShuffle.lean` (PR #122), which list `[propext, Classical.choice, Quot.sound]`.

The runs of §§IX.4–IX.7 and §IX.10 were first made on `8d37ed539` (fresh build `2026-12-11T03:42:35Z` to `03:44:08Z`). Every module and command exited 0, with the outputs recorded below. The docstring correction of `8bcdc440b` changed `PrekopaLeindler.lean`, so all of them were made again; the runs recorded here are those on `8bcdc440b`.

## IX.5 Axiom audit

The driver `Audit318i.lean` (Appendix AA, SHA-256 `3b734dadb1ccd9fd4d944cc944a40a5ae350913e3ff7bc5860932a1d01a3e8ab`) imports `MathProofs.PosetSharedMiddle.Main`. It prints:

- the axioms of all 26 new theorems of this lane and of the 107 declarations of `Audit318h.lean` (Appendix X);
- the types of 14 new theorems and of the 33 of Appendix X;
- the definitions of the new hypothesis and of `binomPoly`, and the 21 definitions of Appendix X.

`#print axioms` follows dependencies transitively, so the line for `headline_of_alexandrovFenchelStronglyIsomorphicInner` covers every lemma that it uses. It was run against the oleans of §IX.4:

```
$ systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 \
    env LEAN_PATH=<toolchain lib>:<Mathlib and its dependencies>:<oleans of §IX.4> lean Audit318i.lean
```

Exit 0 (1.42 s, 3.70 GB). Output (SHA-256 `3301106080aab4b8a5661dcc8f5b3179fbe8d5fb51b136415e7c31256ae18537`):

```
'PosetSharedMiddle.headline_of_alexandrovFenchelStronglyIsomorphicInner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.alexandrovFenchelStronglyIsomorphic_of_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.AlexandrovFenchelStronglyIsomorphic.inner' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.mul_le_sq_of_first_or_last' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.mul_le_sq_of_le_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.minkowskiQuadratic' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.minkowskiQuadratic_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.binomPoly_mul_le_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.nonneg_of_binomPoly_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.add_mul_pow_eq_binomPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.binomPoly_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.continuous_binomPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.binomPoly_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.brunnMinkowski_plane' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.brunnMinkowski_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.brunnMinkowski' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.ofReal_pow_rpow_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_smul_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.brunnMinkowski_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.finCons_smul_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.prekopaLeindler_line' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.prekopaLeindler_line_normalized' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.measurable_volume_levelSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.lintegral_eq_lintegral_volume_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.brunnMinkowski_line' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.brunnMinkowski_line_of_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_alexandrovFenchelStronglyIsomorphic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.headline_of_alexandrovFenchel' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.alexandrovFenchelStronglyIsomorphic_of_twoBodies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.ksLogConcave_of_alexandrovFenchelStronglyIsomorphic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.ksLogConcave_of_alexandrovFenchel' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pairSeq_mul_le_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_smul_orderSlice_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.slice_sum_eq_bernstein' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.AlexandrovFenchelStronglyIsomorphic.of_fintype' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.volume_smul_add_smul_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bernstein_coeff_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.map_subdivPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.natDegree_linear_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.natDegree_map_subdivPoly_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.eval_map_subdivPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.sum_subdivCoeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.subdivCoeff_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.continuous_subdivCoeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.mul_le_sq_of_subdivCoeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.vectorSpan_smul_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.normalFace_eq_sSup' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.normalFace_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.normalFace_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.normalFace_smul_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.stronglyIsomorphic_smul_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsPolytope.isConvexBody' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsPolytope.smul_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.image_smul_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_image_funCongrLeft' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.dotProduct_funCongrLeft' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.normalFace_image' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.finrank_vectorSpan_image' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.StronglyIsomorphic.image' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsPolytope.image' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.interior_image_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.exists_levelShift_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.zeroOneSet_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.mem_zeroOneSet_of_mem_extremePoints' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.orderSlice_eq_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.isPolytope_orderSlice' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.interior_orderSlice_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.stronglyIsomorphic_orderSlice' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.weightedMean_mem_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.smul_orderSlice_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_orderSlice' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_orderSlice_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_sliceCell' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.sliceCell_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.sliceCell_eq_preimage' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.card_between' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.card_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_sliceExt_not_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.orderSlice_subset_union' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.sliceCell_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.orderSlice_minkowski' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.isCompact_orderSlice' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.convex_orderSlice' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.zero_mem_orderSlice_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.upperIndicator_mem_orderSlice_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_chainSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.sum_volume_chainSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_chainSet_equiv_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_not_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_eq_add_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.measurePreserving_shear' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_subtype_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.val_eq_lowerCount' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.kahnLinial_of_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.sum_le_one_sub_exp_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.exists_one_add_pow_le_exp_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.one_add_pow_le_exp_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsLCSeq.mul_sub_le_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_kahnLinial_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_kahnLinial_packing_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.ksPacking_of_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftCaseB_of_logConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.caseB_height_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.one_third_le_of_isLCSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.exists_one_add_pow_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pow_lt_of_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.exists_isPacked' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsPacked.seqHeight_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsPacked.seqHeight_le_of_isLCSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsLCSeq.sum_mul_le_sq_div' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsLCSeq.sum_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsLCSeq.mul_tail_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsLCSeq.le_geom' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.sum_mul_ge_of_le_geom' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.isLCSeq_pairSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pairSeq_succ_le_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.prob_promote' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.PromSteps.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.PromSteps.exists_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.LinExt.exists_moveRight' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pairSeq_noGap' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pairSeq_one_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pairSeq_two_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.sum_pairSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.height_sub_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.prob_succ_eq_prob_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_kahnLinial_packing_caseB' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_bft' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_cited' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftCaseDIneq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftCrossProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.components' depends on axioms: [propext, Classical.choice, Quot.sound]
headline_of_alexandrovFenchelStronglyIsomorphicInner : AlexandrovFenchelStronglyIsomorphicInner → Headline
alexandrovFenchelStronglyIsomorphic_of_inner : AlexandrovFenchelStronglyIsomorphicInner →
  AlexandrovFenchelStronglyIsomorphic
AlexandrovFenchelStronglyIsomorphic.inner : AlexandrovFenchelStronglyIsomorphic →
  AlexandrovFenchelStronglyIsomorphicInner
@mul_le_sq_of_first_or_last : ∀ {n : ℕ} {K L : Set (Fin n → ℝ)},
  IsConvexBody K →
    IsConvexBody L →
      (interior K).Nonempty →
        (interior L).Nonempty →
          ∀ (V : ℕ → ℝ),
            (∀ (a b : ℝ),
                0 < a →
                  0 < b →
                    MeasureTheory.volume (a • K + b • L) =
                      ENNReal.ofReal (∑ i ∈ Finset.range (n + 1), ↑(n.choose i) * a ^ (n - i) * b ^ i * V i)) →
              ∀ {i : ℕ}, 1 ≤ i → i + 1 ≤ n → i = 1 ∨ i + 1 = n → V (i - 1) * V (i + 1) ≤ V i ^ 2
@mul_le_sq_of_le_three : ∀ {n : ℕ},
  n ≤ 3 →
    ∀ {K L : Set (Fin n → ℝ)},
      IsConvexBody K →
        IsConvexBody L →
          (interior K).Nonempty →
            (interior L).Nonempty →
              ∀ (V : ℕ → ℝ),
                (∀ (a b : ℝ),
                    0 < a →
                      0 < b →
                        MeasureTheory.volume (a • K + b • L) =
                          ENNReal.ofReal (∑ i ∈ Finset.range (n + 1), ↑(n.choose i) * a ^ (n - i) * b ^ i * V i)) →
                  ∀ (i : ℕ), 1 ≤ i → i + 1 ≤ n → V (i - 1) * V (i + 1) ≤ V i ^ 2
@minkowskiQuadratic : ∀ {n : ℕ},
  2 ≤ n →
    ∀ {K L : Set (Fin n → ℝ)},
      IsConvexBody K →
        IsConvexBody L →
          (interior K).Nonempty →
            ∀ (V : ℕ → ℝ),
              (∀ (a b : ℝ),
                  0 < a →
                    0 < b →
                      MeasureTheory.volume (a • K + b • L) =
                        ENNReal.ofReal (∑ i ∈ Finset.range (n + 1), ↑(n.choose i) * a ^ (n - i) * b ^ i * V i)) →
                V 0 * V 2 ≤ V 1 ^ 2
@minkowskiQuadratic_symm : ∀ {n : ℕ},
  2 ≤ n →
    ∀ {K L : Set (Fin n → ℝ)},
      IsConvexBody K →
        IsConvexBody L →
          (interior L).Nonempty →
            ∀ (V : ℕ → ℝ),
              (∀ (a b : ℝ),
                  0 < a →
                    0 < b →
                      MeasureTheory.volume (a • K + b • L) =
                        ENNReal.ofReal (∑ i ∈ Finset.range (n + 1), ↑(n.choose i) * a ^ (n - i) * b ^ i * V i)) →
                V (n - 2) * V n ≤ V (n - 1) ^ 2
@binomPoly_mul_le_sq : ∀ {n : ℕ},
  2 ≤ n →
    ∀ {V : ℕ → ℝ},
      (∀ (t : ℝ), 0 < t → 0 < binomPoly n V t) →
        (ConcaveOn ℝ (Set.Ioi 0) fun t => binomPoly n V t ^ (↑n)⁻¹) → V 0 * V 2 ≤ V 1 ^ 2
@brunnMinkowski_plane : ∀ {A B : Set (Fin 2 → ℝ)},
  IsCompact A →
    IsCompact B →
      A.Nonempty →
        B.Nonempty →
          √(MeasureTheory.volume A).toReal + √(MeasureTheory.volume B).toReal ≤ √(MeasureTheory.volume (A + B)).toReal
@brunnMinkowski_add : ∀ {n : ℕ},
  n ≠ 0 →
    ∀ {A B : Set (Fin n → ℝ)},
      IsCompact A →
        IsCompact B →
          A.Nonempty →
            B.Nonempty →
              MeasureTheory.volume A ^ (↑n)⁻¹ + MeasureTheory.volume B ^ (↑n)⁻¹ ≤ MeasureTheory.volume (A + B) ^ (↑n)⁻¹
@brunnMinkowski : ∀ {n : ℕ} {A B : Set (Fin n → ℝ)},
  IsCompact A →
    IsCompact B →
      A.Nonempty →
        B.Nonempty →
          ∀ {θ : ℝ},
            0 < θ →
              θ < 1 →
                ENNReal.ofReal (1 - θ) * MeasureTheory.volume A ^ (↑n)⁻¹ +
                    ENNReal.ofReal θ * MeasureTheory.volume B ^ (↑n)⁻¹ ≤
                  MeasureTheory.volume ((1 - θ) • A + θ • B) ^ (↑n)⁻¹
@brunnMinkowski_mul : ∀ {n : ℕ} {A B C : Set (Fin n → ℝ)},
  IsCompact A →
    IsCompact B →
      MeasurableSet C →
        ∀ {θ : ℝ},
          0 < θ →
            θ < 1 →
              (∀ x ∈ A, ∀ y ∈ B, (1 - θ) • x + θ • y ∈ C) →
                MeasureTheory.volume A ^ (1 - θ) * MeasureTheory.volume B ^ θ ≤ MeasureTheory.volume C
@prekopaLeindler_line : ∀ {f g h : ℝ → ENNReal},
  Measurable f →
    Measurable g →
      Measurable h →
        ⨆ x, f x ≠ ⊤ →
          ⨆ y, g y ≠ ⊤ →
            ∀ {θ : ℝ},
              0 < θ →
                θ < 1 →
                  (∀ (x y : ℝ), f x ^ (1 - θ) * g y ^ θ ≤ h ((1 - θ) * x + θ * y)) →
                    (∫⁻ (x : ℝ), f x) ^ (1 - θ) * (∫⁻ (y : ℝ), g y) ^ θ ≤ ∫⁻ (z : ℝ), h z
@brunnMinkowski_line : ∀ {S T U : Set ℝ},
  MeasurableSet S →
    MeasurableSet T →
      S.Nonempty →
        T.Nonempty →
          ∀ {θ : ℝ},
            0 ≤ θ →
              θ ≤ 1 →
                (∀ x ∈ S, ∀ y ∈ T, (1 - θ) * x + θ * y ∈ U) →
                  ENNReal.ofReal (1 - θ) * MeasureTheory.volume S + ENNReal.ofReal θ * MeasureTheory.volume T ≤
                    MeasureTheory.volume U
headline_of_alexandrovFenchelStronglyIsomorphic : AlexandrovFenchelStronglyIsomorphic → Headline
ksLogConcave_of_alexandrovFenchelStronglyIsomorphic : AlexandrovFenchelStronglyIsomorphic → KSLogConcave
alexandrovFenchelStronglyIsomorphic_of_twoBodies : AlexandrovFenchelTwoBodies → AlexandrovFenchelStronglyIsomorphic
AlexandrovFenchelStronglyIsomorphic.of_fintype : AlexandrovFenchelStronglyIsomorphic →
  ∀ {ι : Type u_1} [inst : Fintype ι],
    1 ≤ Fintype.card ι →
      ∀ {K L : Set (ι → ℝ)},
        IsPolytope K →
          IsPolytope L →
            (interior K).Nonempty →
              (interior L).Nonempty →
                StronglyIsomorphic K L →
                  ∀ (V : ℕ → ℝ),
                    (∀ (a b : ℝ),
                        0 < a →
                          0 < b →
                            MeasureTheory.volume (a • K + b • L) =
                              ENNReal.ofReal
                                (∑ i ∈ Finset.range (Fintype.card ι + 1),
                                  ↑((Fintype.card ι).choose i) * a ^ (Fintype.card ι - i) * b ^ i * V i)) →
                      ∀ (i : ℕ), 1 ≤ i → i + 1 ≤ Fintype.card ι → V (i - 1) * V (i + 1) ≤ V i ^ 2
@pairSeq_mul_le_sq : ∀ {β : Type u_1} [inst : PartialOrder β] [inst_1 : Fintype β],
  AlexandrovFenchelStronglyIsomorphic →
    ∀ {x y : β}, Incomp x y → ∀ {i : ℕ}, 1 ≤ i → pairSeq x y i * pairSeq x y (i + 2) ≤ pairSeq x y (i + 1) ^ 2
@volume_smul_orderSlice_add_smul : ∀ {β : Type u_1} [inst : PartialOrder β] [inst_1 : Fintype β]
  [inst_2 : DecidableEq β] {x y : β} (hxy : x ≠ y) {m : ℕ},
  Fintype.card β = m + 1 →
    ∀ {ε : ℝ},
      0 < ε →
        ε < 1 →
          ∀ {a b : ℝ},
            0 < a →
              0 < b →
                MeasureTheory.volume (a • orderSlice hxy ε + b • orderSlice hxy (1 - ε)) =
                  ENNReal.ofReal
                    (∑ i ∈ Finset.range (m + 1),
                      ↑(m.choose i) * a ^ (m - i) * b ^ i *
                        subdivCoeff m (fun j => ↑(Nat.card (LinExt β)) * pairSeq x y (j + 1) / ↑m.factorial) ε i)
mul_le_sq_of_subdivCoeff : ∀ (m : ℕ) (W : ℕ → ℝ) {i : ℕ},
  1 ≤ i →
    i + 1 ≤ m →
      (∀ ε ∈ Set.Ioo 0 1, subdivCoeff m W ε (i - 1) * subdivCoeff m W ε (i + 1) ≤ subdivCoeff m W ε i ^ 2) →
        W (i - 1) * W (i + 1) ≤ W i ^ 2
sum_subdivCoeff : ∀ (m : ℕ) (W : ℕ → ℝ) (ε : ℝ) {a : ℝ},
  a ≠ 0 →
    ∀ (b : ℝ),
      ∑ i ∈ Finset.range (m + 1), ↑(m.choose i) * a ^ (m - i) * b ^ i * subdivCoeff m W ε i =
        ∑ j ∈ Finset.range (m + 1), ↑(m.choose j) * ((1 - ε) * a + ε * b) ^ (m - j) * (ε * a + (1 - ε) * b) ^ j * W j
subdivCoeff_zero : ∀ (m : ℕ) (W : ℕ → ℝ) {i : ℕ}, i ≤ m → subdivCoeff m W 0 i = W i
@stronglyIsomorphic_smul_add_smul : ∀ {ι : Type u_1} [inst : Fintype ι] (K L : Set (ι → ℝ)) {a b a' b' : ℝ},
  0 < a → 0 < b → 0 < a' → 0 < b' → StronglyIsomorphic (a • K + b • L) (a' • K + b' • L)
@isPolytope_orderSlice : ∀ {β : Type u_1} [inst : PartialOrder β] [Fintype β] [inst_2 : DecidableEq β] {x y : β}
  (hxy : x ≠ y), ¬y ≤ x → ∀ {c : ℝ}, 0 < c → c < 1 → IsPolytope (orderSlice hxy c)
@interior_orderSlice_nonempty : ∀ {β : Type u_1} [inst : PartialOrder β] [Fintype β] [inst_2 : DecidableEq β] {x y : β}
  (hxy : Incomp x y) {c : ℝ}, 0 < c → c < 1 → (interior (orderSlice ⋯ c)).Nonempty
@stronglyIsomorphic_orderSlice : ∀ {β : Type u_1} [inst : PartialOrder β] [inst_1 : Fintype β] [inst_2 : DecidableEq β]
  {x y : β} (hxy : x ≠ y) {c c' : ℝ},
  0 < c → c < 1 → 0 < c' → c' < 1 → StronglyIsomorphic (orderSlice hxy c) (orderSlice hxy c')
@orderSlice_eq_convexHull : ∀ {β : Type u_1} [inst : PartialOrder β] [Fintype β] [inst_2 : DecidableEq β] {x y : β}
  (hxy : x ≠ y) {c : ℝ},
  c = 0 ∨ c = 1 → orderSlice hxy c = (convexHull ℝ) (orderSlice hxy c ∩ zeroOneSet { z // z ≠ y })
headline_of_alexandrovFenchel : AlexandrovFenchelTwoBodies → Headline
ksLogConcave_of_alexandrovFenchel : AlexandrovFenchelTwoBodies → KSLogConcave
@bernstein_coeff_eq : ∀ {m : ℕ} {V W : ℕ → ℝ},
  (∀ c ∈ Set.Ioo 0 1,
      ∑ j ∈ Finset.range (m + 1), ↑(m.choose j) * (1 - c) ^ (m - j) * c ^ j * V j =
        ∑ j ∈ Finset.range (m + 1), ↑(m.choose j) * (1 - c) ^ (m - j) * c ^ j * W j) →
    ∀ j ≤ m, V j = W j
@volume_orderSlice : ∀ {β : Type u_1} [inst : PartialOrder β] [inst_1 : Fintype β] [inst_2 : DecidableEq β] {x y : β}
  (hxy : x ≠ y) {c : ℝ},
  0 < c →
    c < 1 →
      MeasureTheory.volume (orderSlice hxy c) =
        ENNReal.ofReal
          (↑(Nat.card (LinExt β)) *
            ∑ k ∈ Finset.Ico 1 (Fintype.card β), sliceCoeff (Fintype.card β) k c * pairSeq x y k)
@orderSlice_minkowski : ∀ {β : Type u_1} [inst : PartialOrder β] [inst_1 : DecidableEq β] {x y : β} (hxy : x ≠ y)
  {c : ℝ}, 0 < c → c < 1 → (1 - c) • orderSlice hxy 0 + c • orderSlice hxy 1 = orderSlice hxy c
@volume_chainSet : ∀ {ι : Type u_1} [inst : Fintype ι] {p : ι → ℕ},
  Function.Injective p →
    ∀ {S : Set ℝ},
      MeasurableSet S →
        MeasureTheory.volume (chainSet p S) = MeasureTheory.volume S ^ Fintype.card ι / ↑(Fintype.card ι).factorial
headline_of_logConcave : KSLogConcave → Headline
kahnLinial_of_logConcave : KSLogConcave → KahnLinial
@sum_le_one_sub_exp_mul : ∀ {a b : ℕ → ℝ},
  IsLCSeq a →
    IsLCSeq b →
      ∀ {N : ℕ},
        (∀ (i : ℕ), N ≤ i → a i = 0) →
          a 1 = b 1 →
            0 < a 1 →
              a 2 + b 2 ≤ a 1 + b 1 →
                ∑ i ∈ Finset.Ico 1 N, ↑i * b i ≤ ∑ i ∈ Finset.Ico 1 N, ↑i * a i →
                  ∑ i ∈ Finset.Ico 1 N, b i ≤
                    (1 - Real.exp (-1)) * (∑ i ∈ Finset.Ico 1 N, a i + ∑ i ∈ Finset.Ico 1 N, b i)
@exists_one_add_pow_le_exp_mul : ∀ {d : ℝ}, 0 < d → ∃ J, 0 < ↑J * d ∧ (1 + d) ^ J ≤ Real.exp 1 * (↑J * d)
headline_of_kahnLinial_logConcave : KahnLinial → KSLogConcave → Headline
headline_of_kahnLinial_packing_logConcave : KahnLinial → KSPacking → KSLogConcave → Headline
ksPacking_of_logConcave : KSLogConcave → KSPacking
bftCaseB_of_logConcave : KSLogConcave → BFTCaseB
@isLCSeq_pairSeq : ∀ {α : Type} [inst : PartialOrder α] [inst_1 : Fintype α],
  KSLogConcave → ∀ {x y : α}, Incomp x y → IsLCSeq (pairSeq x y)
@pairSeq_succ_le_add : ∀ {α : Type u_1} [inst : PartialOrder α] [inst_1 : Fintype α] {x y : α},
  Incomp x y → ∀ {i : ℕ}, 1 ≤ i → pairSeq x y (i + 1) ≤ pairSeq x y i + pairSeq x y (i + 2)
@exists_isPacked : ∀ {l : ℕ} {q u : ℝ}, 0 < q → 0 < u → u ≤ 1 → PackLevel l q u → ∃ a b, IsPacked q u a b
@IsPacked.seqHeight_le_of_isLCSeq : ∀ {q u : ℝ} {a' b' : ℕ → ℝ},
  IsPacked q u a' b' →
    ∀ {a b : ℕ → ℝ},
      IsLCSeq a →
        IsLCSeq b →
          ∀ {N : ℕ},
            (∀ (i : ℕ), N ≤ i → a i = 0) →
              (∀ (i : ℕ), N ≤ i → b i = 0) →
                ∑ i ∈ Finset.Ico 1 N, b i = q →
                  b 1 = q * u →
                    ∑ i ∈ Finset.Ico 1 N, a i + ∑ i ∈ Finset.Ico 1 N, b i = 1 →
                      a 1 = b 1 →
                        a 2 + b 2 ≤ a 1 + b 1 →
                          (∀ (i : ℕ), 1 ≤ i → a (i + 1) ≤ a i + a (i + 2)) →
                            seqHeight a' b' ≤ ∑ i ∈ Finset.Ico 1 N, ↑i * a i - ∑ i ∈ Finset.Ico 1 N, ↑i * b i
@one_third_le_of_isLCSeq : ∀ {a b : ℕ → ℝ},
  IsLCSeq a →
    IsLCSeq b →
      ∀ {N : ℕ},
        (∀ (i : ℕ), N ≤ i → b i = 0) →
          a 1 = b 1 →
            0 < b 1 →
              ∑ i ∈ Finset.Ico 1 N, a i + ∑ i ∈ Finset.Ico 1 N, b i = 1 →
                a 2 + b 2 ≤ a 1 + b 1 →
                  ∑ i ∈ Finset.Ico 1 N, ↑i * a i - ∑ i ∈ Finset.Ico 1 N, ↑i * b i ≤ 1 - 3 * b 1 + 2 * b 2 →
                    1 / 3 ≤ ∑ i ∈ Finset.Ico 1 N, b i
def PosetSharedMiddle.AlexandrovFenchelStronglyIsomorphicInner : Prop :=
∀ (n : ℕ),
  1 ≤ n →
    ∀ (K L : Set (Fin n → ℝ)),
      IsPolytope K →
        IsPolytope L →
          (interior K).Nonempty →
            (interior L).Nonempty →
              StronglyIsomorphic K L →
                ∀ (V : ℕ → ℝ),
                  (∀ (a b : ℝ),
                      0 < a →
                        0 < b →
                          MeasureTheory.volume (a • K + b • L) =
                            ENNReal.ofReal (∑ i ∈ Finset.range (n + 1), ↑(n.choose i) * a ^ (n - i) * b ^ i * V i)) →
                    ∀ (i : ℕ), 2 ≤ i → i + 2 ≤ n → V (i - 1) * V (i + 1) ≤ V i ^ 2
def PosetSharedMiddle.binomPoly : ℕ → (ℕ → ℝ) → ℝ → ℝ :=
fun n V t => ∑ i ∈ Finset.range (n + 1), ↑(n.choose i) * t ^ i * V i
def PosetSharedMiddle.AlexandrovFenchelStronglyIsomorphic : Prop :=
∀ (n : ℕ),
  1 ≤ n →
    ∀ (K L : Set (Fin n → ℝ)),
      IsPolytope K →
        IsPolytope L →
          (interior K).Nonempty →
            (interior L).Nonempty →
              StronglyIsomorphic K L →
                ∀ (V : ℕ → ℝ),
                  (∀ (a b : ℝ),
                      0 < a →
                        0 < b →
                          MeasureTheory.volume (a • K + b • L) =
                            ENNReal.ofReal (∑ i ∈ Finset.range (n + 1), ↑(n.choose i) * a ^ (n - i) * b ^ i * V i)) →
                    ∀ (i : ℕ), 1 ≤ i → i + 1 ≤ n → V (i - 1) * V (i + 1) ≤ V i ^ 2
def PosetSharedMiddle.StronglyIsomorphic.{u_1} : {ι : Type u_1} → [Fintype ι] → Set (ι → ℝ) → Set (ι → ℝ) → Prop :=
fun {ι} [Fintype ι] K L =>
  ∀ (u : ι → ℝ),
    u ≠ 0 → Module.finrank ℝ ↥(vectorSpan ℝ (normalFace K u)) = Module.finrank ℝ ↥(vectorSpan ℝ (normalFace L u))
def PosetSharedMiddle.normalFace.{u_1} : {ι : Type u_1} → [Fintype ι] → Set (ι → ℝ) → (ι → ℝ) → Set (ι → ℝ) :=
fun {ι} [Fintype ι] K u => {x | x ∈ K ∧ ∀ y ∈ K, u ⬝ᵥ y ≤ u ⬝ᵥ x}
def PosetSharedMiddle.IsPolytope.{u_1} : {ι : Type u_1} → Set (ι → ℝ) → Prop :=
fun {ι} K => ∃ A, A.Finite ∧ A.Nonempty ∧ K = (convexHull ℝ) A
def PosetSharedMiddle.subdivPoly : ℕ → (ℕ → ℝ) → Polynomial (Polynomial ℝ) :=
fun m W =>
  ∑ j ∈ Finset.range (m + 1),
    Polynomial.C (Polynomial.C (↑(m.choose j) * W j)) *
        (Polynomial.C (1 - Polynomial.X) + Polynomial.C Polynomial.X * Polynomial.X) ^ (m - j) *
      (Polynomial.C Polynomial.X + Polynomial.C (1 - Polynomial.X) * Polynomial.X) ^ j
def PosetSharedMiddle.subdivCoeff : ℕ → (ℕ → ℝ) → ℝ → ℕ → ℝ :=
fun m W ε i => Polynomial.eval ε ((subdivPoly m W).coeff i) / ↑(m.choose i)
def PosetSharedMiddle.zeroOneSet.{u_1} : (ι : Type u_1) → Set (ι → ℝ) :=
fun ι => {s | ∀ (z : ι), s z = 0 ∨ s z = 1}
def PosetSharedMiddle.IsConvexBody.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [Module ℝ E] → [TopologicalSpace E] → Set E → Prop :=
fun {E} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] K => K.Nonempty ∧ IsCompact K ∧ Convex ℝ K
def PosetSharedMiddle.AlexandrovFenchelTwoBodies : Prop :=
∀ (n : ℕ),
  1 ≤ n →
    ∀ (K L : Set (Fin n → ℝ)),
      IsConvexBody K →
        IsConvexBody L →
          ∃ V,
            (∀ (a b : ℝ),
                0 < a →
                  0 < b →
                    MeasureTheory.volume (a • K + b • L) =
                      ENNReal.ofReal (∑ i ∈ Finset.range (n + 1), ↑(n.choose i) * a ^ (n - i) * b ^ i * V i)) ∧
              ∀ (i : ℕ), 1 ≤ i → i + 1 ≤ n → V (i - 1) * V (i + 1) ≤ V i ^ 2
def PosetSharedMiddle.orderPolytope.{u_1} : (β : Type u_1) → [PartialOrder β] → Set (β → ℝ) :=
fun β [PartialOrder β] => {t | (∀ (z w : β), z < w → t z ≤ t w) ∧ ∀ (z : β), t z ∈ Set.Icc 0 1}
def PosetSharedMiddle.orderSlice.{u_1} : {β : Type u_1} →
  [PartialOrder β] → [DecidableEq β] → {x y : β} → x ≠ y → ℝ → Set ({ z // z ≠ y } → ℝ) :=
fun {β} [PartialOrder β] [DecidableEq β] {x y} hxy c => {s | sliceExt hxy c s ∈ orderPolytope β}
def PosetSharedMiddle.sliceExt.{u_1} : {β : Type u_1} →
  [DecidableEq β] → {x y : β} → x ≠ y → ℝ → ({ z // z ≠ y } → ℝ) → β → ℝ :=
fun {β} [DecidableEq β] {x y} hxy c s z => if h : z = y then s ⟨x, hxy⟩ + c else s ⟨z, h⟩
def PosetSharedMiddle.Headline : Prop :=
∀ (D : ℕ),
  4 ≤ D →
    ∀ (α : Type) [inst : PartialOrder α] [inst_1 : Fintype α],
      (∃ x y, Incomp x y) → IsThin α D → c0 + 1 / (12 * ↑(F D)) < balance α
def PosetSharedMiddle.KSLogConcave : Prop :=
∀ (β : Type) [inst : PartialOrder β] [inst_1 : Fintype β] (x y : β),
  Incomp x y →
    ∀ (i : ℕ),
      1 ≤ i →
        ((prob fun L => ↑(↑L y) = ↑(↑L x) + i) * prob fun L => ↑(↑L y) = ↑(↑L x) + (i + 2)) ≤
            (prob fun L => ↑(↑L y) = ↑(↑L x) + (i + 1)) ^ 2 ∧
          ((prob fun L => ↑(↑L x) = ↑(↑L y) + i) * prob fun L => ↑(↑L x) = ↑(↑L y) + (i + 2)) ≤
            (prob fun L => ↑(↑L x) = ↑(↑L y) + (i + 1)) ^ 2
def PosetSharedMiddle.KahnLinial : Prop :=
∀ (β : Type) [inst : PartialOrder β] [inst_1 : Fintype β] (x y : β),
  x ≠ y → height x ≤ height y → (prob fun L => L.Before y x) ≤ 1 - Real.exp (-1)
def PosetSharedMiddle.KSPacking : Prop :=
∀ (β : Type) [inst : PartialOrder β] [inst_1 : Fintype β] (x y : β),
  Incomp x y →
    (prob fun L => L.Before y x) ≤ 67 / 242 →
      ∃ a b,
        IsPacked (prob fun L => L.Before y x) ((prob fun L => ↑(↑L x) = ↑(↑L y) + 1) / prob fun L => L.Before y x) a b ∧
          seqHeight a b ≤ height y - height x
def PosetSharedMiddle.BFTCaseB : Prop :=
∀ (β : Type) [inst : PartialOrder β] [inst_1 : Fintype β] (x y z : β),
  IsBFTTriple x y z → CaseB x y z → 1 / 3 ≤ prob fun L => L.Before y x
def PosetSharedMiddle.pairSeq.{u} : {α : Type u} → [PartialOrder α] → [Fintype α] → α → α → ℕ → ℝ :=
fun {α} [PartialOrder α] [Fintype α] x y i => prob fun L => ↑(↑L y) = ↑(↑L x) + i
structure PosetSharedMiddle.IsLCSeq (f : ℕ → ℝ) : Prop
number of parameters: 1
fields:
  PosetSharedMiddle.IsLCSeq.nonneg : ∀ (i : ℕ), 0 ≤ f i
  PosetSharedMiddle.IsLCSeq.logConcave : ∀ (i : ℕ), 1 ≤ i → f i * f (i + 2) ≤ f (i + 1) ^ 2
  PosetSharedMiddle.IsLCSeq.noGap : ∀ (i : ℕ), 1 ≤ i → f i = 0 → f (i + 1) = 0
constructor:
  PosetSharedMiddle.IsLCSeq.mk {f : ℕ → ℝ} (nonneg : ∀ (i : ℕ), 0 ≤ f i)
    (logConcave : ∀ (i : ℕ), 1 ≤ i → f i * f (i + 2) ≤ f (i + 1) ^ 2)
    (noGap : ∀ (i : ℕ), 1 ≤ i → f i = 0 → f (i + 1) = 0) : IsLCSeq f
def PosetSharedMiddle.prob.{u} : {α : Type u} →
  [inst : PartialOrder α] → [inst_1 : Fintype α] → (LinExt α → Prop) → ℝ :=
fun {α} [PartialOrder α] [Fintype α] E => ↑(Nat.card { L // E L }) / ↑(Nat.card (LinExt α))
def PosetSharedMiddle.LinExt.{u} : (α : Type u) → [PartialOrder α] → [Fintype α] → Type u :=
fun α [PartialOrder α] [Fintype α] => { r // StrictMono ⇑r }
```

All 133 declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. The 21 definitions printed both here and in §VIII.5 are byte for byte identical in the two outputs, and so are the types of the 33 theorems checked in both. `AlexandrovFenchelStronglyIsomorphicInner` and `binomPoly` are printed for the first time.

## IX.6 Source scan (forbidden constructs) and names

On the sources of `8bcdc440b`:

```
$ grep -rnw "sorry\|admit\|native_decide" lean/MathProofs/PosetSharedMiddle/
$ grep -rnE "^\s*(axiom|unsafe|@\[implemented_by|@\[extern)" lean/MathProofs/PosetSharedMiddle/
$ grep -rnw "sorry\|admit\|native_decide" lean/MathProofs/PosetPairShuffle.lean
```

No match; each exits 1. The new modules contain no `set_option` (`grep -n set_option` on the three files exits 1).

The name check of §V.6 (`gen_names.py` and `Clash.lean`, Appendix P, both unchanged) now lists 756 declarations (`names.txt` SHA-256 `25bfa5f2e244e9672fbc77ace24bd157567978e8101ae99cb4e0144bf7251f00`). These are the 728 of §VIII.6 and the 28 new declarations: `PrekopaLeindler` 6, `BrunnMinkowski` 7, `MinkowskiQuadratic` 14 and one of `Main`. Against the oleans of §IX.4 the check exits 0 (1.47 s) and prints:

```
ROOT CLASH: DependsOn Statement.lean
checked 756 names
```

The only match is `DependsOn` (`Statement.lean`), as in §V.6. None of the new names (`brunnMinkowski`, `prekopaLeindler_line`, `binomPoly`, `minkowskiQuadratic`, …) is a root-level name.

## IX.7 Independent kernel replay (`leanchecker`)

The command of §I.6 (`MemoryMax=4G`, `timeout 600`), against the oleans of §IX.4, for all 55 modules and a control (log start `2026-12-11T04:31:41Z`, end `2026-12-11T04:32:52Z`):

| Module | exit | wall | max RSS |
|---|---|---|---|
| `MathProofs.PosetSharedMiddle.Statement` | 0 | 1.30 s | 1.84 GB |
| `MathProofs.PosetPairShuffle` | 0 | 1.45 s | 2.99 GB |
| `MathProofs.PosetSharedMiddle.Extension` | 0 | 1.23 s | 2.99 GB |
| `MathProofs.PosetSharedMiddle.Imposed` | 0 | 1.25 s | 2.99 GB |
| `MathProofs.PosetSharedMiddle.Chain` | 0 | 1.28 s | 2.99 GB |
| `MathProofs.PosetSharedMiddle.Binomial` | 0 | 1.15 s | 1.90 GB |
| `MathProofs.PosetSharedMiddle.SharedMiddle` | 0 | 1.25 s | 2.99 GB |
| `MathProofs.PosetSharedMiddle.MarkedPath` | 0 | 1.28 s | 2.99 GB |
| `MathProofs.PosetSharedMiddle.FirstVertex` | 0 | 1.24 s | 2.99 GB |
| `MathProofs.PosetSharedMiddle.Margin` | 0 | 1.02 s | 1.90 GB |
| `MathProofs.PosetSharedMiddle.Balance` | 0 | 1.25 s | 2.99 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Expect` | 0 | 1.27 s | 2.99 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Packed` | 0 | 1.19 s | 2.07 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Defs` | 0 | 1.23 s | 3.01 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Swap` | 0 | 1.34 s | 2.99 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Component` | 0 | 1.34 s | 3.01 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseD` | 0 | 1.45 s | 3.11 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Dual` | 0 | 1.25 s | 3.01 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Structure` | 0 | 1.31 s | 3.10 GB |
| `MathProofs.PosetSharedMiddle.ACPP.ChooseTriple` | 0 | 1.35 s | 3.10 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Displacement` | 0 | 1.46 s | 3.11 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Theorem13` | 0 | 1.27 s | 3.11 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseA` | 0 | 1.29 s | 3.01 GB |
| `MathProofs.PosetSharedMiddle.ACPP.PackedMono` | 0 | 1.37 s | 2.43 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseC` | 0 | 1.37 s | 3.11 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseDIneq` | 0 | 2.14 s | 3.11 GB |
| `MathProofs.PosetSharedMiddle.ACPP.ListExt` | 0 | 0.89 s | 1.47 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Fishburn` | 0 | 1.21 s | 1.97 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Positions` | 0 | 1.04 s | 1.97 GB |
| `MathProofs.PosetSharedMiddle.ACPP.LinExtList` | 0 | 1.04 s | 1.85 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CrossProduct` | 0 | 1.25 s | 3.02 GB |
| `MathProofs.PosetSharedMiddle.ACPP.LogConcave` | 0 | 1.02 s | 1.61 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseBIneq` | 0 | 1.23 s | 2.43 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Shift` | 0 | 1.39 s | 3.00 GB |
| `MathProofs.PosetSharedMiddle.ACPP.PairSeq` | 0 | 1.52 s | 3.00 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Promotion` | 0 | 1.32 s | 2.99 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Lemma23` | 0 | 1.39 s | 3.00 GB |
| `MathProofs.PosetSharedMiddle.ACPP.KSSeq` | 0 | 1.24 s | 3.01 GB |
| `MathProofs.PosetSharedMiddle.ACPP.PackingSeq` | 0 | 1.19 s | 2.06 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Packing` | 0 | 1.25 s | 3.10 GB |
| `MathProofs.PosetSharedMiddle.ACPP.CaseB` | 0 | 1.36 s | 3.10 GB |
| `MathProofs.PosetSharedMiddle.ACPP.KahnLinialSeq` | 0 | 1.10 s | 2.17 GB |
| `MathProofs.PosetSharedMiddle.ACPP.KahnLinial` | 0 | 1.23 s | 3.02 GB |
| `MathProofs.PosetSharedMiddle.ACPP.AlexandrovFenchel` | 0 | 1.13 s | 2.60 GB |
| `MathProofs.PosetSharedMiddle.ACPP.ChainVolume` | 0 | 1.18 s | 2.61 GB |
| `MathProofs.PosetSharedMiddle.ACPP.OrderSlice` | 0 | 1.04 s | 1.89 GB |
| `MathProofs.PosetSharedMiddle.ACPP.SliceVolume` | 0 | 1.37 s | 3.11 GB |
| `MathProofs.PosetSharedMiddle.ACPP.Subdivision` | 0 | 1.11 s | 2.09 GB |
| `MathProofs.PosetSharedMiddle.ACPP.StronglyIsomorphic` | 0 | 1.23 s | 2.62 GB |
| `MathProofs.PosetSharedMiddle.ACPP.SlicePolytope` | 0 | 1.32 s | 3.12 GB |
| `MathProofs.PosetSharedMiddle.ACPP.KahnSaks` | 0 | 1.32 s | 3.15 GB |
| `MathProofs.PosetSharedMiddle.ACPP.PrekopaLeindler` | 0 | 1.21 s | 2.68 GB |
| `MathProofs.PosetSharedMiddle.ACPP.BrunnMinkowski` | 0 | 1.21 s | 2.68 GB |
| `MathProofs.PosetSharedMiddle.ACPP.MinkowskiQuadratic` | 0 | 1.27 s | 2.70 GB |
| `MathProofs.PosetSharedMiddle.Main` | 0 | 1.28 s | 3.28 GB |
| `MathProofs.PosetSharedMiddle.NoSuchModule` | 1 | 0.53 s | 0.13 GB |

All 55 modules exit 0; the largest RSS was 3.28 GB. The control, a module that does not exist, exits 1 with `uncaught exception: Could not find any oleans for: MathProofs.PosetSharedMiddle.NoSuchModule`, so a module that was not checked cannot pass silently.

## IX.8 Negative control and continuous integration

`Neg318i.lean` (Appendix AB, SHA-256 `9737e763d4453e2b8d1a171402c28779bf033b6a6de59aa7f09752eb1e0bdf5c`) postulates `AlexandrovFenchelStronglyIsomorphicInner` as an axiom, proves it a second time with `sorry`, and derives `Headline` from each with `headline_of_alexandrovFenchelStronglyIsomorphicInner`. Same command as §IX.5; exit 0 (1.08 s, 3.69 GB). Output:

```
Neg318i.lean:6:8: warning: declaration uses `sorry`
'neg_headline' depends on axioms: [neg_alexandrovFenchelSIInner, propext, Classical.choice, Quot.sound]
'neg_headline_sorry' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_alexandrovFenchelStronglyIsomorphicInner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

So a postulated or `sorry`-proved hypothesis shows up in `#print axioms`, and `headline_of_alexandrovFenchelStronglyIsomorphicInner` itself uses neither.

**Continuous integration.** The same workflow as §I.8. Every push of this lane passed, on both events.

| Commit | Event | Run | Conclusion | Created → updated (UTC) |
|---|---|---|---|---|
| `3d9b87d44` (Part VIII's last) | push | [48698397226](https://github.com/derekblair/math-proofs/actions/runs/48698397226) | success | 2026-12-11 02:28:30 → 02:30:38 |
| `3d9b87d44` | pull_request | [48698403184](https://github.com/derekblair/math-proofs/actions/runs/48698403184) | success | 2026-12-11 02:28:33 → 02:30:50 |
| `8d37ed539` | push | [48708020906](https://github.com/derekblair/math-proofs/actions/runs/48708020906) | success | 2026-12-11 03:44:18 → 04:04:32 |
| `8d37ed539` | pull_request | [48708027772](https://github.com/derekblair/math-proofs/actions/runs/48708027772) | success | 2026-12-11 03:44:21 → 04:08:46 |
| `8bcdc440b` (final Lean sources) | push | [48710677343](https://github.com/derekblair/math-proofs/actions/runs/48710677343) | success | 2026-12-11 04:05:59 → 04:08:08 |
| `8bcdc440b` | pull_request | [48710683933](https://github.com/derekblair/math-proofs/actions/runs/48710683933) | success | 2026-12-11 04:06:02 → 04:29:43 |

The logs of the four runs on `8d37ed539` and `8bcdc440b` were downloaded with `gh run view <run> --log` and checked with `logcheck8.py` (Appendix Z, unchanged) against the module list of §IX.4. Each was also checked with `notice_check.py` (Appendix AC), which compares the modules of the PR that carry Lake's module-system notice with those that import Mathlib directly.

- Three runs compiled all 55 modules: both runs on `8d37ed539` and the pull_request run on `8bcdc440b`. Each found no Lake cache for its keys (`Cache not found for input keys: lake-Linux-X64-…`). `logcheck8.py` reports 55 built, none replayed and none without a line.
- The push run on `8bcdc440b` restored the Lake cache saved by the push run on `8d37ed539` (`Cache hit for restore-key: lake-Linux-X64-…-8d37ed5393419b3c1195762154650f9fc2a601ca`), which is why it took two minutes. It compiled four modules: `ACPP/PrekopaLeindler`, whose docstring changed, and the three that import it, directly or through other modules (`ACPP/BrunnMinkowski`, `ACPP/MinkowskiQuadratic`, `Main`). These four are exactly the modules that the import graph makes depend on the change. It replayed 26 modules, the other modules that import Mathlib directly, whose stored logs hold the notice, and printed no line for the other 25, whose oleans are up to date and have no messages.

In all four logs:

- the build step ends with `Build completed successfully (18636 jobs).`;
- there is no `declaration uses 'sorry'` and no `error:`;
- on the files of the PR there are only two kinds of line:
  - Lake's repository-wide module-system notice (§I.8), on exactly the 28 modules that import Mathlib directly (`notice_check.py`): the 26 of §VIII.8 and the new `ACPP/PrekopaLeindler` and `ACPP/BrunnMinkowski`. `ACPP/MinkowskiQuadratic` imports only modules of this repository;
  - the `info:` lines of the two `#print axioms` commands in `PosetPairShuffle.lean` (PR #122), which list `[propext, Classical.choice, Quot.sound]`.

The commit that adds this Part IX changes no Lean file, so its own CI runs are not listed.

## IX.9 What Mathlib provides

Over the `Mathlib/` sources at `56a005855ea1`, the searches of §VIII.9 give the same results:

- `grep -rlni "Aleksandrov\|Alexandrov.Fenchel\|mixedVolume\|mixed volume\|Lorentzian"` finds nothing (exit 1);
- `grep -rli "Alexandrov"` finds eight files, all under `Mathlib/Topology/`;
- `grep -rln "Brunn"` finds only `Analysis/Convex/Intrinsic.lean`, where it is a bibliography entry;
- `grep -rln "strongly isomorphic\|StronglyIsomorphic\|normal fan\|normalFan"` finds nothing (exit 1).

`grep -rlni "Prekopa\|Prékopa\|Leindler"` finds nothing either (exit 1). So Mathlib has neither the Brunn–Minkowski nor the Prékopa–Leindler inequality. It has what the proofs of §IX.3 use: the layer-cake formula (`lintegral_eq_lintegral_meas_lt`, `MeasureTheory/Integral/Layercake.lean`), inner regularity of Lebesgue measure on `ℝ`, the scaling of Haar measure (`Measure.addHaar_smul`), the volume-preserving split `ℝ^{n+1} ≅ ℝ × ℝⁿ` (`volume_preserving_piFinSuccAbove`), the weighted AM–GM inequality in `[0, ∞]` (`ENNReal.geom_mean_le_arith_mean2_weighted`), concave functions (`ConcaveOn`) and `Convex.add_smul`. It still has no mixed volumes and no Alexandrov–Fenchel inequality, so `AlexandrovFenchelStronglyIsomorphicInner` cannot be discharged from Mathlib as it stands.

## IX.10 Paper

`preprints/poset-shared-middle-budget/paper.tex` has a new Section 17, "The Brunn–Minkowski inequality and the first and last indices", between Section 16 and the section on the Lean formalization (now 18; "What is not claimed" is now 19). It has:

- an introduction with the sources of §IX.2, including the passage of [SvH19, §1] on what the Brunn–Minkowski inequality yields;
- Lemma 17.1 (`brunnMinkowski_line`), Lemma 17.2 (`prekopaLeindler_line`) and Theorem 17.3 (`brunnMinkowski_mul`, `brunnMinkowski`, `brunnMinkowski_add`, `brunnMinkowski_plane`), with Ball's proofs;
- Lemma 17.4 (`binomPoly_mul_le_sq`, with `nonneg_of_binomPoly_nonneg`) and Theorem 17.5 (`minkowskiQuadratic` and the other three theorems of its table row), followed by its relation to Minkowski's quadratic inequality and to [CP22, (6.13)–(6.15)], and the `max(0, ·)` form of the Lean statement;
- Definition 17.6 (`AlexandrovFenchelStronglyIsomorphicInner`), Corollary 17.7 (the equivalence and the margin from Definition 17.6) and Remark 17.8 (the gap, as in §IX.11).

The abstract, the list of results, "What Lean proves", the end of Remark 16.15 and "What is not claimed" are updated to match: the Brunn–Minkowski inequality and the first and last indices of Definition 16.3 are proved, the margin is proved from Definition 17.6, Definition 17.6 is not formalized, and so the margin is not formally proved. The bibliography gains [Ball], as [10], and the later entries are renumbered 11–15; the PDF subject names the new results. A fourth table in Section 18 has the rows for Section 17. The source is ASCII.

Built in `preprints/poset-shared-middle-budget/` with

```
$ SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --untrusted paper.tex > out.txt 2>&1
```

(Tectonic 0.17.0 with its offline cache, as in §I.12; nothing was downloaded; `out.txt` was written to the scratch directory): exit 0, 29 pages (25 before). Its standard output, which lists the warnings of every TeX pass (§V.10), has no line with `warning`. A second build of the same source in a scratch directory, with `--keep-logs`, gave a byte-identical PDF, no `warning` line, and no `LaTeX Warning`, overfull or underfull box in its `paper.log`. The first diagnostic build had one paragraph with an overfull line (22.6 pt) and an underfull one, in the proof of Corollary 17.7, where the name `AlexandrovFenchelStronglyIsomorphic.inner` has no break point; the name was removed from that proof (it stays in the table), and the next build had no warning.

`paper.tex` SHA-256 `b918c2c2b7281b44747c0cc737e2291919a69476cd16522c552b1c99760616f0`, `paper.pdf` SHA-256 `9aea1a296a90ea7b897f28b731175d0ed7d788eb49ff0d7b07d6c66931a50514`.

Pages read: the PDF of the last diagnostic build was rendered with `pdftoppm -r 70`, and pp. 1, 3, 21–24, 27 and 28 were read. The final PDF differs from it in text (`pdftotext -layout`, page by page) only on p. 24, where a phrase of Remark 17.8 was reworded so that `K[m − j − 1]` no longer breaks across lines; that page and p. 2 of the final PDF were rendered and read, and p. 29 (the references) was read as text. Compared with the PDF of Part VIII, with the citation numbers 10–14 of the old PDF renumbered 11–15, the word-level difference of the two texts (`difflib`) consists of the new abstract sentence and results item, the new sentences of "What Lean proves" and Remark 16.15, Section 17, the fourth table, the new text of "What is not claimed", the entry [Ball], and page numbers and words moved across page breaks. Section 17 is on pp. 21–24, Section 18 on pp. 24–27, and Section 19 and the references on pp. 28–29. Pages 3 and 28 say that the margin is not formally proved, and p. 1 says "We do not claim a formal proof of the bound". No line runs into the margin on the pages read. The paper's proof of Lemma 17.2 states the case `sup f = 0` or `sup g = 0` correctly ("the right-hand side is 0"); only the Lean docstring corrected in `8bcdc440b` had it wrong.

**Names in the paper.** `paper_names.py` (Appendix Z, unchanged) collects the argument of every `\lean{…}` after `\begin{document}`, leaves out module names, formulas, paths and the names of axioms, tactics and tools, and writes one `#print axioms` line per name. The 198 names (`Paper318i.lean`, SHA-256 `9e65c9615f3be5052e6a8142c9e883bbf8d1346394144bee5e0599d13ffb925e`), the 178 of §VIII.10 and 20 new ones, all resolve against the oleans of §IX.4 (same command as §IX.5; exit 0, 1.52 s; output SHA-256 `f79e117f7df401408c495cdaf94a2228952fff5573ac4e11c952a136b05dcdaa`): 196 depend on `[propext, Classical.choice, Quot.sound]`, and the definitions `Imposed` and `F_four` on no axioms.

## IX.11 The exact remaining gap

`Headline` follows from one statement (`headline_of_alexandrovFenchelStronglyIsomorphicInner`), stated in `ACPP/MinkowskiQuadratic.lean` and printed in §IX.5:

- `AlexandrovFenchelStronglyIsomorphicInner`, the Alexandrov–Fenchel inequality for two strongly isomorphic polytopes with nonempty interior, for given coefficients, at the inner indices. For every `n ≥ 1`, all strongly isomorphic polytopes `K, L ⊆ ℝⁿ` with nonempty interior, and all reals `V_0, …, V_n` with `vol(aK + bL) = ∑_i C(n, i) a^{n−i} b^i V_i` for all `a, b > 0`:
  - `V_{i−1} V_{i+1} ≤ V_i²` for `2 ≤ i ≤ n − 2`.

For `n ≤ 3` it asserts nothing. For `n ≥ 4`, with `V_i = V(K[n − i], L[i])`, it asks for `V(K, L, C)² ≥ V(K, K, C) V(L, L, C)` where `C` consists of `n − i − 1 ≥ 1` copies of `K` and `i − 1 ≥ 1` copies of `L`: the cases of [CP22, Thm 6.2] for two strongly isomorphic polytopes in which `C` contains both bodies. [SvH19, §1] says of the route through the Brunn–Minkowski inequality that "this approach only yields special cases of Theorem 1.1 in higher dimension". A formal proof along [CP22, §6] would still need, in Lean:

- mixed volumes of polytopes and the basic properties of [CP22, §6.2], and the identification of the given `V_i` with the mixed volumes (Minkowski's theorem for these polytopes, which [CP22] cites without proof);
- the induction of [CP22, Thm 6.15] for simple strongly isomorphic polytopes: the hyperbolicity of mixed volume matrices, proved with the combinatorial atlas by induction on the dimension from Lemma 6.17. Of Lemma 6.17, the inequality (6.15) is now proved, in every dimension for two bodies (Minkowski's quadratic inequality with `M = K` or `M = L`), and so is the Brunn–Minkowski inequality from which it is derived; the rest of Lemma 6.17, the property (NDC) of the mixed volume matrix in the plane, is not;
- the passage from simple to all strongly isomorphic polytopes with nonempty interior, by [CP22]'s perturbation and a limit that uses the monotonicity of mixed volumes, whose details [CP22] omits.

Mathlib at the pinned commit has no mixed volumes (§IX.9). This remains a substantial project in convex geometry, outside the scope of this PR, and it was not attempted in this tranche.

Compared with §VIII.11:

- `Headline` is now proved from `AlexandrovFenchelStronglyIsomorphicInner` (`headline_of_alexandrovFenchelStronglyIsomorphicInner`). The earlier forms remain proved, with the same statements: `headline_of_alexandrovFenchelStronglyIsomorphic`, `headline_of_alexandrovFenchel`, `headline_of_logConcave`, `headline_of_kahnLinial_logConcave`, `headline_of_kahnLinial_packing_logConcave`, `headline_of_kahnLinial_packing_caseB`, `headline_of_bft` and `headline_of_cited`.
- `AlexandrovFenchelStronglyIsomorphicInner` asserts strictly less than `AlexandrovFenchelStronglyIsomorphic`: a subset of its inequalities (`AlexandrovFenchelStronglyIsomorphic.inner`), and nothing at all in dimensions 2 and 3. Lean derives `AlexandrovFenchelStronglyIsomorphic` from it (`alexandrovFenchelStronglyIsomorphic_of_inner`), because the missing inequalities are proved (`mul_le_sq_of_first_or_last`). Both are classical theorems, so this compares what each asserts and what is derived from what, not whether one could fail while the other holds.
- What remains unformalized is strictly smaller. Of the second part of [CP22]'s proof listed in §VIII.11, the Brunn–Minkowski inequality and the inequality (6.15) that the proof of Lemma 6.17 derives from it are kernel-checked, the latter in every dimension, as Minkowski's quadratic inequality with `M = K` and `M = L`. The inequalities of `AlexandrovFenchelStronglyIsomorphic` for the first and last indices therefore need none of the three parts.
- The brief asks for a strictly smaller explicit hypothesis. This one is: a restriction of `AlexandrovFenchelStronglyIsomorphic` to fewer indices, with both implications kernel-checked, from which Lean derives `Headline`.

## IX.12 Files changed by this lane

- `lean/MathProofs/PosetSharedMiddle/ACPP/` (new): `PrekopaLeindler`, `BrunnMinkowski`, `MinkowskiQuadratic` (`8d37ed539`); one docstring of `PrekopaLeindler` corrected (`8bcdc440b`).
- `lean/MathProofs/PosetSharedMiddle/ACPP/Defs.lean` and `ACPP/StronglyIsomorphic.lean`: docstrings only.
- `lean/MathProofs/PosetSharedMiddle/Main.lean`: imports `ACPP.MinkowskiQuadratic`, adds `headline_of_alexandrovFenchelStronglyIsomorphicInner`, and updates the module docstring.
- `CONTENTS.md`: the #318 entry names `headline_of_alexandrovFenchelStronglyIsomorphicInner` and the remaining cases of the Alexandrov–Fenchel inequality, and lists among the results proved the Brunn–Minkowski inequality and Minkowski's quadratic inequality.
- `lean/docs/poset-shared-middle-budget.md`, `preprints/poset-shared-middle-budget/paper.tex` and `paper.pdf`, and `VERIFY-318.md` (this Part IX, its row in the verdict history, and the note that Part IX supersedes Part VIII).

The scratchpad scripts `fresh-build.sh`, `leanchecker-all.sh`, `audit.sh`, `clash.sh` and `tables9.py` are those of Part VIII with the paths, file names and module counts changed; `fresh-build.sh` also leaves `lean/docs/` out of its check for uncommitted changes (§IX.4). `gen_order.py` (Appendix U), `gen_names.py` and `Clash.lean` (Appendix P), `logcheck8.py`, `paper_names.py` and `strip_comments.py` (Appendix Z) are unchanged. `notice_check.py` (Appendix AC) is new.

## Appendix AA: `Audit318i.lean` (SHA-256 `3b734dadb1ccd9fd4d944cc944a40a5ae350913e3ff7bc5860932a1d01a3e8ab`)

```lean
import MathProofs.PosetSharedMiddle.Main
open PosetSharedMiddle
#print axioms headline_of_alexandrovFenchelStronglyIsomorphicInner
#print axioms alexandrovFenchelStronglyIsomorphic_of_inner
#print axioms AlexandrovFenchelStronglyIsomorphic.inner
#print axioms mul_le_sq_of_first_or_last
#print axioms mul_le_sq_of_le_three
#print axioms minkowskiQuadratic
#print axioms minkowskiQuadratic_symm
#print axioms binomPoly_mul_le_sq
#print axioms nonneg_of_binomPoly_nonneg
#print axioms add_mul_pow_eq_binomPoly
#print axioms binomPoly_sub
#print axioms continuous_binomPoly
#print axioms binomPoly_zero
#print axioms brunnMinkowski_plane
#print axioms brunnMinkowski_add
#print axioms brunnMinkowski
#print axioms ofReal_pow_rpow_inv
#print axioms volume_smul_fin
#print axioms brunnMinkowski_mul
#print axioms finCons_smul_add_smul
#print axioms prekopaLeindler_line
#print axioms prekopaLeindler_line_normalized
#print axioms measurable_volume_levelSet
#print axioms lintegral_eq_lintegral_volume_lt
#print axioms brunnMinkowski_line
#print axioms brunnMinkowski_line_of_isCompact
#print axioms headline_of_alexandrovFenchelStronglyIsomorphic
#print axioms headline_of_alexandrovFenchel
#print axioms alexandrovFenchelStronglyIsomorphic_of_twoBodies
#print axioms ksLogConcave_of_alexandrovFenchelStronglyIsomorphic
#print axioms ksLogConcave_of_alexandrovFenchel
#print axioms pairSeq_mul_le_sq
#print axioms volume_smul_orderSlice_add_smul
#print axioms slice_sum_eq_bernstein
#print axioms AlexandrovFenchelStronglyIsomorphic.of_fintype
#print axioms volume_smul_add_smul_pos
#print axioms bernstein_coeff_eq
#print axioms map_subdivPoly
#print axioms natDegree_linear_pow_le
#print axioms natDegree_map_subdivPoly_le
#print axioms eval_map_subdivPoly
#print axioms sum_subdivCoeff
#print axioms subdivCoeff_zero
#print axioms continuous_subdivCoeff
#print axioms mul_le_sq_of_subdivCoeff
#print axioms vectorSpan_smul_add_smul
#print axioms normalFace_eq_sSup
#print axioms normalFace_nonempty
#print axioms normalFace_smul
#print axioms normalFace_smul_add_smul
#print axioms stronglyIsomorphic_smul_add_smul
#print axioms IsPolytope.isConvexBody
#print axioms IsPolytope.smul_add_smul
#print axioms image_smul_add_smul
#print axioms volume_image_funCongrLeft
#print axioms dotProduct_funCongrLeft
#print axioms normalFace_image
#print axioms finrank_vectorSpan_image
#print axioms StronglyIsomorphic.image
#print axioms IsPolytope.image
#print axioms interior_image_nonempty
#print axioms exists_levelShift_mem
#print axioms zeroOneSet_finite
#print axioms mem_zeroOneSet_of_mem_extremePoints
#print axioms orderSlice_eq_convexHull
#print axioms isPolytope_orderSlice
#print axioms interior_orderSlice_nonempty
#print axioms stronglyIsomorphic_orderSlice
#print axioms weightedMean_mem_Ioo
#print axioms smul_orderSlice_add_smul
#print axioms volume_orderSlice
#print axioms volume_orderSlice_eq_sum
#print axioms volume_sliceCell
#print axioms sliceCell_eq_empty
#print axioms sliceCell_eq_preimage
#print axioms card_between
#print axioms card_ne
#print axioms volume_sliceExt_not_injective
#print axioms orderSlice_subset_union
#print axioms sliceCell_disjoint
#print axioms orderSlice_minkowski
#print axioms isCompact_orderSlice
#print axioms convex_orderSlice
#print axioms zero_mem_orderSlice_zero
#print axioms upperIndicator_mem_orderSlice_one
#print axioms volume_chainSet
#print axioms sum_volume_chainSet
#print axioms volume_chainSet_equiv_eq
#print axioms volume_not_injective
#print axioms volume_eq_add_eq_zero
#print axioms measurePreserving_shear
#print axioms volume_subtype_prod
#print axioms val_eq_lowerCount
#print axioms headline_of_logConcave
#print axioms kahnLinial_of_logConcave
#print axioms sum_le_one_sub_exp_mul
#print axioms exists_one_add_pow_le_exp_mul
#print axioms one_add_pow_le_exp_mul
#print axioms IsLCSeq.mul_sub_le_sq
#print axioms headline_of_kahnLinial_logConcave
#print axioms headline_of_kahnLinial_packing_logConcave
#print axioms ksPacking_of_logConcave
#print axioms bftCaseB_of_logConcave
#print axioms caseB_height_bound
#print axioms one_third_le_of_isLCSeq
#print axioms exists_one_add_pow_lt
#print axioms pow_lt_of_mem_Icc
#print axioms exists_isPacked
#print axioms IsPacked.seqHeight_le
#print axioms IsPacked.seqHeight_le_of_isLCSeq
#print axioms IsLCSeq.sum_mul_le_sq_div
#print axioms IsLCSeq.sum_mul_le
#print axioms IsLCSeq.mul_tail_le
#print axioms IsLCSeq.le_geom
#print axioms sum_mul_ge_of_le_geom
#print axioms isLCSeq_pairSeq
#print axioms pairSeq_succ_le_add
#print axioms prob_promote
#print axioms PromSteps.inj
#print axioms PromSteps.exists_of_lt
#print axioms LinExt.exists_moveRight
#print axioms pairSeq_noGap
#print axioms pairSeq_one_pos
#print axioms pairSeq_two_add_le
#print axioms sum_pairSeq
#print axioms height_sub_eq_sum
#print axioms prob_succ_eq_prob_succ
#print axioms headline_of_kahnLinial_packing_caseB
#print axioms headline_of_bft
#print axioms headline_of_cited
#print axioms bftCaseDIneq
#print axioms bftCrossProduct
#print axioms components
#check @headline_of_alexandrovFenchelStronglyIsomorphicInner
#check @alexandrovFenchelStronglyIsomorphic_of_inner
#check @AlexandrovFenchelStronglyIsomorphic.inner
#check @mul_le_sq_of_first_or_last
#check @mul_le_sq_of_le_three
#check @minkowskiQuadratic
#check @minkowskiQuadratic_symm
#check @binomPoly_mul_le_sq
#check @brunnMinkowski_plane
#check @brunnMinkowski_add
#check @brunnMinkowski
#check @brunnMinkowski_mul
#check @prekopaLeindler_line
#check @brunnMinkowski_line
#check @headline_of_alexandrovFenchelStronglyIsomorphic
#check @ksLogConcave_of_alexandrovFenchelStronglyIsomorphic
#check @alexandrovFenchelStronglyIsomorphic_of_twoBodies
#check @AlexandrovFenchelStronglyIsomorphic.of_fintype
#check @pairSeq_mul_le_sq
#check @volume_smul_orderSlice_add_smul
#check @mul_le_sq_of_subdivCoeff
#check @sum_subdivCoeff
#check @subdivCoeff_zero
#check @stronglyIsomorphic_smul_add_smul
#check @isPolytope_orderSlice
#check @interior_orderSlice_nonempty
#check @stronglyIsomorphic_orderSlice
#check @orderSlice_eq_convexHull
#check @headline_of_alexandrovFenchel
#check @ksLogConcave_of_alexandrovFenchel
#check @bernstein_coeff_eq
#check @volume_orderSlice
#check @orderSlice_minkowski
#check @volume_chainSet
#check @headline_of_logConcave
#check @kahnLinial_of_logConcave
#check @sum_le_one_sub_exp_mul
#check @exists_one_add_pow_le_exp_mul
#check @headline_of_kahnLinial_logConcave
#check @headline_of_kahnLinial_packing_logConcave
#check @ksPacking_of_logConcave
#check @bftCaseB_of_logConcave
#check @isLCSeq_pairSeq
#check @pairSeq_succ_le_add
#check @exists_isPacked
#check @IsPacked.seqHeight_le_of_isLCSeq
#check @one_third_le_of_isLCSeq
#print AlexandrovFenchelStronglyIsomorphicInner
#print binomPoly
#print AlexandrovFenchelStronglyIsomorphic
#print StronglyIsomorphic
#print normalFace
#print IsPolytope
#print subdivPoly
#print subdivCoeff
#print zeroOneSet
#print IsConvexBody
#print AlexandrovFenchelTwoBodies
#print orderPolytope
#print orderSlice
#print sliceExt
#print Headline
#print KSLogConcave
#print KahnLinial
#print KSPacking
#print BFTCaseB
#print pairSeq
#print IsLCSeq
#print prob
#print LinExt
```

## Appendix AB: `Neg318i.lean` (SHA-256 `9737e763d4453e2b8d1a171402c28779bf033b6a6de59aa7f09752eb1e0bdf5c`)

```lean
import MathProofs.PosetSharedMiddle.Main
open PosetSharedMiddle
axiom neg_alexandrovFenchelSIInner : AlexandrovFenchelStronglyIsomorphicInner
theorem neg_headline : Headline :=
  headline_of_alexandrovFenchelStronglyIsomorphicInner neg_alexandrovFenchelSIInner
theorem neg_sorryAlexandrovFenchelSIInner : AlexandrovFenchelStronglyIsomorphicInner := sorry
theorem neg_headline_sorry : Headline :=
  headline_of_alexandrovFenchelStronglyIsomorphicInner neg_sorryAlexandrovFenchelSIInner
#print axioms neg_headline
#print axioms neg_headline_sorry
#print axioms headline_of_alexandrovFenchelStronglyIsomorphicInner
```

## Appendix AC: `notice_check.py` (SHA-256 `ebabdacb2a758b8b6deb9bae1ecc12d4aa56e220a2982df1c3c32b56de5137ba`)

```python
"""List the PR modules marked with the module-system notice in a CI log, and compare them with
the PR modules that import Mathlib directly.

usage: python3 -I notice_check.py <run.log> <fresh-order.txt> <lean dir>
"""
import re, sys
log = open(sys.argv[1], encoding='utf-8', errors='replace').read().split('\n')
order = [l.strip() for l in open(sys.argv[2]) if l.strip()]
mods = {f.removesuffix('.lean').replace('/', '.'): f for f in order}
warned = set()
for l in log:
    m = re.search(r'⚠ \[\d+/\d+\] (Built|Replayed) (MathProofs\.[\w.]+)( \(|$)', l)
    if m and m.group(2) in mods:
        warned.add(m.group(2))
direct = set()
for mod, f in mods.items():
    src = open(sys.argv[3] + '/' + f, encoding='utf-8').read()
    if re.search(r'^import Mathlib', src, re.M):
        direct.add(mod)
print('notice: %d; direct Mathlib importers: %d; equal: %s' % (len(warned), len(direct), warned == direct))
print('notice only:', sorted(warned - direct))
print('direct only:', sorted(direct - warned))
```

# Part X: formalization lane `math-formalize10-318` (nibbles), 2026-12-10

- **Brief.** Tranche 10, after Part IX's PARTIAL verdict. In order:
  1. merge current `master` if it has moved, resolving conflicts by union; push; confirm CI green;
  2. discharge `AlexandrovFenchelStronglyIsomorphicInner`, largest faithful increment first (§IX.11: mixed volumes of polytopes and the Minkowski identification; the simple strongly isomorphic case from planar Brunn–Minkowski; then the simple-to-general perturbation and limit), with the transcription checked verbatim against the source. If infeasible, deliver the largest proved increment and restate the gap as a strictly smaller explicit hypothesis, PARTIAL. Never weaken `Headline` or the earlier hypotheses;
  3. make the paper claim exactly what Lean proves and update `CONTENTS.md`.
- **Resume.** The preceding automated lane was stopped by the owner at 2026-12-10 23:08 PST. Its work was preserved on `lane/math-verify-318-wip-20261210` at `e356220fa`. This lane began by checking `git status` and `git log`, found a clean worktree on that branch, and integrated the WIP directly: `c0c9cddee` contains the Lean proof and `e356220fa` the documentation and paper source. The preserved scratchpad contained the preceding lane's successful local gates; this lane reran all of them on the integrated final sources (§§X.4–X.8, X.10).
- **Start.** PR #318 at `e370a0395` (Part IX's report commit), draft, MERGEABLE, with both CI events green. The paper had 29 pages (SHA-256 `9aea1a296a90ea7b897f28b731175d0ed7d788eb49ff0d7b07d6c66931a50514`). `origin/master` was `07cd3e281`, already an ancestor of the PR (§X.1).
- **Lane commits.**
  - `c0c9cddee`: four new modules, `ACPP/Cavalieri`, `ACPP/PolytopeFace`, `ACPP/Pyramid` and `ACPP/MixedVolume`; the Cavalieri step of `ACPP/BrunnMinkowski` is factored into the first. They prove Minkowski's theorem for two polytopes, define mixed volumes, and prove `AlexandrovFenchelStronglyIsomorphicInner ↔ AlexandrovFenchelMixedVolumeInner`. `Main` adds `headline_of_alexandrovFenchelMixedVolumeInner`. No earlier statement is weakened.
  - `e356220fa`: the preserved WIP snapshot of the module documentation and paper source.
  - `9106a068b`: updates `CONTENTS.md`, corrects a stale docstring in `ACPP/MinkowskiQuadratic` that still said mixed volumes were not defined, and builds the 33-page PDF. The Lean sources are final as of this commit.
  - A last commit adds this Part X and its CI evidence; it makes no Lean or paper change.
- **Toolchain.** Unchanged: Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Nothing was installed. Tectonic 0.17.0 used its existing offline cache. Lean modules were compiled and replayed one at a time under `systemd-run --user --scope`, with the memory limits below, and each phase waited for other Lean builds on the machine to finish. Free disk was 475–476 GB, above the 100 GB floor.

## Verdict: PARTIAL

**Proved in Lean** (namespace `PosetSharedMiddle`), with only the standard axioms. Here `K, L ⊆ ℝⁿ` are polytopes (`IsPolytope`), `aK + bL = {ax + by : x ∈ K, y ∈ L}`, and `vol` is Lebesgue measure:

| Source | Lean | Hypotheses |
|---|---|---|
| Cavalieri's principle along one coordinate: `vol(S) = ∫⁻ s, vol({x | (s,x) ∈ S})`, with measurability of the slice volumes | `volume_eq_lintegral_volume_slice`, `measurable_volume_slice` | `S` measurable |
| The face of a finite convex hull is the convex hull of the corresponding face of its generating set; faces of polytopes are polytopes, finitely many; a face of `aK + bL` determines the corresponding faces of `K` and `L` | `normalFace_convexHull`, `isPolytope_normalFace`, `finite_range_normalFace`, `normalFace_eq_of_normalFace_smul_add_smul_eq` | finiteness, or nonempty compact `K, L` and `a,b > 0`, as stated |
| Decomposition of a compact convex body with `0` in its interior into pyramids over its faces, and the volume of such a pyramid by a linear change of variables and Cavalieri | `volume_eq_sum_volume_pyramid`, `volume_pyramid` | the hypotheses stated in §X.3 |
| **Minkowski's theorem for two polytopes**, [CP22, Thm 6.1] with `r = 2`: there are `V_i ≥ 0` such that `vol(aK + bL) = ∑_{i=0}^n C(n,i)a^{n-i}b^iV_i` for all `a,b > 0` | `minkowski_volume_smul_add_smul` | none beyond polytopes |
| The mixed volumes are nonnegative, satisfy that expansion, are uniquely determined by it, and `V(K[n-i],K[i]) = vol(K)` for `i ≤ n` | `mixedVolume_nonneg`, `volume_smul_add_smul_eq_mixedVolume`, `mixedVolume_unique`, `mixedVolume_unique_of_interior`, `mixedVolume_self` | polytopes; uniqueness among arbitrary reals uses nonempty interior of `K` |
| The inner-index Alexandrov–Fenchel hypothesis for given coefficients is equivalent to the same inequalities for mixed volumes | `alexandrovFenchelStronglyIsomorphicInner_iff` | none |
| PR #318's headline | `headline_of_alexandrovFenchelMixedVolumeInner : AlexandrovFenchelMixedVolumeInner → Headline` | the inner-index Alexandrov–Fenchel inequality for mixed volumes of two strongly isomorphic polytopes with nonempty interior |

`Headline`, `AlexandrovFenchelStronglyIsomorphicInner`, and every earlier cited hypothesis are unchanged. `git diff e370a0395..9106a068b -- lean/MathProofs/PosetSharedMiddle/Statement.lean` is empty. With comments and docstrings removed, `ACPP/Defs`, `ACPP/StronglyIsomorphic` and `ACPP/MinkowskiQuadratic` are identical to their Part IX versions. `Main` differs only by the new import, documentation, and `headline_of_alexandrovFenchelMixedVolumeInner`; `BrunnMinkowski` only factors its existing Cavalieri argument into a module used again by `Pyramid`.

**Not proved:** `Headline`. The remaining explicit hypothesis is `AlexandrovFenchelMixedVolumeInner`, equivalently Part IX's `AlexandrovFenchelStronglyIsomorphicInner`: for `2 ≤ i ≤ n−2`,
`V(K[n-i+1],L[i-1]) V(K[n-i-1],L[i+1]) ≤ V(K[n-i],L[i])²`.
The existence and identification of these mixed volumes are now kernel-checked; the Alexandrov–Fenchel inequality itself for the inner indices is not (§X.11).

Against the brief's requested increment, the simple-to-general proof of [CP22, Thm 6.2] was not completed. The largest faithful increment completed is its first prerequisite: the finite-face and pyramid machinery, Minkowski's theorem for two polytopes, the definition and identification of their mixed volumes, and the resulting explicit conditional route to `Headline`. The planar Brunn–Minkowski step and Minkowski's quadratic inequality were already proved in Part IX. The mixed volume matrices of `m` polytopes, their hyperbolicity for simple strongly isomorphic polytopes, and the perturbation/limit from simple to general polytopes remain unformalized.

## X.1 WIP integration and `master`

`git status --short --branch` initially reported a clean worktree on `lane/math-verify-318-wip-20261210` at `e356220fa`, and `git log` showed `e356220fa → c0c9cddee → e370a0395`. No merge or cherry-pick was needed to integrate the WIP: it was already the checked-out history. `git fetch origin --prune` gave `origin/master = 07cd3e281292b9e13387a5982d4298a4bdfb8d5c`; `git merge-base HEAD origin/master` returned that same hash, so current `master` was already merged. There was no conflict to resolve.

The integrated commit `9106a068b` was pushed as a fast-forward to both `brian/poset-shared-middle-budget-20261207` (the PR branch, `e370a0395..9106a068b`) and the WIP branch (`e356220fa..9106a068b`). The report commit is pushed the same way. The PR remains draft and was not merged or commented on.

## X.2 Reading and checking the source

The source is the same [CP22] PDF as in Part VII, read again on its `pdftotext -layout` output before this report: S. H. Chan and I. Pak, *Introduction to the combinatorial atlas*, arXiv:2203.01533v1, 28 pages, 690711 bytes, SHA-256 `0a72f940f33f0812758568fc46361d6f7d1edb54ad43cdf1031caee4ef502921`.

- **Minkowski's theorem.** §6.1, p. 16: "Theorem 6.1 (Minkowski, see e.g. [BuZ88, §19.1]). For all convex bodies K1, …, Kr ⊂ Rn and λ1, …, λr > 0, we have: (6.1) Voln(λ1K1 + … + λrKr) = ∑ V(Ki1, …, Kin) λi1 ··· λin, where the functions V(·) are nonnegative and symmetric." The next paragraphs call these coefficients mixed volumes and state: "Note also that V(K, . . . , K) = Voln(K) for every convex body K ⊂ Rn". The source continues: "We will not prove Minkowski's theorem which is elementary and well presented in a number of textbooks, such as [Ale50, §8.3], [BuZ88, §19.1], [Sch14, §5.1], and most recently in [HG20, §3.3]." Those textbook proofs were not consulted.
- **The two-body transcription.** Taking `r = 2`, grouping the terms with `j` indices equal to `2`, and using symmetry gives exactly `∑_{j=0}^n C(n,j)a^{n-j}b^j V(K[n-j],L[j])`. `minkowski_volume_smul_add_smul` asserts this for polytopes, a special case of convex bodies, and includes the harmless `n = 0` case. `mixedVolume K L j` is the coefficient `V(K[n-j],L[j])`; `mixedVolume_self` is the quoted self-volume property. Lean's `ENNReal.ofReal` form is the same identity because the coefficients are nonnegative.
- **The pyramid decomposition.** §6.2, Lemma 6.7, p. 19, gives the facet formula `Vol_m(P) = (1/m)∑_{i=1}^d h_P⟨i⟩ Vol_{m-1}(F⟨i⟩)`. Its proof says: "we may assume that the origin 0 is contained in the interior of P. Then P is the union of the pyramids conv(F⟨i⟩ ∪ {0}), 1 ≤ i ≤ d, which have disjoint interiors." The Lean proof uses this decomposition over representatives of all normal faces, not only facet representatives; lower-dimensional faces contribute null pyramids. This avoids separately identifying facets.
- **The remaining inequality.** Theorem 6.2, p. 17: "For convex bodies A, B, K1, …, Kn−2 ⊂ Rn, we have: (AF) V(A,B,K1,…,Kn−2)² ≥ V(A,A,K1,…,Kn−2) · V(B,B,K1,…,Kn−2)." With `A=K`, `B=L`, and `n-j-1` copies of `K` plus `j-1` copies of `L` for the other bodies, this is `mixedVolume K L (j-1) * mixedVolume K L (j+1) ≤ mixedVolume K L j ^ 2`. `AlexandrovFenchelMixedVolumeInner` restricts it to `2 ≤ j ≤ n−2`, two strongly isomorphic polytopes with nonempty interior, exactly the remaining cases of Part IX.
- **What is still omitted.** The proof of Theorem 6.2 on p. 24 first uses Theorem 6.15 for simple strongly isomorphic polytopes, then perturbs general polytopes and takes `ε → 0`: "Taking the limit ε → 0 and using monotonicity of mixed volumes, we obtain (6.18) for general polytopes. We omit the details." Finally it approximates convex bodies by polytopes. None of those unproved steps has been silently added as a Lean theorem.

## X.3 Proof architecture

The new modules are in `lean/MathProofs/PosetSharedMiddle/ACPP/`; the module table is in `lean/docs/poset-shared-middle-budget.md`.

- `Cavalieri`: proves `volume_eq_lintegral_volume_slice` and `measurable_volume_slice` from the volume-preserving equivalence `ℝ^{n+1} ≅ ℝ × ℝⁿ`, `Measure.volume_eq_prod`, and measurability of product sections. `BrunnMinkowski` now reuses these two facts without changing its theorem statements.
- `PolytopeFace`: proves that a linear functional's maximum over a finite convex hull is attained exactly on the convex hull of its maximizing generators. Hence faces of polytopes are polytopes and only finitely many faces occur. It also proves the recovery of the two constituent faces from a face of a positive Minkowski combination.
- `Pyramid`: defines `pyramid F = [0,1] • F`. For compact convex `P` with `0` in its interior, a finite set of directions representing each normal face exactly once gives almost-disjoint pyramids covering `P`. For `u_j ≠ 0`, the map `T x = (⟨u,x⟩, π_j x)` has nonzero determinant; if `⟨u,·⟩ = c > 0` on `F`, its slices give `vol(pyr F) = c vol_{m-1}(π_j F)/(m |det T|)`.
- `MixedVolume`: defines binomial forms and their multiplication by a linear form, the centering and reflection lemmas, and the induction on dimension. Degenerate pairs lie in a proper subspace and have zero volume. Otherwise positive Minkowski combinations have `0` in their interiors; their finitely many face directions can be chosen independently of the coefficients. The induction hypothesis applies to the projected constituent faces, and `mul_binomForm` assembles nonnegative coefficients. It then defines `mixedVolume`, proves uniqueness and `mixedVolume_self`, states `AlexandrovFenchelMixedVolumeInner`, and proves the equivalence with the Part IX hypothesis.

`Main` composes that equivalence with the unchanged route to `Headline`. The full mathematical proof is Section 18 of the paper. The lakefile, toolchain, manifest and workflow are unchanged; the default `MathProofs` submodule build includes all four new modules.

## X.4 Fresh build and independent kernel replay

The 59-module import closure was computed in dependency order by `gen_order.py` (Appendix U, unchanged). Every source was compiled from the final commit `9106a068b83a3c29c32ff77e0066cabc9b06d792`, into a new empty output directory, with no uncommitted Lean source outside `lean/docs` (`dirty=0` in the log). Each command had the form:

```
$ systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 \
    env LEAN_PATH=<toolchain lib>:<Mathlib and dependencies>:<fresh10> \
    lean -DwarningAsError=true -R . -o <fresh10>/<module>.olean \
       -i <fresh10>/<module>.ilean <source>.lean
```

The fresh log starts `2026-12-11T07:33:24Z` and ends `07:35:06Z` with 59 oleans. Every module was then replayed from those oleans by:

```
$ systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 \
    env LEAN_PATH=<the same paths> leanchecker <module>
```

The replay log starts `07:35:46Z` and ends `07:37:08Z`. In the table, **B** is the fresh compile and **R** the independent replay; wall times are seconds.

| Module | B exit | R exit | B wall | R wall |
|---|---:|---:|---:|---:|
| `PosetSharedMiddle/Statement` | 0 | 0 | 1.12 | 1.18 |
| `MathProofs/PosetPairShuffle` | 0 | 0 | 1.82 | 1.47 |
| `PosetSharedMiddle/Extension` | 0 | 0 | 1.26 | 1.26 |
| `PosetSharedMiddle/Imposed` | 0 | 0 | 1.32 | 1.29 |
| `PosetSharedMiddle/Chain` | 0 | 0 | 1.77 | 1.31 |
| `PosetSharedMiddle/Binomial` | 0 | 0 | 1.25 | 1.16 |
| `PosetSharedMiddle/SharedMiddle` | 0 | 0 | 1.23 | 1.31 |
| `PosetSharedMiddle/MarkedPath` | 0 | 0 | 1.33 | 1.28 |
| `PosetSharedMiddle/FirstVertex` | 0 | 0 | 1.21 | 1.28 |
| `PosetSharedMiddle/Margin` | 0 | 0 | 0.95 | 1.04 |
| `PosetSharedMiddle/Balance` | 0 | 0 | 1.24 | 1.29 |
| `PosetSharedMiddle/ACPP/Expect` | 0 | 0 | 1.40 | 1.29 |
| `PosetSharedMiddle/ACPP/Packed` | 0 | 0 | 4.56 | 1.21 |
| `PosetSharedMiddle/ACPP/Defs` | 0 | 0 | 1.35 | 1.28 |
| `PosetSharedMiddle/ACPP/Swap` | 0 | 0 | 1.54 | 1.39 |
| `PosetSharedMiddle/ACPP/Component` | 0 | 0 | 1.44 | 1.37 |
| `PosetSharedMiddle/ACPP/CaseD` | 0 | 0 | 3.62 | 1.49 |
| `PosetSharedMiddle/ACPP/Dual` | 0 | 0 | 1.32 | 1.30 |
| `PosetSharedMiddle/ACPP/Structure` | 0 | 0 | 1.55 | 1.36 |
| `PosetSharedMiddle/ACPP/ChooseTriple` | 0 | 0 | 2.17 | 1.39 |
| `PosetSharedMiddle/ACPP/Displacement` | 0 | 0 | 2.49 | 1.51 |
| `PosetSharedMiddle/ACPP/Theorem13` | 0 | 0 | 1.39 | 1.32 |
| `PosetSharedMiddle/ACPP/CaseA` | 0 | 0 | 1.61 | 1.32 |
| `PosetSharedMiddle/ACPP/PackedMono` | 0 | 0 | 3.45 | 1.40 |
| `PosetSharedMiddle/ACPP/CaseC` | 0 | 0 | 2.59 | 1.41 |
| `PosetSharedMiddle/ACPP/CaseDIneq` | 0 | 0 | 3.92 | 2.24 |
| `PosetSharedMiddle/ACPP/ListExt` | 0 | 0 | 0.88 | 1.01 |
| `PosetSharedMiddle/ACPP/Fishburn` | 0 | 0 | 1.95 | 1.61 |
| `PosetSharedMiddle/ACPP/Positions` | 0 | 0 | 1.13 | 1.84 |
| `PosetSharedMiddle/ACPP/LinExtList` | 0 | 0 | 0.95 | 1.55 |
| `PosetSharedMiddle/ACPP/CrossProduct` | 0 | 0 | 1.51 | 2.78 |
| `PosetSharedMiddle/ACPP/LogConcave` | 0 | 0 | 1.13 | 1.29 |
| `PosetSharedMiddle/ACPP/CaseBIneq` | 0 | 0 | 3.59 | 1.93 |
| `PosetSharedMiddle/ACPP/Shift` | 0 | 0 | 1.46 | 1.63 |
| `PosetSharedMiddle/ACPP/PairSeq` | 0 | 0 | 1.77 | 1.58 |
| `PosetSharedMiddle/ACPP/Promotion` | 0 | 0 | 1.38 | 1.36 |
| `PosetSharedMiddle/ACPP/Lemma23` | 0 | 0 | 1.63 | 1.41 |
| `PosetSharedMiddle/ACPP/KSSeq` | 0 | 0 | 1.16 | 1.29 |
| `PosetSharedMiddle/ACPP/PackingSeq` | 0 | 0 | 2.43 | 1.19 |
| `PosetSharedMiddle/ACPP/Packing` | 0 | 0 | 1.32 | 1.30 |
| `PosetSharedMiddle/ACPP/CaseB` | 0 | 0 | 1.81 | 1.38 |
| `PosetSharedMiddle/ACPP/KahnLinialSeq` | 0 | 0 | 1.30 | 1.10 |
| `PosetSharedMiddle/ACPP/KahnLinial` | 0 | 0 | 1.26 | 1.26 |
| `PosetSharedMiddle/ACPP/AlexandrovFenchel` | 0 | 0 | 1.03 | 1.50 |
| `PosetSharedMiddle/ACPP/ChainVolume` | 0 | 0 | 1.48 | 1.19 |
| `PosetSharedMiddle/ACPP/OrderSlice` | 0 | 0 | 1.09 | 1.04 |
| `PosetSharedMiddle/ACPP/SliceVolume` | 0 | 0 | 2.00 | 1.41 |
| `PosetSharedMiddle/ACPP/Subdivision` | 0 | 0 | 1.22 | 1.13 |
| `PosetSharedMiddle/ACPP/StronglyIsomorphic` | 0 | 0 | 1.45 | 1.29 |
| `PosetSharedMiddle/ACPP/SlicePolytope` | 0 | 0 | 1.49 | 1.41 |
| `PosetSharedMiddle/ACPP/KahnSaks` | 0 | 0 | 1.76 | 1.37 |
| `PosetSharedMiddle/ACPP/PrekopaLeindler` | 0 | 0 | 1.45 | 1.39 |
| `PosetSharedMiddle/ACPP/Cavalieri` | 0 | 0 | 1.13 | 1.18 |
| `PosetSharedMiddle/ACPP/BrunnMinkowski` | 0 | 0 | 1.86 | 1.23 |
| `PosetSharedMiddle/ACPP/MinkowskiQuadratic` | 0 | 0 | 2.21 | 1.32 |
| `PosetSharedMiddle/ACPP/PolytopeFace` | 0 | 0 | 2.16 | 1.18 |
| `PosetSharedMiddle/ACPP/Pyramid` | 0 | 0 | 1.66 | 1.42 |
| `PosetSharedMiddle/ACPP/MixedVolume` | 0 | 0 | 1.78 | 1.35 |
| `PosetSharedMiddle/Main` | 0 | 0 | 1.32 | 1.37 |

The largest fresh-build RSS was 3.74 GB (`Main`); the largest replay RSS was 3.28 GB. Per-module logs have no warning or error. The negative control `MathProofs.PosetSharedMiddle.NoSuchModule` exits 1 (0.54 s), with `Could not find any oleans for: MathProofs.PosetSharedMiddle.NoSuchModule`; an unchecked module cannot pass silently.

## X.5 Axiom audit

`Audit318j.lean` (Appendix AD, SHA-256 `dd5e6adc95d89a7233c1a959a2be90590cf625e1b23100dcd96a70bf0fa9e836`) imports `MathProofs.PosetSharedMiddle.Main`, prints axioms for the 51 declarations added by this tranche and the 133 declarations of Part IX, checks the earlier theorem types, and prints the new and earlier definitions. It ran against the fresh oleans with:

```
$ systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 \
    env LEAN_PATH=<toolchain lib>:<Mathlib and dependencies>:<fresh10> lean Audit318j.lean
```

Exit 0 (2.09 s, 3.70 GB). Full output SHA-256 `b94660e1edb13257894fca85e28b5a621034884f78e8000dde2623ae26420084`. Its 51 new axiom reports are:

```
'PosetSharedMiddle.volume_eq_lintegral_volume_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.measurable_volume_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.binomForm' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.binomForm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.binomForm_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.binomForm_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.binomForm_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.binomLift' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.binomLift_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.mul_binomForm' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsPolytope.exists_smul_sub_smul_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.neg_smul_mem_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.zero_mem_interior_of_neg_smul_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.interior_nonempty_of_span_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsPolytope.add_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_add_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.smul_add_singleton_add_smul_add_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.minkowski_succ_of_centered' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.minkowski_volume_smul_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.mixedVolume' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.mixedVolume_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_smul_add_smul_eq_mixedVolume' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.mixedVolume_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.mixedVolume_unique_of_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.mixedVolume_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.AlexandrovFenchelMixedVolumeInner' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.alexandrovFenchelStronglyIsomorphicInner_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.convex_dotProduct_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.convex_dotProduct_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.normalFace_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.isCompact_normalFace' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.normalFace_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.isPolytope_normalFace' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.finite_range_normalFace' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.mem_normalFace_of_smul_add_smul_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.normalFace_subset_of_normalFace_smul_add_smul_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.normalFace_eq_of_normalFace_smul_add_smul_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.pyramid' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pyramid_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.isCompact_pyramid' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.dotProduct_pos_of_mem_normalFace' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.aedisjoint_pyramid_normalFace' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.exists_mem_pyramid_normalFace' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_eq_sum_volume_pyramid' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pyramidMap' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pyramidMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.det_pyramidMap_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pyramidConst' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.pyramidConst_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_pyramid' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_alexandrovFenchelMixedVolumeInner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

The remaining 133 reports are exactly the standard-axiom results printed in §IX.5; a whitespace-normalizing check of all 184 reports found no other axiom. In particular, the line for `headline_of_alexandrovFenchelMixedVolumeInner` transitively covers the new proof and the entire earlier reduction.

The new definitions print as:

```
def PosetSharedMiddle.AlexandrovFenchelMixedVolumeInner : Prop :=
∀ (n : ℕ),
  1 ≤ n →
    ∀ (K L : Set (Fin n → ℝ)),
      IsPolytope K →
        IsPolytope L →
          (interior K).Nonempty →
            (interior L).Nonempty →
              StronglyIsomorphic K L →
                ∀ (i : ℕ), 2 ≤ i → i + 2 ≤ n → mixedVolume K L (i - 1) * mixedVolume K L (i + 1) ≤ mixedVolume K L i ^ 2
def PosetSharedMiddle.mixedVolume : {n : ℕ} → Set (Fin n → ℝ) → Set (Fin n → ℝ) → ℕ → ℝ :=
fun {n} K L i => if h : IsPolytope K ∧ IsPolytope L ∧ i ≤ n then ⋯.choose i else 0
def PosetSharedMiddle.binomForm : ℕ → (ℕ → ℝ) → ℝ → ℝ → ℝ :=
fun n V a b => ∑ i ∈ Finset.range (n + 1), ↑(n.choose i) * a ^ (n - i) * b ^ i * V i
def PosetSharedMiddle.binomLift : ℕ → ℝ → ℝ → (ℕ → ℝ) → ℕ → ℝ :=
fun m α β W i => (↑(m + 1 - i) * α * W i + ↑i * β * W (i - 1)) / (↑m + 1)
def PosetSharedMiddle.pyramid.{u_1} : {E : Type u_1} → [inst : AddCommGroup E] → [Module ℝ E] → Set E → Set E :=
fun {E} [AddCommGroup E] [Module ℝ E] F => Set.Icc 0 1 • F
def PosetSharedMiddle.pyramidMap : {m : ℕ} →
  (Fin (m + 1) → ℝ) → Fin (m + 1) → (Fin (m + 1) → ℝ) →ₗ[ℝ] Fin (m + 1) → ℝ :=
fun {m} u j => { toFun := fun x => Fin.cons (u ⬝ᵥ x) (j.removeNth x), map_add' := ⋯, map_smul' := ⋯ }
def PosetSharedMiddle.pyramidConst : {m : ℕ} → (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ :=
fun {m} u j => ((↑m + 1) * |LinearMap.det (pyramidMap u j)|)⁻¹
```

`AlexandrovFenchelStronglyIsomorphicInner` and all 21 earlier definitions print exactly as in §IX.5.

## X.6 Forbidden-construct scan and declaration names

On the final sources, searches for word occurrences of `sorry`, `admit` or `native_decide`, and for lines beginning with `axiom`, `unsafe`, `@[implemented_by` or `@[extern`, found no match in `lean/MathProofs/PosetSharedMiddle/` or `lean/MathProofs/PosetPairShuffle.lean`. The four new modules also contain no `set_option`.

The existing `gen_names.py`/`Clash.lean` check now covers 807 declarations (`names.txt` SHA-256 `0204170080a39b52823123114002a8a240b007042e0a58174c0a724413ac7a5e`). Against the fresh oleans it exits 0 (1.34 s) and prints:

```
ROOT CLASH: DependsOn Statement.lean
checked 807 names
```

The only root-level match is the pre-existing `DependsOn` in `Statement.lean`, as in §V.6. None of the new declaration names is a root-level clash.

## X.7 Negative control

`Neg318j.lean` (Appendix AE, SHA-256 `5851e7c52de2489c4c97c02d0514933478ce0b764207da5e99551ff413056701`) postulates `AlexandrovFenchelMixedVolumeInner` as an axiom, separately proves it with `sorry`, and derives `Headline` from each. Same command as §X.5; exit 0 (1.28 s, 3.69 GB). Output SHA-256 `97f4d0c82724c3180cc65c60c5dc2416a33bb9a7ac66fba078cfcbaa7f3f2f8d`:

```
Neg318j.lean:6:8: warning: declaration uses `sorry`
'neg_headline' depends on axioms: [neg_alexandrovFenchelMVInner, propext, Classical.choice, Quot.sound]
'neg_headline_sorry' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_alexandrovFenchelMixedVolumeInner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

The conditional proof itself has no hidden hypothesis; postulating or using `sorry` for the remaining inequality is visible in the derived headline's axioms.

## X.8 Continuous integration

The integrated commit `9106a068b` has three successful runs (the PR push, the WIP-branch push, and the pull-request event). The PR remains draft and MERGEABLE.

| Commit | Event | Run | Conclusion | Created → build completed (UTC) |
|---|---|---|---|---|
| `9106a068b` | push | [48737209405](https://github.com/derekblair/math-proofs/actions/runs/48737209405) | success | 2026-12-11 07:32:48 → 07:58:00 |
| `9106a068b` | push | [48737209767](https://github.com/derekblair/math-proofs/actions/runs/48737209767) | success | 2026-12-11 07:32:48 → 07:58:25 |
| `9106a068b` | pull_request | [48737216704](https://github.com/derekblair/math-proofs/actions/runs/48737216704) | success | 2026-12-11 07:32:51 → 07:58:22 |

All three logs were downloaded with `gh run view <run> --log` and checked with `logcheck8.py` (Appendix Z, unchanged) against the 59-module list and with `notice_check.py` (Appendix AC, unchanged). Each run compiled all 59 modules, replayed none from cache, and ended `Build completed successfully (18644 jobs).` Each has no `declaration uses 'sorry'`, no `error:`, and no unexpected message on a PR file. The only other PR-file messages are the two standard-axiom `info` lines of `PosetPairShuffle.lean` and the repository-wide module-system notice on exactly the 31 PR modules that import Mathlib directly (`notice: 31; direct Mathlib importers: 31; equal: True`).

## X.9 What Mathlib provides

The searches were repeated over the `Mathlib/` sources at `56a005855ea17e0b0958f73ec801ae140b0a1679` (the checkout used by the adjacent #140 worktree, read-only):

- `Aleksandrov`, `Alexandrov.Fenchel`, `mixedVolume`, `mixed volume` and `Lorentzian`, case-insensitively: no match;
- `strongly isomorphic`, `StronglyIsomorphic`, `normal fan` and `normalFan`: no match;
- `Prekopa`, `Prékopa` and `Leindler`: no match;
- `Brunn`: only the bibliography entry in `Mathlib/Analysis/Convex/Intrinsic.lean`.

The pinned Mathlib has no mixed volumes or Alexandrov–Fenchel inequality. This tranche therefore proves Minkowski's theorem locally instead of claiming it from a library, and leaves only the stated inner-index inequality as a hypothesis.

## X.10 Paper and `CONTENTS.md`

The new Section 18, "Minkowski's theorem for two polytopes", contains the complete face, pyramid, centering, induction and uniqueness proofs, defines mixed volumes and `AlexandrovFenchelMixedVolumeInner`, proves the equivalence with Part IX's hypothesis, and states exactly what remains. The abstract, results list, "What Lean proves", the Lean-name tables and "What is not claimed" all distinguish the proved Minkowski theorem from the unproved Alexandrov–Fenchel inequality. `CONTENTS.md` names the new theorem, the mixed-volume identification and the new conditional headline. The source is ASCII.

Built offline from `preprints/poset-shared-middle-budget/` with the existing Tectonic 0.17.0 binary:

```
$ SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --untrusted paper.tex
```

Exit 0, 33 pages (29 before), no warning in its output. A second build of the same source gave a byte-identical PDF; its log has no `LaTeX Warning`, overfull or underfull box. `paper.tex` SHA-256 `9fc8149cabe38cc0792189234fdceeb27deb4a599a807af9ae4dd51d680bd754`; `paper.pdf` SHA-256 `325388c36fca2a0c30175c22063689b1bdadfedab6af333ca7a164049ff805b8`.

Pages 1–3 and 24–33 of the delivered PDF were rendered at 70 dpi and read. Section 18 occupies pp. 24–27, the Lean tables pp. 28–31, and "What is not claimed" and the references pp. 32–33. No text runs into the margins. Page 1 explicitly says "We do not claim a formal proof of the bound"; p. 32 states the precise remaining hypothesis and the two-polytope limitation.

`paper_names.py` (Appendix Z, unchanged) generated 230 `#print axioms` checks for the Lean names in the paper (`Paper318j.lean`, SHA-256 `4f71559c943dfc4b0edbcf2c6c3ba75647fae1352af2c70320349fd0b8bd9d3f`). Against the fresh oleans, the same command as §X.5 exits 0 (1.71 s, 3.69 GB). Of these, 228 report only `propext`, `Classical.choice` and `Quot.sound`; `Imposed` and `F_four` report no axioms (output SHA-256 `42233cf3d004cb8be42359581465c575ca6562e286892a0b804bc288635132dd`).

## X.11 The exact remaining gap

`Headline` follows from `AlexandrovFenchelMixedVolumeInner` (`headline_of_alexandrovFenchelMixedVolumeInner`), and Lean proves:

```
AlexandrovFenchelStronglyIsomorphicInner ↔ AlexandrovFenchelMixedVolumeInner
```

by `alexandrovFenchelStronglyIsomorphicInner_iff`. The right side is, for every `n ≥ 1`, all strongly isomorphic polytopes `K,L ⊆ ℝⁿ` with nonempty interior, and every `2 ≤ i ≤ n−2`:

```
mixedVolume K L (i-1) * mixedVolume K L (i+1) ≤ mixedVolume K L i ^ 2.
```

For `n ≤ 3` it asserts nothing. For `n ≥ 4`, with `mixedVolume K L i = V(K[n-i],L[i])`, it is exactly the inner-index case of [CP22, Thm 6.2] where the other bodies contain both `K` and `L`.

Compared with Part IX, the new hypothesis is **equivalent**, not logically weaker. The strictly smaller part is the unformalized mathematics: Minkowski's theorem for two polytopes, the existence of nonnegative coefficients, and their identification with `mixedVolume` are now proved, rather than left inside the geometric gap. The earlier explicit hypothesis remains unchanged and sufficient. No stronger library theorem, altered index range, or weakened version of `Headline` has been substituted.

What remains is the Alexandrov–Fenchel inequality itself for these mixed volumes. A proof along [CP22] still needs mixed volumes of `m` polytopes and the facet formula [CP22, Lemma 6.8], the mixed-volume matrices and their hyperbolicity for simple strongly isomorphic polytopes [CP22, Thm 6.15], and the perturbation/limit from simple to general polytopes whose details [CP22] omits. The planar Brunn–Minkowski input and Minkowski's quadratic inequality are already proved in Part IX, but they do not supply the higher-dimensional induction or the general perturbation. This remains a substantial convex-geometry project, so the verdict is PARTIAL rather than PASS.

## X.12 Files changed by this lane

- New: `lean/MathProofs/PosetSharedMiddle/ACPP/Cavalieri.lean`, `PolytopeFace.lean`, `Pyramid.lean`, `MixedVolume.lean`.
- `ACPP/BrunnMinkowski.lean`: factors out the Cavalieri argument; statements unchanged.
- `ACPP/Defs.lean`, `ACPP/StronglyIsomorphic.lean`, `ACPP/MinkowskiQuadratic.lean`: documentation only.
- `Main.lean`: imports `ACPP.MixedVolume`, adds `headline_of_alexandrovFenchelMixedVolumeInner`, and documents the exact gap.
- `lean/docs/poset-shared-middle-budget.md`, `preprints/poset-shared-middle-budget/paper.tex` and `paper.pdf`, and `CONTENTS.md`.
- `VERIFY-318.md`: this Part X, its verdict-history row, and the Part IX supersession note.

The scratch scripts `fresh-build.sh`, `leanchecker-all.sh`, `audit.sh`, `clash.sh`, `paper-check.sh` and `paper_names.py` are the preserved tranche-10 versions of the earlier scripts, with the module count and paths updated. `gen_order.py`, `gen_names.py`, `strip_comments.py` and the underlying checks are unchanged.

## Appendix AD: `Audit318j.lean` (SHA-256 `dd5e6adc95d89a7233c1a959a2be90590cf625e1b23100dcd96a70bf0fa9e836`)

```lean
import MathProofs.PosetSharedMiddle.Main
open PosetSharedMiddle
#print axioms volume_eq_lintegral_volume_slice
#print axioms measurable_volume_slice
#print axioms binomForm
#print axioms binomForm_nonneg
#print axioms binomForm_zero
#print axioms binomForm_sum
#print axioms binomForm_const_mul
#print axioms binomLift
#print axioms binomLift_nonneg
#print axioms mul_binomForm
#print axioms IsPolytope.exists_smul_sub_smul_mem
#print axioms neg_smul_mem_of_le
#print axioms zero_mem_interior_of_neg_smul_mem
#print axioms interior_nonempty_of_span_eq_top
#print axioms IsPolytope.add_singleton
#print axioms volume_add_singleton
#print axioms smul_add_singleton_add_smul_add_singleton
#print axioms minkowski_succ_of_centered
#print axioms minkowski_volume_smul_add_smul
#print axioms mixedVolume
#print axioms mixedVolume_nonneg
#print axioms volume_smul_add_smul_eq_mixedVolume
#print axioms mixedVolume_unique
#print axioms mixedVolume_unique_of_interior
#print axioms mixedVolume_self
#print axioms AlexandrovFenchelMixedVolumeInner
#print axioms alexandrovFenchelStronglyIsomorphicInner_iff
#print axioms convex_dotProduct_le
#print axioms convex_dotProduct_eq
#print axioms normalFace_subset
#print axioms isCompact_normalFace
#print axioms normalFace_convexHull
#print axioms isPolytope_normalFace
#print axioms finite_range_normalFace
#print axioms mem_normalFace_of_smul_add_smul_mem
#print axioms normalFace_subset_of_normalFace_smul_add_smul_eq
#print axioms normalFace_eq_of_normalFace_smul_add_smul_eq
#print axioms pyramid
#print axioms pyramid_subset
#print axioms isCompact_pyramid
#print axioms dotProduct_pos_of_mem_normalFace
#print axioms aedisjoint_pyramid_normalFace
#print axioms exists_mem_pyramid_normalFace
#print axioms volume_eq_sum_volume_pyramid
#print axioms pyramidMap
#print axioms pyramidMap_apply
#print axioms det_pyramidMap_ne_zero
#print axioms pyramidConst
#print axioms pyramidConst_pos
#print axioms volume_pyramid
#print axioms headline_of_alexandrovFenchelMixedVolumeInner
#print axioms headline_of_alexandrovFenchelStronglyIsomorphicInner
#print axioms alexandrovFenchelStronglyIsomorphic_of_inner
#print axioms AlexandrovFenchelStronglyIsomorphic.inner
#print axioms mul_le_sq_of_first_or_last
#print axioms mul_le_sq_of_le_three
#print axioms minkowskiQuadratic
#print axioms minkowskiQuadratic_symm
#print axioms binomPoly_mul_le_sq
#print axioms nonneg_of_binomPoly_nonneg
#print axioms add_mul_pow_eq_binomPoly
#print axioms binomPoly_sub
#print axioms continuous_binomPoly
#print axioms binomPoly_zero
#print axioms brunnMinkowski_plane
#print axioms brunnMinkowski_add
#print axioms brunnMinkowski
#print axioms ofReal_pow_rpow_inv
#print axioms volume_smul_fin
#print axioms brunnMinkowski_mul
#print axioms finCons_smul_add_smul
#print axioms prekopaLeindler_line
#print axioms prekopaLeindler_line_normalized
#print axioms measurable_volume_levelSet
#print axioms lintegral_eq_lintegral_volume_lt
#print axioms brunnMinkowski_line
#print axioms brunnMinkowski_line_of_isCompact
#print axioms headline_of_alexandrovFenchelStronglyIsomorphic
#print axioms headline_of_alexandrovFenchel
#print axioms alexandrovFenchelStronglyIsomorphic_of_twoBodies
#print axioms ksLogConcave_of_alexandrovFenchelStronglyIsomorphic
#print axioms ksLogConcave_of_alexandrovFenchel
#print axioms pairSeq_mul_le_sq
#print axioms volume_smul_orderSlice_add_smul
#print axioms slice_sum_eq_bernstein
#print axioms AlexandrovFenchelStronglyIsomorphic.of_fintype
#print axioms volume_smul_add_smul_pos
#print axioms bernstein_coeff_eq
#print axioms map_subdivPoly
#print axioms natDegree_linear_pow_le
#print axioms natDegree_map_subdivPoly_le
#print axioms eval_map_subdivPoly
#print axioms sum_subdivCoeff
#print axioms subdivCoeff_zero
#print axioms continuous_subdivCoeff
#print axioms mul_le_sq_of_subdivCoeff
#print axioms vectorSpan_smul_add_smul
#print axioms normalFace_eq_sSup
#print axioms normalFace_nonempty
#print axioms normalFace_smul
#print axioms normalFace_smul_add_smul
#print axioms stronglyIsomorphic_smul_add_smul
#print axioms IsPolytope.isConvexBody
#print axioms IsPolytope.smul_add_smul
#print axioms image_smul_add_smul
#print axioms volume_image_funCongrLeft
#print axioms dotProduct_funCongrLeft
#print axioms normalFace_image
#print axioms finrank_vectorSpan_image
#print axioms StronglyIsomorphic.image
#print axioms IsPolytope.image
#print axioms interior_image_nonempty
#print axioms exists_levelShift_mem
#print axioms zeroOneSet_finite
#print axioms mem_zeroOneSet_of_mem_extremePoints
#print axioms orderSlice_eq_convexHull
#print axioms isPolytope_orderSlice
#print axioms interior_orderSlice_nonempty
#print axioms stronglyIsomorphic_orderSlice
#print axioms weightedMean_mem_Ioo
#print axioms smul_orderSlice_add_smul
#print axioms volume_orderSlice
#print axioms volume_orderSlice_eq_sum
#print axioms volume_sliceCell
#print axioms sliceCell_eq_empty
#print axioms sliceCell_eq_preimage
#print axioms card_between
#print axioms card_ne
#print axioms volume_sliceExt_not_injective
#print axioms orderSlice_subset_union
#print axioms sliceCell_disjoint
#print axioms orderSlice_minkowski
#print axioms isCompact_orderSlice
#print axioms convex_orderSlice
#print axioms zero_mem_orderSlice_zero
#print axioms upperIndicator_mem_orderSlice_one
#print axioms volume_chainSet
#print axioms sum_volume_chainSet
#print axioms volume_chainSet_equiv_eq
#print axioms volume_not_injective
#print axioms volume_eq_add_eq_zero
#print axioms measurePreserving_shear
#print axioms volume_subtype_prod
#print axioms val_eq_lowerCount
#print axioms headline_of_logConcave
#print axioms kahnLinial_of_logConcave
#print axioms sum_le_one_sub_exp_mul
#print axioms exists_one_add_pow_le_exp_mul
#print axioms one_add_pow_le_exp_mul
#print axioms IsLCSeq.mul_sub_le_sq
#print axioms headline_of_kahnLinial_logConcave
#print axioms headline_of_kahnLinial_packing_logConcave
#print axioms ksPacking_of_logConcave
#print axioms bftCaseB_of_logConcave
#print axioms caseB_height_bound
#print axioms one_third_le_of_isLCSeq
#print axioms exists_one_add_pow_lt
#print axioms pow_lt_of_mem_Icc
#print axioms exists_isPacked
#print axioms IsPacked.seqHeight_le
#print axioms IsPacked.seqHeight_le_of_isLCSeq
#print axioms IsLCSeq.sum_mul_le_sq_div
#print axioms IsLCSeq.sum_mul_le
#print axioms IsLCSeq.mul_tail_le
#print axioms IsLCSeq.le_geom
#print axioms sum_mul_ge_of_le_geom
#print axioms isLCSeq_pairSeq
#print axioms pairSeq_succ_le_add
#print axioms prob_promote
#print axioms PromSteps.inj
#print axioms PromSteps.exists_of_lt
#print axioms LinExt.exists_moveRight
#print axioms pairSeq_noGap
#print axioms pairSeq_one_pos
#print axioms pairSeq_two_add_le
#print axioms sum_pairSeq
#print axioms height_sub_eq_sum
#print axioms prob_succ_eq_prob_succ
#print axioms headline_of_kahnLinial_packing_caseB
#print axioms headline_of_bft
#print axioms headline_of_cited
#print axioms bftCaseDIneq
#print axioms bftCrossProduct
#print axioms components
#check @headline_of_alexandrovFenchelStronglyIsomorphicInner
#check @alexandrovFenchelStronglyIsomorphic_of_inner
#check @AlexandrovFenchelStronglyIsomorphic.inner
#check @mul_le_sq_of_first_or_last
#check @mul_le_sq_of_le_three
#check @minkowskiQuadratic
#check @minkowskiQuadratic_symm
#check @binomPoly_mul_le_sq
#check @brunnMinkowski_plane
#check @brunnMinkowski_add
#check @brunnMinkowski
#check @brunnMinkowski_mul
#check @prekopaLeindler_line
#check @brunnMinkowski_line
#check @headline_of_alexandrovFenchelStronglyIsomorphic
#check @ksLogConcave_of_alexandrovFenchelStronglyIsomorphic
#check @alexandrovFenchelStronglyIsomorphic_of_twoBodies
#check @AlexandrovFenchelStronglyIsomorphic.of_fintype
#check @pairSeq_mul_le_sq
#check @volume_smul_orderSlice_add_smul
#check @mul_le_sq_of_subdivCoeff
#check @sum_subdivCoeff
#check @subdivCoeff_zero
#check @stronglyIsomorphic_smul_add_smul
#check @isPolytope_orderSlice
#check @interior_orderSlice_nonempty
#check @stronglyIsomorphic_orderSlice
#check @orderSlice_eq_convexHull
#check @headline_of_alexandrovFenchel
#check @ksLogConcave_of_alexandrovFenchel
#check @bernstein_coeff_eq
#check @volume_orderSlice
#check @orderSlice_minkowski
#check @volume_chainSet
#check @headline_of_logConcave
#check @kahnLinial_of_logConcave
#check @sum_le_one_sub_exp_mul
#check @exists_one_add_pow_le_exp_mul
#check @headline_of_kahnLinial_logConcave
#check @headline_of_kahnLinial_packing_logConcave
#check @ksPacking_of_logConcave
#check @bftCaseB_of_logConcave
#check @isLCSeq_pairSeq
#check @pairSeq_succ_le_add
#check @exists_isPacked
#check @IsPacked.seqHeight_le_of_isLCSeq
#check @one_third_le_of_isLCSeq
#print AlexandrovFenchelMixedVolumeInner
#print mixedVolume
#print binomForm
#print binomLift
#print pyramid
#print pyramidMap
#print pyramidConst
#print AlexandrovFenchelStronglyIsomorphicInner
#print binomPoly
#print AlexandrovFenchelStronglyIsomorphic
#print StronglyIsomorphic
#print normalFace
#print IsPolytope
#print subdivPoly
#print subdivCoeff
#print zeroOneSet
#print IsConvexBody
#print AlexandrovFenchelTwoBodies
#print orderPolytope
#print orderSlice
#print sliceExt
#print Headline
#print KSLogConcave
#print KahnLinial
#print KSPacking
#print BFTCaseB
#print pairSeq
#print IsLCSeq
#print prob
#print LinExt
```

## Appendix AE: `Neg318j.lean` (SHA-256 `5851e7c52de2489c4c97c02d0514933478ce0b764207da5e99551ff413056701`)

```lean
import MathProofs.PosetSharedMiddle.Main
open PosetSharedMiddle
axiom neg_alexandrovFenchelMVInner : AlexandrovFenchelMixedVolumeInner
theorem neg_headline : Headline :=
  headline_of_alexandrovFenchelMixedVolumeInner neg_alexandrovFenchelMVInner
theorem neg_sorryAlexandrovFenchelMVInner : AlexandrovFenchelMixedVolumeInner := sorry
theorem neg_headline_sorry : Headline :=
  headline_of_alexandrovFenchelMixedVolumeInner neg_sorryAlexandrovFenchelMVInner
#print axioms neg_headline
#print axioms neg_headline_sorry
#print axioms headline_of_alexandrovFenchelMixedVolumeInner
```

# Part XI: formalization lane `math-formalize11-318` (nibbles), 2026-12-11

- **Brief.** Tranche 11, after Part X's PARTIAL verdict. Merge current `master` if moved and push both branches; discharge `AlexandrovFenchelMixedVolumeInner` by the largest faithful increment available, checking the transcription verbatim against its source; if that is infeasible, prove the largest increment and restate the gap as a strictly smaller explicit hypothesis without weakening `Headline` or any earlier hypothesis. Make the paper and `CONTENTS.md` agree with Lean, and append this report with fresh-build, exit-code and axiom evidence.
- **Start.** PR #318 at `a623b02cf` (Part X's report commit), draft, MERGEABLE, with push and pull-request CI green. The paper had 33 pages (SHA-256 `325388c36fca2a0c30175c22063689b1bdadfedab6af333ca7a164049ff805b8`). The local WIP branch was one commit behind and was synchronized. `origin/master` was `07cd3e281`, already an ancestor (§XI.1).
- **Lane commits.**
  - `f2cdf33df`: proves `mixedVolume_symm`, states `AlexandrovFenchelMixedVolumeInnerLower`, proves it equivalent to `AlexandrovFenchelMixedVolumeInner`, and adds `headline_of_alexandrovFenchelMixedVolumeInnerLower`. Updates the module documentation, paper, PDF and `CONTENTS.md`. The Lean sources and paper are final as of this commit.
  - A last commit adds this Part XI and its CI evidence, with no Lean or paper change.
- **Toolchain.** Unchanged: Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, and Tectonic 0.17.0 with its offline cache. Nothing was installed. Builds and replays ran one at a time under the stated memory limits, waiting for the shared #140 lane to finish each time. Free disk was 467 GB, above the 100 GB floor.

## Verdict: PARTIAL

**Proved in Lean** (namespace `PosetSharedMiddle`), with only the standard axioms:

| Statement | Lean | Content |
|---|---|---|
| Symmetry of mixed volumes, [CP22, §6.1] | `mixedVolume_symm` | For polytopes `K,L ⊆ ℝⁿ` and `i ≤ n`, `mixedVolume K L i = mixedVolume L K (n-i)` |
| Lower-half restriction | `AlexandrovFenchelMixedVolumeInnerLower` | The inner-index Alexandrov–Fenchel inequality only for `2 ≤ i` and `2i ≤ n` |
| Lower half implies all inner indices | `alexandrovFenchelMixedVolumeInner_of_lower` | For `2i > n`, apply the lower hypothesis to `L,K` at `n-i` and reflect the three mixed volumes |
| Full inner hypothesis implies lower half | `AlexandrovFenchelMixedVolumeInner.lower` | Immediate inclusion; together they give `alexandrovFenchelMixedVolumeInner_iff_lower` |
| PR #318's headline | `headline_of_alexandrovFenchelMixedVolumeInnerLower` | `AlexandrovFenchelMixedVolumeInnerLower → Headline` |

The new hypothesis is **strictly smaller as a set of assertions** than `AlexandrovFenchelMixedVolumeInner`: it retains only the lower-index inequalities and omits every upper inner index when `n ≥ 5`. It asserts nothing for `n ≤ 3`; for `n = 4` the sole inner index `i = 2` is retained. Both directions of the equivalence with the full inner hypothesis are kernel-checked, and all earlier conditional routes remain available.

**Not proved:** `Headline`. The remaining hypothesis is the lower half of the inner-index Alexandrov–Fenchel inequality for mixed volumes of two strongly isomorphic polytopes with nonempty interior. The mixed-volume matrices of arbitrarily many polytopes, their hyperbolicity, and the simple-to-general perturbation/limit needed by the proof in [CP22] are not formalized (§XI.11).

`Headline`, `AlexandrovFenchelMixedVolumeInner`, `AlexandrovFenchelStronglyIsomorphicInner`, and every earlier hypothesis are unchanged. `git diff a623b02cf..f2cdf33df -- lean/MathProofs/PosetSharedMiddle/Statement.lean` is empty. `ACPP/MixedVolume.lean` changes only by five new declarations and documentation; `Main.lean` only by the sixth, the new headline theorem, and documentation. No lakefile, toolchain, manifest or workflow file changes.

## XI.1 `master` and branch synchronization

At the start, `git fetch origin --prune` returned `origin/master = 07cd3e281292b9e13387a5982d4298a4bdfb8d5c`; `git merge-base --is-ancestor origin/master HEAD` succeeded, so there was nothing to merge. The WIP branch was fast-forwarded from `9106a068b` to Part X's report commit `a623b02cf`. After the Lean and paper commit, `f2cdf33df` was pushed as a fast-forward to both `brian/poset-shared-middle-budget-20261207` and `lane/math-verify-318-wip-20261210`. The report commit is pushed to both branches as well. The PR remains draft and was not merged or commented on.

## XI.2 Source transcription

The source is the same [CP22] PDF checked in Part X: *Introduction to the combinatorial atlas*, arXiv:2203.01533v1, 28 pages, SHA-256 `0a72f940f33f0812758568fc46361d6f7d1edb54ad43cdf1031caee4ef502921`.

- §6.1, immediately after Theorem 6.1's volume expansion, states: "where the functions V(·) are nonnegative and symmetric." `mixedVolume_symm` is exactly the two-body consequence: exchanging the two bodies and reversing the order of the `n` arguments gives `V(K[n-i],L[i]) = V(L[i],K[n-i])`. The proof does not assume symmetry as an extra theorem: it applies `mixedVolume_unique` to the reflected coefficients, which are nonnegative by `mixedVolume_nonneg` and satisfy the volume expansion by `volume_smul_add_smul_eq_mixedVolume`, `Finset.sum_range_reflect` and `Nat.choose_symm`.
- Theorem 6.2 is the same Alexandrov–Fenchel inequality checked in §X.2. `AlexandrovFenchelMixedVolumeInnerLower` retains only its instances with `2 ≤ i` and `2i ≤ n`; no different inequality or stronger geometric hypothesis is introduced.
- For an omitted index `2i > n`, set `j = n-i`. The original inner range `i + 2 ≤ n` gives `2 ≤ j`, and `2i > n` gives `2j ≤ n`. Swapping `K,L` and applying the lower hypothesis at `j` gives the desired inequality after rewriting with `mixedVolume_symm` at `i-1`, `i`, and `i+1`. Strong isomorphism is used only through the symmetry of its defining equality. This index calculation is checked by Lean's `omega`, not by an unrecorded assertion.

## XI.3 Proof architecture

`mixedVolume_symm` sets `W_j = mixedVolume K L (n-j)`. For `a,b > 0`, commutativity of Minkowski addition and the original mixed-volume expansion give

```
volume (a • L + b • K) =
  ENNReal.ofReal (∑ j ≤ n, C(n,j) a^(n-j) b^j W_j).
```

The sum is reversed with `Finset.sum_range_reflect`, so `mixedVolume_unique hL hK W` identifies `W_j` with `mixedVolume L K j`; taking `j = n-i` proves the symmetry.

`alexandrovFenchelMixedVolumeInner_of_lower` splits on `2i ≤ n`. The lower case is a direct application. In the upper case it applies the hypothesis to `L,K` at `n-i`, normalizes the three index arithmetic identities, and rewrites by `mixedVolume_symm`; commutativity of multiplication completes the inequality. `AlexandrovFenchelMixedVolumeInner.lower` is the reverse inclusion, and `alexandrovFenchelMixedVolumeInner_iff_lower` packages both. `Main` composes the forward implication with Part X's headline route. No earlier proof is altered.

## XI.4 Fresh build and independent kernel replay

The same 59-module import closure was compiled from `f2cdf33dfda8df3c11fbd15fb23712ae0cfeb8ef` into a new empty directory, with `dirty=0` for Lean sources outside `lean/docs`. Each compile used:

```
$ systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 \
    env LEAN_PATH=<toolchain lib>:<Mathlib and dependencies>:<fresh11> \
    lean -DwarningAsError=true -R . -o <fresh11>/<module>.olean \
       -i <fresh11>/<module>.ilean <source>.lean
```

The fresh log runs from `2026-12-11T08:35:51Z` to `08:37:31Z` and records 59 oleans. Every module was replayed with `leanchecker` under `MemoryMax=4G`, from `08:38:12Z` to `08:39:27Z`. **B** is compile and **R** independent replay; times are seconds.

| Module | B exit | R exit | B wall | R wall |
|---|---:|---:|---:|---:|
| `PosetSharedMiddle/Statement` | 0 | 0 | 0.79 | 1.41 |
| `MathProofs/PosetPairShuffle` | 0 | 0 | 1.61 | 1.43 |
| `PosetSharedMiddle/Extension` | 0 | 0 | 1.25 | 1.23 |
| `PosetSharedMiddle/Imposed` | 0 | 0 | 1.30 | 1.23 |
| `PosetSharedMiddle/Chain` | 0 | 0 | 1.70 | 1.29 |
| `PosetSharedMiddle/Binomial` | 0 | 0 | 1.23 | 1.15 |
| `PosetSharedMiddle/SharedMiddle` | 0 | 0 | 1.20 | 1.25 |
| `PosetSharedMiddle/MarkedPath` | 0 | 0 | 1.29 | 1.26 |
| `PosetSharedMiddle/FirstVertex` | 0 | 0 | 1.18 | 1.24 |
| `PosetSharedMiddle/Margin` | 0 | 0 | 0.95 | 1.02 |
| `PosetSharedMiddle/Balance` | 0 | 0 | 1.20 | 1.24 |
| `PosetSharedMiddle/ACPP/Expect` | 0 | 0 | 1.34 | 1.28 |
| `PosetSharedMiddle/ACPP/Packed` | 0 | 0 | 4.63 | 1.19 |
| `PosetSharedMiddle/ACPP/Defs` | 0 | 0 | 1.29 | 1.24 |
| `PosetSharedMiddle/ACPP/Swap` | 0 | 0 | 1.50 | 1.33 |
| `PosetSharedMiddle/ACPP/Component` | 0 | 0 | 1.43 | 1.34 |
| `PosetSharedMiddle/ACPP/CaseD` | 0 | 0 | 3.59 | 1.46 |
| `PosetSharedMiddle/ACPP/Dual` | 0 | 0 | 1.26 | 1.26 |
| `PosetSharedMiddle/ACPP/Structure` | 0 | 0 | 1.51 | 1.33 |
| `PosetSharedMiddle/ACPP/ChooseTriple` | 0 | 0 | 2.11 | 1.37 |
| `PosetSharedMiddle/ACPP/Displacement` | 0 | 0 | 2.53 | 1.49 |
| `PosetSharedMiddle/ACPP/Theorem13` | 0 | 0 | 1.34 | 1.28 |
| `PosetSharedMiddle/ACPP/CaseA` | 0 | 0 | 1.57 | 1.28 |
| `PosetSharedMiddle/ACPP/PackedMono` | 0 | 0 | 4.02 | 1.37 |
| `PosetSharedMiddle/ACPP/CaseC` | 0 | 0 | 2.74 | 1.38 |
| `PosetSharedMiddle/ACPP/CaseDIneq` | 0 | 0 | 4.28 | 2.15 |
| `PosetSharedMiddle/ACPP/ListExt` | 0 | 0 | 0.84 | 0.92 |
| `PosetSharedMiddle/ACPP/Fishburn` | 0 | 0 | 2.03 | 1.19 |
| `PosetSharedMiddle/ACPP/Positions` | 0 | 0 | 1.10 | 1.04 |
| `PosetSharedMiddle/ACPP/LinExtList` | 0 | 0 | 0.95 | 1.03 |
| `PosetSharedMiddle/ACPP/CrossProduct` | 0 | 0 | 1.47 | 1.27 |
| `PosetSharedMiddle/ACPP/LogConcave` | 0 | 0 | 1.08 | 1.02 |
| `PosetSharedMiddle/ACPP/CaseBIneq` | 0 | 0 | 3.59 | 1.21 |
| `PosetSharedMiddle/ACPP/Shift` | 0 | 0 | 1.40 | 1.37 |
| `PosetSharedMiddle/ACPP/PairSeq` | 0 | 0 | 1.73 | 1.56 |
| `PosetSharedMiddle/ACPP/Promotion` | 0 | 0 | 1.33 | 1.33 |
| `PosetSharedMiddle/ACPP/Lemma23` | 0 | 0 | 1.60 | 1.39 |
| `PosetSharedMiddle/ACPP/KSSeq` | 0 | 0 | 1.13 | 1.24 |
| `PosetSharedMiddle/ACPP/PackingSeq` | 0 | 0 | 2.36 | 1.17 |
| `PosetSharedMiddle/ACPP/Packing` | 0 | 0 | 1.30 | 1.26 |
| `PosetSharedMiddle/ACPP/CaseB` | 0 | 0 | 1.81 | 1.36 |
| `PosetSharedMiddle/ACPP/KahnLinialSeq` | 0 | 0 | 1.29 | 1.09 |
| `PosetSharedMiddle/ACPP/KahnLinial` | 0 | 0 | 1.21 | 1.24 |
| `PosetSharedMiddle/ACPP/AlexandrovFenchel` | 0 | 0 | 1.01 | 1.13 |
| `PosetSharedMiddle/ACPP/ChainVolume` | 0 | 0 | 1.44 | 1.18 |
| `PosetSharedMiddle/ACPP/OrderSlice` | 0 | 0 | 1.06 | 1.03 |
| `PosetSharedMiddle/ACPP/SliceVolume` | 0 | 0 | 1.96 | 1.38 |
| `PosetSharedMiddle/ACPP/Subdivision` | 0 | 0 | 1.19 | 1.09 |
| `PosetSharedMiddle/ACPP/StronglyIsomorphic` | 0 | 0 | 1.40 | 1.21 |
| `PosetSharedMiddle/ACPP/SlicePolytope` | 0 | 0 | 1.52 | 1.33 |
| `PosetSharedMiddle/ACPP/KahnSaks` | 0 | 0 | 1.76 | 1.32 |
| `PosetSharedMiddle/ACPP/PrekopaLeindler` | 0 | 0 | 1.37 | 1.19 |
| `PosetSharedMiddle/ACPP/Cavalieri` | 0 | 0 | 1.09 | 1.16 |
| `PosetSharedMiddle/ACPP/BrunnMinkowski` | 0 | 0 | 1.85 | 1.20 |
| `PosetSharedMiddle/ACPP/MinkowskiQuadratic` | 0 | 0 | 2.22 | 1.26 |
| `PosetSharedMiddle/ACPP/PolytopeFace` | 0 | 0 | 2.10 | 1.17 |
| `PosetSharedMiddle/ACPP/Pyramid` | 0 | 0 | 1.63 | 1.26 |
| `PosetSharedMiddle/ACPP/MixedVolume` | 0 | 0 | 1.82 | 1.35 |
| `PosetSharedMiddle/Main` | 0 | 0 | 1.27 | 1.29 |

The largest fresh RSS was 3.75 GB and the largest replay RSS 3.31 GB. No module log has a warning or error. The nonexistent-module control exits 1 (0.54 s) with `Could not find any oleans for: MathProofs.PosetSharedMiddle.NoSuchModule`.

## XI.5 Axiom audit

`Audit318k.lean` (Appendix AF, SHA-256 `4fd22873f6f19bba276580352bfa7693f20e54ea3a5b254b7992851b9f8b8b03`) prints axioms for the six new declarations and the 184 of Part X, checks the new theorem types, and prints the new lower-half definition. It ran against the fresh oleans with the same command as §XI.4:

```
$ systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 \
    env LEAN_PATH=<toolchain lib>:<Mathlib and dependencies>:<fresh11> lean Audit318k.lean
```

Exit 0 (1.54 s, 3.73 GB). Full output SHA-256 `145d19d1e1c47109ff4781c19f430307c302144fd87c7028d8f4ca0c914ed11b`. The six new axiom reports are:

```
'PosetSharedMiddle.mixedVolume_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.AlexandrovFenchelMixedVolumeInnerLower' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.alexandrovFenchelMixedVolumeInner_of_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.AlexandrovFenchelMixedVolumeInner.lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.alexandrovFenchelMixedVolumeInner_iff_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.headline_of_alexandrovFenchelMixedVolumeInnerLower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

All 190 reports have only `propext`, `Classical.choice` and `Quot.sound`; the other 184 are those printed in §X.5. The new type and definition output is:

```
@mixedVolume_symm : ∀ {n : ℕ} {K L : Set (Fin n → ℝ)},
  IsPolytope K → IsPolytope L → ∀ i ≤ n, mixedVolume K L i = mixedVolume L K (n - i)
alexandrovFenchelMixedVolumeInner_of_lower : AlexandrovFenchelMixedVolumeInnerLower → AlexandrovFenchelMixedVolumeInner
AlexandrovFenchelMixedVolumeInner.lower : AlexandrovFenchelMixedVolumeInner → AlexandrovFenchelMixedVolumeInnerLower
alexandrovFenchelMixedVolumeInner_iff_lower : AlexandrovFenchelMixedVolumeInner ↔ AlexandrovFenchelMixedVolumeInnerLower
headline_of_alexandrovFenchelMixedVolumeInnerLower : AlexandrovFenchelMixedVolumeInnerLower → Headline
def PosetSharedMiddle.AlexandrovFenchelMixedVolumeInnerLower : Prop :=
∀ (n : ℕ),
  1 ≤ n →
    ∀ (K L : Set (Fin n → ℝ)),
      IsPolytope K →
        IsPolytope L →
          (interior K).Nonempty →
            (interior L).Nonempty →
              StronglyIsomorphic K L →
                ∀ (i : ℕ), 2 ≤ i → 2 * i ≤ n → mixedVolume K L (i - 1) * mixedVolume K L (i + 1) ≤ mixedVolume K L i ^ 2
```

The full inner definition is printed immediately before it and is unchanged from Part X.

## XI.6 Forbidden constructs and declaration names

Searches on the final sources found no `sorry`, `admit` or `native_decide`, no declaration beginning `axiom`, `unsafe`, `@[implemented_by` or `@[extern`, and no `set_option` in `ACPP/MixedVolume.lean`. The same scans cover `PosetPairShuffle.lean` as in Part X.

The root-name check now covers 813 declarations (`names.txt` SHA-256 `33e1994a0a146d5a51e652e74d6ac5e0c46e839e4a882382e32b5c2dff7769d4`). It exits 0 (1.40 s) and prints:

```
ROOT CLASH: DependsOn Statement.lean
checked 813 names
```

The only match is the pre-existing `DependsOn`, as in every earlier tranche; none of the six new names clashes at root.

## XI.7 Negative control

`Neg318k.lean` (Appendix AG, SHA-256 `317a3e86b7317cd378dc128a6a07485c1a157c200b769fabffb692617ecad744`) postulates the lower-half hypothesis as an axiom and separately proves it with `sorry`, deriving `Headline` from each. Same command as §XI.5; exit 0 (1.20 s, 3.71 GB). Output SHA-256 `88cada8eb4e789f57ddbc01f0c7b8f8e677108da4d52d7c4a579f085fe710ec7`:

```
Neg318k.lean:6:8: warning: declaration uses `sorry`
'neg_headline' depends on axioms: [neg_alexandrovFenchelMVInnerLower, propext, Classical.choice, Quot.sound]
'neg_headline_sorry' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_alexandrovFenchelMixedVolumeInnerLower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

The conditional proof itself has neither the custom axiom nor `sorryAx`; either insertion is visible transitively in the headline.

## XI.8 Continuous integration

The Lean and paper commit `f2cdf33df` has three successful runs (the PR push, WIP-branch push and pull-request event). The PR remains draft and MERGEABLE.

| Commit | Event | Run | Conclusion | Created → build completed (UTC) |
|---|---|---|---|---|
| `f2cdf33df` | push (PR branch) | [48746015786](https://github.com/derekblair/math-proofs/actions/runs/48746015786) | success | 2026-12-11 08:34:14 → 09:05:19 |
| `f2cdf33df` | push (WIP branch) | [48746015848](https://github.com/derekblair/math-proofs/actions/runs/48746015848) | success | 2026-12-11 08:34:14 → 08:56:50 |
| `f2cdf33df` | pull_request | [48746024161](https://github.com/derekblair/math-proofs/actions/runs/48746024161) | success | 2026-12-11 08:34:18 → 09:05:09 |

All three logs were downloaded and checked with `logcheck8.py` and `notice_check.py`. Each compiled all 59 modules, replayed none from cache, and ended `Build completed successfully (18644 jobs).` Each has no `declaration uses 'sorry'`, no `error:` and no unexpected message on a PR file. The only other PR-file messages are the two standard-axiom `info` lines of `PosetPairShuffle.lean` and the module-system notice on exactly the 31 PR modules that import Mathlib directly (`notice: 31; direct Mathlib importers: 31; equal: True`).

## XI.9 Mathlib

The pinned Mathlib is unchanged, as are the search results of §X.9: no mixed volumes, Alexandrov–Fenchel inequality, strong-isomorphism/normal-fan implementation or Prékopa–Leindler inequality. `Brunn` still occurs only in the bibliography of `Mathlib/Analysis/Convex/Intrinsic.lean`. The new result is proved from the local mixed-volume definition, not obtained by hiding the remaining inequality behind a library axiom.

## XI.10 Paper and `CONTENTS.md`

Section 18 now includes the symmetry lemma, the lower-half definition, the equivalence proof and the precise remaining lower-half gap. The abstract, results list, "What Lean proves", the Lean table and "What is not claimed" all say that the margin is conditional on this lower half. `CONTENTS.md` names `mixedVolume_symm`, `AlexandrovFenchelMixedVolumeInnerLower`, the equivalence and the new conditional headline. All earlier conditional forms are retained.

Built offline with Tectonic 0.17.0:

```
$ SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --untrusted --keep-logs paper.tex
```

Exit 0, 34 pages (33 before). The first revision had one underfull paragraph in the corollary heading; removing the two long Lean names from that heading eliminated it, and all six new names remain in the table. The final output has no warning, and its log has no `LaTeX Warning`, underfull or overfull box. A second build in a separate directory produced a byte-identical PDF. `paper.tex` SHA-256 `2193e628829b66291702fa547df994d2e764aedfb232be860cddb4346bc60106`; `paper.pdf` SHA-256 `4361b81b10ca42c393252a992a209dc369ca27c9d71ad2cf2163caf0efd6f9ed`.

Pages 1–4 and 27–34 were rendered and read. The symmetry and lower-half proof is on p. 27, the limitations begin on p. 28, the final Lean table is on p. 32, and the references end on p. 34. No text runs into the margins. The abstract explicitly says that no formal proof of the bound is claimed.

`paper_names.py` generated 236 checks (`Paper318k.lean`, SHA-256 `b566cb0812777db8eacc0ac3bd8a95f2a9e156d47b8b39d701ff605110f328eb`). Against the fresh oleans, exit 0 (1.54 s, 3.72 GB): 234 names report only `propext`, `Classical.choice` and `Quot.sound`, while `Imposed` and `F_four` report no axioms. Output SHA-256 `4b0c5d43a23ab581a5c8b18b3c724c068a1eb88397eab20847dbff6fb9cee75f`.

## XI.11 The exact remaining gap

The sufficient hypothesis is now `AlexandrovFenchelMixedVolumeInnerLower`: for every `n ≥ 1`, all strongly isomorphic polytopes `K,L ⊆ ℝⁿ` with nonempty interior, and every `2 ≤ i` with `2i ≤ n`,

```
mixedVolume K L (i-1) * mixedVolume K L (i+1) ≤ mixedVolume K L i ^ 2.
```

This is a strict subset of Part X's `AlexandrovFenchelMixedVolumeInner`, which quantifies over every `2 ≤ i ≤ n-2`. For `n ≥ 5` the upper indices are genuinely fewer assertions; for `n ≤ 3` there are none. Lean proves both implications between the lower-half and full-inner statements, so this compares what the hypotheses assert, not a claim that one classical theorem could hold while the other fails.

No further Alexandrov–Fenchel case is proved in this tranche. The remaining work is still the higher-dimensional theory: mixed volumes of `m` polytopes and the facet formula, the hyperbolicity of mixed-volume matrices for simple strongly isomorphic polytopes [CP22, Thm 6.15], and the perturbation and limit to general polytopes whose details [CP22] omits. Planar Brunn–Minkowski, Minkowski's quadratic inequality, the two-body Minkowski theorem and now symmetry/index reflection are proved; they do not supply that induction or perturbation. The verdict is therefore PARTIAL, with a strictly smaller explicit hypothesis rather than an unconditional headline.

## XI.12 Files changed by this lane

- `lean/MathProofs/PosetSharedMiddle/ACPP/MixedVolume.lean`: `mixedVolume_symm`, the lower-half hypothesis, both implications and their equivalence.
- `lean/MathProofs/PosetSharedMiddle/Main.lean`: `headline_of_alexandrovFenchelMixedVolumeInnerLower` and updated documentation.
- `lean/docs/poset-shared-middle-budget.md`, `preprints/poset-shared-middle-budget/paper.tex` and `paper.pdf`, and `CONTENTS.md`.
- `VERIFY-318.md`: this Part XI, its verdict-history row and the Part X supersession note.

The scratch scripts are the tranche-11 versions of those of Part X, with fresh output and log paths. The module list and all underlying checks are unchanged.

## Appendix AF: `Audit318k.lean` (SHA-256 `4fd22873f6f19bba276580352bfa7693f20e54ea3a5b254b7992851b9f8b8b03`)

`Audit318k.lean` is `Audit318j.lean` (Appendix AD) with exactly the following additions. After `#print axioms mixedVolume_unique_of_interior`, insert:

```lean
#print axioms mixedVolume_symm
```

After `#print axioms alexandrovFenchelStronglyIsomorphicInner_iff`, insert:

```lean
#print axioms AlexandrovFenchelMixedVolumeInnerLower
#print axioms alexandrovFenchelMixedVolumeInner_of_lower
#print axioms AlexandrovFenchelMixedVolumeInner.lower
#print axioms alexandrovFenchelMixedVolumeInner_iff_lower
#print axioms headline_of_alexandrovFenchelMixedVolumeInnerLower
```

After `#check @one_third_le_of_isLCSeq`, insert:

```lean
#check @mixedVolume_symm
#check @alexandrovFenchelMixedVolumeInner_of_lower
#check @AlexandrovFenchelMixedVolumeInner.lower
#check @alexandrovFenchelMixedVolumeInner_iff_lower
#check @headline_of_alexandrovFenchelMixedVolumeInnerLower
```

Finally, immediately after `#print AlexandrovFenchelMixedVolumeInner`, insert:

```lean
#print AlexandrovFenchelMixedVolumeInnerLower
```

The resulting 275-line file has the SHA-256 in the heading and produces the output of §XI.5. This explicit delta avoids duplicating the 263 lines of Appendix AD while making the driver exactly reproducible.

## Appendix AG: `Neg318k.lean` (SHA-256 `317a3e86b7317cd378dc128a6a07485c1a157c200b769fabffb692617ecad744`)

```lean
import MathProofs.PosetSharedMiddle.Main
open PosetSharedMiddle
axiom neg_alexandrovFenchelMVInnerLower : AlexandrovFenchelMixedVolumeInnerLower
theorem neg_headline : Headline :=
  headline_of_alexandrovFenchelMixedVolumeInnerLower neg_alexandrovFenchelMVInnerLower
theorem neg_sorryAlexandrovFenchelMVInnerLower : AlexandrovFenchelMixedVolumeInnerLower := sorry
theorem neg_headline_sorry : Headline :=
  headline_of_alexandrovFenchelMixedVolumeInnerLower neg_sorryAlexandrovFenchelMVInnerLower
#print axioms neg_headline
#print axioms neg_headline_sorry
#print axioms headline_of_alexandrovFenchelMixedVolumeInnerLower
```

# Part XII: formalization lane `math-formalize12-318` (nibbles), 2026-12-11

- **Brief.** Tranche 12, after Part XI's PARTIAL verdict. Merge current `master` if moved and push both branches; discharge `AlexandrovFenchelMixedVolumeInnerLower` by the largest faithful increment available, checking the transcription verbatim against its source; if that is infeasible, prove the largest increment and restate the gap as a strictly smaller explicit hypothesis without weakening `Headline` or any earlier hypothesis. Make the paper and `CONTENTS.md` agree with Lean, and append this report with fresh-build, exit-code and axiom evidence.
- **Start.** PR #318 at `4f82540b1` (Part XI's report commit), draft, MERGEABLE, with push and pull-request CI green. The paper had 34 pages (SHA-256 `4361b81b10ca42c393252a992a209dc369ca27c9d71ad2cf2163caf0efd6f9ed`). The worktree was clean and both branches were synchronized. `origin/master` was `07cd3e281`, already an ancestor (§XII.1).
- **Lane commits.**
  - `a8e4560da`: proves translation invariance of mixed volumes and strong isomorphism, states `AlexandrovFenchelMixedVolumeInnerLowerCentered`, proves it equivalent to `AlexandrovFenchelMixedVolumeInnerLower`, and adds `headline_of_alexandrovFenchelMixedVolumeInnerLowerCentered`. Updates the module documentation, paper, PDF and `CONTENTS.md`. The Lean sources and paper are final as of this commit.
  - A last commit adds this Part XII and its CI evidence, with no Lean or paper change.
- **Toolchain.** Unchanged: Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, and Tectonic 0.17.0 with its offline cache. Nothing was installed. Builds and replays ran one at a time under the stated memory limits, waiting for the shared #140 lane to finish each time. Free disk stayed at least 466 GB, above the 100 GB floor.

## Verdict: PARTIAL

**Proved in Lean** (namespace `PosetSharedMiddle`), with only the standard axioms:

| Statement | Lean | Content |
|---|---|---|
| Translation of normal faces | `normalFace_add_singleton` | `normalFace (K + {p}) u = normalFace K u + {p}` |
| Translation preserves strong isomorphism | `StronglyIsomorphic.add_singleton` | Translated faces have equal `vectorSpan`s, by `vectorSpan_vadd` |
| Centering an interior point | `zero_mem_interior_add_singleton` | `p ∈ interior K` implies `0 ∈ interior (K + {-p})` |
| Translation invariance of mixed volumes, [CP22, §6.1] | `mixedVolume_add_singleton` | For polytopes and `i ≤ n`, `mixedVolume (K + {p}) (L + {q}) i = mixedVolume K L i` |
| Centered lower-half restriction | `AlexandrovFenchelMixedVolumeInnerLowerCentered` | The lower-half inequality only for strongly isomorphic polytopes with `0` in both interiors |
| Centered implies general lower half | `alexandrovFenchelMixedVolumeInnerLower_of_centered` | Translate arbitrary interior points to the origin and rewrite the three mixed volumes |
| General lower half implies centered | `AlexandrovFenchelMixedVolumeInnerLower.centered` | Immediate inclusion; together they give `alexandrovFenchelMixedVolumeInnerLower_iff_centered` |
| PR #318's headline | `headline_of_alexandrovFenchelMixedVolumeInnerLowerCentered` | `AlexandrovFenchelMixedVolumeInnerLowerCentered → Headline` |

The new hypothesis quantifies over a **strictly smaller class of geometric instances** than `AlexandrovFenchelMixedVolumeInnerLower`: it requires the origin to be interior to both polytopes, rather than merely requiring nonempty interiors. Every instance of the older hypothesis can be translated into this class, and both directions of the equivalence are kernel-checked. Thus this is a smaller explicit remainder, not a stronger source theorem or a claim that the two propositions could differ in truth. All earlier conditional routes remain available.

**Not proved:** `Headline`. The remaining hypothesis is the centered lower half of the inner-index Alexandrov–Fenchel inequality for mixed volumes of two strongly isomorphic polytopes. The mixed-volume matrices of arbitrarily many polytopes, their hyperbolicity, and the simple-to-general perturbation/limit needed by the proof in [CP22] are not formalized (§XII.11).

`Headline`, `AlexandrovFenchelMixedVolumeInnerLower`, `AlexandrovFenchelMixedVolumeInner`, `AlexandrovFenchelStronglyIsomorphicInner`, and every earlier hypothesis are unchanged. `git diff 4f82540b1..a8e4560da -- lean/MathProofs/PosetSharedMiddle/Statement.lean` is empty. `ACPP/MixedVolume.lean` changes only by eight new declarations and documentation; `Main.lean` only by the ninth, the new headline theorem, and documentation. No lakefile, toolchain, manifest or workflow file changes.

## XII.1 `master` and branch synchronization

At the start, `git fetch origin master` returned `origin/master = 07cd3e281292b9e13387a5982d4298a4bdfb8d5c`; `git merge-base --is-ancestor origin/master HEAD` succeeded, so there was nothing to merge. After the Lean and paper commit, `a8e4560da` was pushed as a fast-forward to both `brian/poset-shared-middle-budget-20261207` and `lane/math-verify-318-wip-20261210`. The report commit is pushed to both branches as well. The PR remains draft and was not merged, un-drafted or commented on.

## XII.2 Source transcription

The source is the same [CP22] PDF checked in Parts X and XI: *Introduction to the combinatorial atlas*, arXiv:2203.01533v1, 28 pages, SHA-256 `0a72f940f33f0812758568fc46361d6f7d1edb54ad43cdf1031caee4ef502921`.

- §6.1 states: "The coefficients V(K_i1, . . . , K_in) are called mixed volumes of K_i1, . . . , K_in. They are invariant under translations: V(K1 + a1, . . . , Kn + an) = V(K1, . . . , Kn) for every a1, . . . , an ∈ Rn." `mixedVolume_add_singleton` is exactly the two-body consequence at the index `i ≤ n`, with `a1 = p` and `a2 = q`. It is proved, not assumed: `mixedVolume_unique` compares the original nonnegative coefficients with the translated volume expansion.
- Theorem 6.2 is the same Alexandrov–Fenchel inequality checked in §X.2. `AlexandrovFenchelMixedVolumeInnerLowerCentered` retains only the instances of Part XI's lower-half hypothesis for which `0 ∈ interior K` and `0 ∈ interior L`. It changes neither the inequality nor the index range.
- For the converse reduction, choose `p ∈ interior K` and `q ∈ interior L`. The translated pairs are strongly isomorphic: `normalFace_add_singleton` translates each face and `vectorSpan_vadd` preserves its dimension. `zero_mem_interior_add_singleton` centers the interiors. Applying the centered hypothesis and rewriting at `i-1`, `i`, and `i+1` by `mixedVolume_add_singleton` gives the original inequality. No additional geometric hypothesis is hidden in this argument.

## XII.3 Proof architecture

The face identity is proved by extensionality. If `x ∈ K`, the dot products on `K + {p}` differ from those on `K` by the common term `u ⬝ᵥ p`, which cancels from the maximization comparison. Translation therefore translates the face itself, not merely its dimension. Writing the translated face as `p +ᵥ normalFace K u` and applying `vectorSpan_vadd` proves `StronglyIsomorphic.add_singleton`.

For interiors, `Homeomorph.addRight (-p)` maps `K` to `K + {-p}`. Its `image_interior` theorem maps `p ∈ interior K` to `0` in the interior of the translate.

For mixed volumes, `smul_add_singleton_add_smul_add_singleton` gives

```
a • (K + {p}) + b • (L + {q}) = a • K + b • L + {a • p + b • q}.
```

`volume_add_singleton` removes the final translation, so the original mixed volumes satisfy the translated pair's volume expansion. Nonnegativity and `mixedVolume_unique` identify them with `mixedVolume (K + {p}) (L + {q})` for every `i ≤ n`.

`alexandrovFenchelMixedVolumeInnerLower_of_centered` combines these facts as in §XII.2; `.centered` is the reverse inclusion using `⟨0, hK0⟩` and `⟨0, hL0⟩`. `Main` composes the forward implication with Part XI's lower-half headline route. No earlier proof is altered.

## XII.4 Fresh build and independent kernel replay

The same 59-module import closure was compiled from `a8e4560da4ff289bef260537d9b124c0c5127941` into a new empty directory, with `dirty=0` for Lean sources outside `lean/docs`. Each compile used:

```
$ systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 \
    env LEAN_PATH=<toolchain lib>:<Mathlib and dependencies>:<fresh12> \
    lean -DwarningAsError=true -R . -o <fresh12>/<module>.olean \
       -i <fresh12>/<module>.ilean <source>.lean
```

The fresh log runs from `2026-12-11T10:29:42Z` to `10:31:37Z` and records 59 oleans (SHA-256 `5604f5730d283ee03f58ba5f985d2724ab31450d2454696db47d0b7fd9d39fb4`). Every module was replayed with `leanchecker` under `MemoryMax=4G`, from `10:32:17Z` to `10:33:35Z` (log SHA-256 `f18c00551a95c53efb70e3720a752788dd8b8473f9603d3f27dccab9076cf4d0`). **B** is compile and **R** independent replay; times are seconds. Paths below abbreviate `MathProofs/PosetSharedMiddle/` except for `PosetPairShuffle`.

| Module | B exit | R exit | B wall | R wall |
|---|---:|---:|---:|---:|
| `Statement` | 0 | 0 | 4.76 | 1.44 |
| `MathProofs/PosetPairShuffle` | 0 | 0 | 6.49 | 1.47 |
| `Extension` | 0 | 0 | 1.27 | 1.28 |
| `Imposed` | 0 | 0 | 1.36 | 1.28 |
| `Chain` | 0 | 0 | 1.75 | 1.30 |
| `Binomial` | 0 | 0 | 1.31 | 1.15 |
| `SharedMiddle` | 0 | 0 | 1.26 | 1.29 |
| `MarkedPath` | 0 | 0 | 1.40 | 1.28 |
| `FirstVertex` | 0 | 0 | 1.21 | 1.25 |
| `Margin` | 0 | 0 | 0.99 | 1.04 |
| `Balance` | 0 | 0 | 1.23 | 1.27 |
| `ACPP/Expect` | 0 | 0 | 1.41 | 1.31 |
| `ACPP/Packed` | 0 | 0 | 4.69 | 1.21 |
| `ACPP/Defs` | 0 | 0 | 1.49 | 1.28 |
| `ACPP/Swap` | 0 | 0 | 1.54 | 1.37 |
| `ACPP/Component` | 0 | 0 | 1.59 | 1.38 |
| `ACPP/CaseD` | 0 | 0 | 4.09 | 1.50 |
| `ACPP/Dual` | 0 | 0 | 1.34 | 1.26 |
| `ACPP/Structure` | 0 | 0 | 1.59 | 1.35 |
| `ACPP/ChooseTriple` | 0 | 0 | 2.18 | 1.40 |
| `ACPP/Displacement` | 0 | 0 | 2.57 | 1.51 |
| `ACPP/Theorem13` | 0 | 0 | 1.44 | 1.30 |
| `ACPP/CaseA` | 0 | 0 | 1.60 | 1.31 |
| `ACPP/PackedMono` | 0 | 0 | 3.50 | 1.40 |
| `ACPP/CaseC` | 0 | 0 | 2.57 | 1.40 |
| `ACPP/CaseDIneq` | 0 | 0 | 3.94 | 2.21 |
| `ACPP/ListExt` | 0 | 0 | 0.88 | 0.91 |
| `ACPP/Fishburn` | 0 | 0 | 1.96 | 1.25 |
| `ACPP/Positions` | 0 | 0 | 1.12 | 1.07 |
| `ACPP/LinExtList` | 0 | 0 | 0.94 | 1.12 |
| `ACPP/CrossProduct` | 0 | 0 | 1.51 | 1.30 |
| `ACPP/LogConcave` | 0 | 0 | 1.13 | 1.05 |
| `ACPP/CaseBIneq` | 0 | 0 | 3.65 | 1.25 |
| `ACPP/Shift` | 0 | 0 | 1.50 | 1.41 |
| `ACPP/PairSeq` | 0 | 0 | 1.81 | 1.58 |
| `ACPP/Promotion` | 0 | 0 | 1.41 | 1.34 |
| `ACPP/Lemma23` | 0 | 0 | 1.59 | 1.42 |
| `ACPP/KSSeq` | 0 | 0 | 1.18 | 1.26 |
| `ACPP/PackingSeq` | 0 | 0 | 2.42 | 1.18 |
| `ACPP/Packing` | 0 | 0 | 1.32 | 1.29 |
| `ACPP/CaseB` | 0 | 0 | 1.82 | 1.39 |
| `ACPP/KahnLinialSeq` | 0 | 0 | 1.29 | 1.11 |
| `ACPP/KahnLinial` | 0 | 0 | 1.26 | 1.25 |
| `ACPP/AlexandrovFenchel` | 0 | 0 | 1.54 | 1.16 |
| `ACPP/ChainVolume` | 0 | 0 | 1.47 | 1.21 |
| `ACPP/OrderSlice` | 0 | 0 | 1.09 | 1.04 |
| `ACPP/SliceVolume` | 0 | 0 | 1.99 | 1.41 |
| `ACPP/Subdivision` | 0 | 0 | 1.22 | 1.13 |
| `ACPP/StronglyIsomorphic` | 0 | 0 | 1.45 | 1.24 |
| `ACPP/SlicePolytope` | 0 | 0 | 1.56 | 1.35 |
| `ACPP/KahnSaks` | 0 | 0 | 1.81 | 1.35 |
| `ACPP/PrekopaLeindler` | 0 | 0 | 1.78 | 1.21 |
| `ACPP/Cavalieri` | 0 | 0 | 1.62 | 1.18 |
| `ACPP/BrunnMinkowski` | 0 | 0 | 2.65 | 1.23 |
| `ACPP/MinkowskiQuadratic` | 0 | 0 | 2.24 | 1.30 |
| `ACPP/PolytopeFace` | 0 | 0 | 2.15 | 1.21 |
| `ACPP/Pyramid` | 0 | 0 | 1.86 | 1.27 |
| `ACPP/MixedVolume` | 0 | 0 | 2.02 | 1.40 |
| `Main` | 0 | 0 | 1.66 | 1.33 |

The largest fresh RSS was 3.74 GB and the largest replay RSS 3.31 GB. No module log has a warning or error. The nonexistent-module control exits 1 with `Could not find any oleans for: MathProofs.PosetSharedMiddle.NoSuchModule`.

## XII.5 Axiom audit

`Audit318l.lean` (Appendix AH, SHA-256 `a84eec1d7c9b944b0fe191193a91097e96161ad0f2f0957ff424b649878a848b`) prints axioms for the nine new declarations and the 190 of Part XI, checks the new theorem types, and prints the new centered definition. It ran against the fresh oleans with:

```
$ systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 \
    env LEAN_PATH=<toolchain lib>:<Mathlib and dependencies>:<fresh12> lean Audit318l.lean
```

Exit 0 (1.76 s, 3.73 GB). Full output SHA-256 `a15cf9cd39bf7d4fb9a85570f0aecc817288ad1da2156272334c19ad3c91177b`. The nine new axiom reports are:

```
'PosetSharedMiddle.normalFace_add_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.StronglyIsomorphic.add_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.zero_mem_interior_add_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.mixedVolume_add_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.AlexandrovFenchelMixedVolumeInnerLowerCentered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.AlexandrovFenchelMixedVolumeInnerLower.centered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.alexandrovFenchelMixedVolumeInnerLower_of_centered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.alexandrovFenchelMixedVolumeInnerLower_iff_centered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.headline_of_alexandrovFenchelMixedVolumeInnerLowerCentered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

All 199 reports have only `propext`, `Classical.choice` and `Quot.sound`; the other 190 are those printed in §XI.5. The new type and definition output is:

```
@normalFace_add_singleton : ∀ {ι : Type u_1} [inst : Fintype ι] (K : Set (ι → ℝ)) (u p : ι → ℝ),
  normalFace (K + {p}) u = normalFace K u + {p}
@StronglyIsomorphic.add_singleton : ∀ {ι : Type u_1} [inst : Fintype ι] {K L : Set (ι → ℝ)},
  StronglyIsomorphic K L → ∀ (p q : ι → ℝ), StronglyIsomorphic (K + {p}) (L + {q})
@zero_mem_interior_add_singleton : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {p : E},
  p ∈ interior K → 0 ∈ interior (K + {-p})
@mixedVolume_add_singleton : ∀ {n : ℕ} {K L : Set (Fin n → ℝ)},
  IsPolytope K → IsPolytope L → ∀ (p q : Fin n → ℝ), ∀ i ≤ n, mixedVolume (K + {p}) (L + {q}) i = mixedVolume K L i
AlexandrovFenchelMixedVolumeInnerLower.centered : AlexandrovFenchelMixedVolumeInnerLower →
  AlexandrovFenchelMixedVolumeInnerLowerCentered
alexandrovFenchelMixedVolumeInnerLower_of_centered : AlexandrovFenchelMixedVolumeInnerLowerCentered →
  AlexandrovFenchelMixedVolumeInnerLower
alexandrovFenchelMixedVolumeInnerLower_iff_centered : AlexandrovFenchelMixedVolumeInnerLower ↔
  AlexandrovFenchelMixedVolumeInnerLowerCentered
headline_of_alexandrovFenchelMixedVolumeInnerLowerCentered : AlexandrovFenchelMixedVolumeInnerLowerCentered → Headline
def PosetSharedMiddle.AlexandrovFenchelMixedVolumeInnerLowerCentered : Prop :=
∀ (n : ℕ),
  1 ≤ n →
    ∀ (K L : Set (Fin n → ℝ)),
      IsPolytope K →
        IsPolytope L →
          0 ∈ interior K →
            0 ∈ interior L →
              StronglyIsomorphic K L →
                ∀ (i : ℕ), 2 ≤ i → 2 * i ≤ n → mixedVolume K L (i - 1) * mixedVolume K L (i + 1) ≤ mixedVolume K L i ^ 2
```

The full inner and uncentered lower-half definitions are printed immediately before it and are unchanged from Parts X and XI.

## XII.6 Forbidden constructs and declaration names

Searches on the final sources found no `sorry`, `admit` or `native_decide`, no declaration beginning `axiom`, `unsafe`, `@[implemented_by` or `@[extern`, and no `set_option` in `ACPP/MixedVolume.lean`. The same scans cover `PosetPairShuffle.lean` as in Part XI.

The root-name check now covers 822 declarations (`names.txt` SHA-256 `27549c7ca9bb761d58daf4f053d6d01a5beade2a9a8840376851b23f88dff949`). It exits 0 (1.51 s) and prints:

```
ROOT CLASH: DependsOn Statement.lean
checked 822 names
```

The only match is the pre-existing `DependsOn`, as in every earlier tranche; none of the nine new names clashes at root.

## XII.7 Negative control

`Neg318l.lean` (Appendix AI, SHA-256 `773e644611ef95086d14168f63a0d1aa80903c68afae80608197b8d7686fc8c9`) postulates the centered lower-half hypothesis as an axiom and separately proves it with `sorry`, deriving `Headline` from each. Same command as §XII.5; exit 0 (1.27 s, 3.71 GB). Output SHA-256 `3994d24bebe60df3a9c98beec5974ce8a9e680248ee43e821f0c3dbe734520eb`:

```
Neg318l.lean:6:8: warning: declaration uses `sorry`
'neg_headline' depends on axioms: [neg_alexandrovFenchelMVInnerLowerCentered, propext, Classical.choice, Quot.sound]
'neg_headline_sorry' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_alexandrovFenchelMixedVolumeInnerLowerCentered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

The conditional proof itself has neither the custom axiom nor `sorryAx`; either insertion is visible transitively in the headline.

## XII.8 Continuous integration

The Lean and paper commit `a8e4560da` has three successful runs (the PR push, WIP-branch push and pull-request event). The PR remains draft and MERGEABLE.

| Commit | Event | Run | Conclusion | Created → build completed (UTC) |
|---|---|---|---|---|
| `a8e4560da` | push (PR branch) | [48762862941](https://github.com/derekblair/math-proofs/actions/runs/48762862941) | success | 2026-12-11 10:21:31 → 10:41:01 |
| `a8e4560da` | push (WIP branch) | [48762861763](https://github.com/derekblair/math-proofs/actions/runs/48762861763) | success | 2026-12-11 10:21:31 → 10:52:24 |
| `a8e4560da` | pull_request | [48762874905](https://github.com/derekblair/math-proofs/actions/runs/48762874905) | success | 2026-12-11 10:21:35 → 10:41:59 |

All three logs were downloaded and checked with `logcheck8.py` and `notice_check.py`. Each compiled all 59 modules, replayed none from cache, and ended `Build completed successfully (18644 jobs).` Each has no `declaration uses 'sorry'`, no `error:` and no unexpected message on a PR file. The only other PR-file messages are the two standard-axiom `info` lines of `PosetPairShuffle.lean` and the module-system notice on exactly the 31 PR modules that import Mathlib directly (`notice: 31; direct Mathlib importers: 31; equal: True`).

## XII.9 Mathlib

The pinned Mathlib is unchanged, as are the search results of §XI.9: no mixed volumes, Alexandrov–Fenchel inequality, strong-isomorphism/normal-fan implementation or Prékopa–Leindler inequality. The new translation theorem is proved from the local mixed-volume definition and uniqueness, not obtained by hiding the remaining inequality behind a library axiom.

## XII.10 Paper and `CONTENTS.md`

Section 18 now includes translation invariance, the centered lower-half definition, the equivalence proof and the precise remaining centered gap. The abstract, results list, "What Lean proves", the Lean table and the limitations all say that the margin is conditional on this centered lower half. `CONTENTS.md` names `mixedVolume_add_singleton`, `AlexandrovFenchelMixedVolumeInnerLowerCentered`, the centering equivalence and the new conditional headline. All earlier conditional forms are retained.

Built offline with Tectonic 0.17.0:

```
$ SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --untrusted --keep-logs paper.tex
```

Exit 0, 34 pages (unchanged). Early revisions had underfull or overfull lines around the new long Lean names; splitting the centered-equivalence proof into two paragraphs and removing duplicate inline names eliminated every warning. The final output has no `LaTeX Warning`, underfull or overfull box. A second build in a separate directory produced a byte-identical PDF (`cmp -s` exit 0). `paper.tex` SHA-256 `f7bf38b46f71b9ba37ebd39eeb290639fe5870fa2ab12327f4da8f52c66fb519`; `paper.pdf` SHA-256 `d00de522f1a39ed43c823577dff07364d13d0f4135c088712d1394d2be290987`.

Pages 1, 3, 4, 27, 28 and 32 were rendered and read. Translation invariance and the centered definition are on p. 27, the centering proof and limitations on p. 28, and the final Lean table on p. 32. No text runs into the margins. The abstract explicitly says that no formal proof of the bound is claimed.

`paper_names.py` generated 245 checks (`Paper318l.lean`, SHA-256 `1c92d931312087e9d7e97659cb79a5b1672e3ac00995639c8efe6fc1961b66e5`). Against the fresh oleans, exit 0 (1.59 s, 3.72 GB): 243 names report only `propext`, `Classical.choice` and `Quot.sound`, while `Imposed` and `F_four` report no axioms. Output SHA-256 `99023cb35d9be495d8ada5392fd366bcfe5965ee0531ecf4b6b4156bbf9eb7c3`.

## XII.11 The exact remaining gap

The sufficient hypothesis is now `AlexandrovFenchelMixedVolumeInnerLowerCentered`: for every `n ≥ 1`, all strongly isomorphic polytopes `K,L ⊆ ℝⁿ` with `0 ∈ interior K` and `0 ∈ interior L`, and every `2 ≤ i` with `2i ≤ n`,

```
mixedVolume K L (i-1) * mixedVolume K L (i+1) ≤ mixedVolume K L i ^ 2.
```

This is a strict restriction of Part XI's `AlexandrovFenchelMixedVolumeInnerLower`, which quantifies over all such polytopes with nonempty interiors. Lean proves both implications, by translating arbitrary interior points to the origin and using translation invariance of mixed volumes, normal-face dimensions and strong isomorphism. It also retains Part XI's recovery of upper indices by `mixedVolume_symm`. Thus no inner-index assertion is lost, while the remaining geometric instances are explicitly fewer.

No further Alexandrov–Fenchel case is proved in this tranche. The remaining work is still the higher-dimensional theory: mixed volumes of `m` polytopes and the facet formula, the hyperbolicity of mixed-volume matrices for simple strongly isomorphic polytopes [CP22, Thm 6.15], and the perturbation and limit to general polytopes whose details [CP22] omits. Planar Brunn–Minkowski, Minkowski's quadratic inequality, the two-body Minkowski theorem, symmetry/index reflection and now translation/centering are proved; they do not supply that induction or perturbation. The verdict is therefore PARTIAL, with a strictly smaller explicit hypothesis rather than an unconditional headline.

## XII.12 Files changed by this lane

- `lean/MathProofs/PosetSharedMiddle/ACPP/MixedVolume.lean`: translated normal faces and strong isomorphism, centered interiors, translation-invariant mixed volumes, the centered hypothesis, both implications and their equivalence.
- `lean/MathProofs/PosetSharedMiddle/Main.lean`: `headline_of_alexandrovFenchelMixedVolumeInnerLowerCentered` and updated documentation.
- `lean/docs/poset-shared-middle-budget.md`, `preprints/poset-shared-middle-budget/paper.tex` and `paper.pdf`, and `CONTENTS.md`.
- `VERIFY-318.md`: this Part XII, its verdict-history row and the Part XI supersession note.

The scratch scripts are the tranche-12 versions of those of Part XI, with fresh output and log paths. The module list and all underlying checks are unchanged.

## Appendix AH: `Audit318l.lean` (SHA-256 `a84eec1d7c9b944b0fe191193a91097e96161ad0f2f0957ff424b649878a848b`)

`Audit318l.lean` is `Audit318k.lean` (Appendix AF) with exactly the following additions. Immediately after `#check @headline_of_alexandrovFenchelMixedVolumeInnerLower`, insert:

```lean
#print axioms normalFace_add_singleton
#print axioms StronglyIsomorphic.add_singleton
#print axioms zero_mem_interior_add_singleton
#print axioms mixedVolume_add_singleton
#print axioms AlexandrovFenchelMixedVolumeInnerLowerCentered
#print axioms AlexandrovFenchelMixedVolumeInnerLower.centered
#print axioms alexandrovFenchelMixedVolumeInnerLower_of_centered
#print axioms alexandrovFenchelMixedVolumeInnerLower_iff_centered
#print axioms headline_of_alexandrovFenchelMixedVolumeInnerLowerCentered
#check @normalFace_add_singleton
#check @StronglyIsomorphic.add_singleton
#check @zero_mem_interior_add_singleton
#check @mixedVolume_add_singleton
#check @AlexandrovFenchelMixedVolumeInnerLower.centered
#check @alexandrovFenchelMixedVolumeInnerLower_of_centered
#check @alexandrovFenchelMixedVolumeInnerLower_iff_centered
#check @headline_of_alexandrovFenchelMixedVolumeInnerLowerCentered
```

Immediately after `#print AlexandrovFenchelMixedVolumeInnerLower`, insert:

```lean
#print AlexandrovFenchelMixedVolumeInnerLowerCentered
```

The resulting 293-line file has the SHA-256 in the heading and produces the output of §XII.5. This explicit delta avoids duplicating the 275 lines of Appendix AF while making the driver exactly reproducible.

## Appendix AI: `Neg318l.lean` (SHA-256 `773e644611ef95086d14168f63a0d1aa80903c68afae80608197b8d7686fc8c9`)

```lean
import MathProofs.PosetSharedMiddle.Main
open PosetSharedMiddle
axiom neg_alexandrovFenchelMVInnerLowerCentered : AlexandrovFenchelMixedVolumeInnerLowerCentered
theorem neg_headline : Headline :=
  headline_of_alexandrovFenchelMixedVolumeInnerLowerCentered neg_alexandrovFenchelMVInnerLowerCentered
theorem neg_sorryAlexandrovFenchelMVInnerLowerCentered : AlexandrovFenchelMixedVolumeInnerLowerCentered := sorry
theorem neg_headline_sorry : Headline :=
  headline_of_alexandrovFenchelMixedVolumeInnerLowerCentered neg_sorryAlexandrovFenchelMVInnerLowerCentered
#print axioms neg_headline
#print axioms neg_headline_sorry
#print axioms headline_of_alexandrovFenchelMixedVolumeInnerLowerCentered
```

# Part XIII: formalization lane `math-formalize13-318` (nibbles), 2026-12-11

- **Brief.** Tranche 13, after Part XII's PARTIAL verdict. Merge current `master` if it has moved, union-resolve and push, the WIP branch included; discharge `AlexandrovFenchelMixedVolumeInnerLowerCentered` by the largest faithful increment, checking the transcription verbatim against its source; if that is infeasible in the tranche, prove the largest increment and restate the gap as a strictly smaller explicit hypothesis, without weakening `Headline` or any earlier hypothesis; make the paper claim exactly what Lean proves and add the `CONTENTS.md` entry; append this Part with the verdict, the commands, their exit codes and the axiom output. Push WIP commits often. Merge nothing.
- **Resume note.** The lane that began this tranche reached its five-hour limit at the tranche start. It had committed nothing: `HEAD` was still `8dbe8d2a6`, and the worktree was clean. It left in its scratch directory an unchecked draft of what became the scaling lemmas and the restriction of the gap to volume one (§XIII.3).
- **Start.** PR #318 at `8dbe8d2a6` (Part XII's report commit), draft, MERGEABLE, with three successful CI runs (48767945045, 48767944518, 48767950209). The paper had 34 pages (SHA-256 `d00de522f1a39ed43c823577dff07364d13d0f4135c088712d1394d2be290987`). The worktree was clean on `lane/math-verify-318-wip-20261210`. `origin/master` was `07cd3e281`, already an ancestor (§XIII.1).
- **Lane commits.**
  - `636831211`: adds `ACPP/Hyperbolic.lean` (895 lines, 47 declarations): hyperbolic matrices with the three equivalent conditions of [CP22, Lem 3.5] and [SvH19, Lem 2.9], the induction step of [CP22, Thm 3.4] for a vertex whose out-neighbors are sinks, and the two facts that [CP22] takes from the Perron–Frobenius theorem; `Main.lean` imports it.
  - `d07a9aa1f`: proves homogeneity of mixed volumes and the normalization to volume one, states `AlexandrovFenchelMixedVolumeInnerLowerUnitVolume`, proves it equivalent to `AlexandrovFenchelMixedVolumeInnerLowerCentered`, and adds `headline_of_alexandrovFenchelMixedVolumeInnerLowerUnitVolume`.
  - `285bb452c`: adds the check `isHyperbolic_onesTwo`. The Lean sources are final as of this commit.
  - `2546981be`: module documentation, `lean/docs/poset-shared-middle-budget.md`, the paper and its PDF (39 pages), and `CONTENTS.md`. No Lean source changes.
  - A last commit adds this Part XIII and its CI evidence, with no Lean or paper change.
- **Toolchain.** Unchanged: Lean 4.35.0 (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` as pinned in `lean/lake-manifest.json`, and Tectonic 0.17.0 with its offline bundle cache. Nothing was installed. This lane ran in a sandbox in which `/tmp` itself is not writable; its scratch directory is `/tmp/fh-math-run-lvr3un5x/mf13`, written `$S` below. The Mathlib sources were read from a tarball of the pinned commit fetched from GitHub into `$S` (24,000,184 bytes; §XIII.9); only the oleans of the earlier lanes' package directory were compiled against. Builds and replays ran one at a time under the stated memory limits: each began only when no `lean`, `lake` or `leanchecker` process was running, and waited for the shared #140 lane to finish. Free disk stayed at 457 GB, above the 100 GB floor.

## Verdict: PARTIAL

**Proved in Lean** (namespace `PosetSharedMiddle`), with only the standard axioms:

| Statement | Lean | Content |
|---|---|---|
| Scaling | `IsPolytope.smul`, `zero_mem_interior_smul`, `StronglyIsomorphic.smul` | A multiple of a polytope is a polytope; `0 ∈ interior (r • K)` for `r ≠ 0`; `r • K` and `s • L` are strongly isomorphic when `K, L` are |
| Homogeneity of mixed volumes | `mixedVolume_smul` | For polytopes, `r, s > 0` and `i ≤ n`, `mixedVolume (r • K) (s • L) i = r ^ (n - i) * s ^ i * mixedVolume K L i` |
| Normalization to volume one | `exists_unitVolume_smul` | For `n ≥ 1` and a polytope `K ∋ 0` interior, some `r > 0` has `volume (r • K) = 1` and `0 ∈ interior (r • K)` |
| Lower-half restriction to volume one | `AlexandrovFenchelMixedVolumeInnerLowerUnitVolume` | The centered lower-half inequality only for strongly isomorphic polytopes of volume one |
| Volume one implies centered | `alexandrovFenchelMixedVolumeInnerLowerCentered_of_unitVolume` | Scale each polytope to volume one and rewrite the three mixed volumes |
| Centered implies volume one | `AlexandrovFenchelMixedVolumeInnerLowerCentered.unitVolume` | Immediate inclusion; together they give `alexandrovFenchelMixedVolumeInnerLowerCentered_iff_unitVolume` |
| PR #318's headline | `headline_of_alexandrovFenchelMixedVolumeInnerLowerUnitVolume` | `AlexandrovFenchelMixedVolumeInnerLowerUnitVolume → Headline` |
| Hyperbolic matrices | `IsHyperbolic` | `⟨v, Mw⟩² ≥ ⟨v, Mv⟩ ⟨w, Mw⟩` whenever `⟨w, Mw⟩ > 0`, for `⟨v, w⟩_M = v ⬝ᵥ (M *ᵥ w)` (`bform`) [CP22, (Hyp)] |
| The three equivalent conditions | `isHyperbolic_iff_complement`, `isHyperbolic_iff_eigenvectors_parallel` | For a symmetric `M`: hyperbolic ⟺ negative semidefinite in the complement of some `g` [CP22, (NDC)] ⟺ any two nonzero eigenvectors with positive eigenvalues are parallel [CP22, (OPE)] |
| The inequality (3.3) of [CP22] | `bochner_of_inh_pull` | From the inheritance and pullback properties with hyperbolic lower matrices |
| The induction step of [CP22, Thm 3.4] | `isHyperbolic_of_localGlobal`, `isHyperbolic_of_inh_pull` | A symmetric `M` with `h > 0`, `Mh > 0` is hyperbolic if (3.3) holds and the normalized matrix `N` has no eigenvalue above `1` and its eigenvectors for `1` are multiples of `h` |
| The Perron–Frobenius facts | `eigenvalue_le_one_of_irreducible`, `eq_smul_of_eigenvalue_one` | These two properties of `N`, when some shift `c • 1 + N` is nonnegative and irreducible |
| Step with the Perron–Frobenius facts | `isHyperbolic_of_inh_pull_irreducible` | The induction step with the irreducibility of a shift of `N` in place of its two eigenvalue hypotheses |
| Preservation and checks | `IsHyperbolic.pullback`, `isHyperbolic_of_nonpos`, `isHyperbolic_onesTwo` | Hyperbolicity is preserved by `B ↦ TᵀBT`; a matrix with `⟨v, Mv⟩ ≤ 0` is hyperbolic; the hypotheses of the step can be met at once |

The new sufficient hypothesis quantifies over a **strictly smaller class of geometric instances** than `AlexandrovFenchelMixedVolumeInnerLowerCentered`: besides the origin in both interiors, it requires both polytopes to have volume one. Every instance of the older hypothesis is reduced to it by scaling, and both implications are kernel-checked. So this is a smaller explicit remainder, not a stronger source theorem and not a claim that the two propositions could differ in truth. All earlier conditional routes remain available.

`ACPP/Hyperbolic.lean` is the increment toward discharging the hypothesis that needs no mixed volumes: the algebraic engine of the proof of [CP22, Thm 6.2], in the form in which [CP22, Thm 3.4] and its lemma state it, with the two Perron–Frobenius facts that proof cites. It is **not** connected to mixed volumes. None of its theorems is used on any route to `Headline`, and it yields no new case of the Alexandrov–Fenchel inequality: the mixed volume matrix of [CP22, §6.3], on which the engine runs, is not formalized (§XIII.11).

**Not proved:** `Headline`. The remaining hypothesis is the centered lower half of the inner-index Alexandrov–Fenchel inequality for the mixed volumes of two strongly isomorphic polytopes of volume one.

`Headline`, `AlexandrovFenchelMixedVolumeInnerLowerCentered`, `AlexandrovFenchelMixedVolumeInnerLower`, `AlexandrovFenchelMixedVolumeInner`, `AlexandrovFenchelStronglyIsomorphicInner`, and every earlier hypothesis are unchanged. `git diff 8dbe8d2a6..2546981be -- lean/MathProofs/PosetSharedMiddle/Statement.lean` is empty. `ACPP/MixedVolume.lean` changes only by documentation and nine new declarations, `Main.lean` only by an import, documentation and the new headline theorem. No lakefile, toolchain, manifest or workflow file changes.

## XIII.1 `master` and branch synchronization

At the start, `git fetch origin` left `origin/master = 07cd3e281292b9e13387a5982d4298a4bdfb8d5c`, and `git merge-base HEAD origin/master` returned that same hash, so current `master` was already an ancestor and there was nothing to merge. The commits above were pushed as they were made to `lane/math-verify-318-wip-20261210`. After the Lean and paper commit, `2546981be` was pushed as a fast-forward to `brian/poset-shared-middle-budget-20261207` (`8dbe8d2a6..2546981be`). The report commit is pushed to both branches. The PR remains draft and was not merged, un-drafted or commented on.

## XIII.2 Source transcription

The sources are the PDFs of Parts VII and XII, read on their `pdftotext -layout` text: [CP22] S. H. Chan and I. Pak, *Introduction to the combinatorial atlas*, arXiv:2203.01533v1 (SHA-256 `0a72f940f33f0812758568fc46361d6f7d1edb54ad43cdf1031caee4ef502921`), and [SvH19] Y. Shenfeld and R. van Handel, *Mixed volumes and the Bochner method*, arXiv:1811.08710v4 (SHA-256 `26771ca4dc3a15e7ea2dd7f43d9770998e7450507cc65d37f9985d2c1bfcb781`).

- **Homogeneity and the normalization.** [CP22, §6.1] states, of the mixed volumes: "They are invariant under translations: V(K1 + a1, . . . , Kn + an) = V(K1, . . . , Kn) for every a1, . . . , an ∈ Rn." and "Note also that V(K, . . . , K) = Voln (K) for every convex body K ⊂ Rn , and that V(·) is multilinear : V(λK + λ0 K0 , K2 , . . . , Kn ) = λ V(K, K2 , . . . , Kn ) + λ0 V(K0 , K2 , . . . , Kn ) for every λ, λ0 > 0." With `K′ = {0}`, whose term vanishes by that translation invariance, this gives `V(rK, K₂, …, Kₙ) = r V(K, K₂, …, Kₙ)`, and in each argument it gives `mixedVolume_smul` the form `V(rK[n - i], sL[i]) = r^{n-i} s^i V(K[n - i], L[i])`. [CP22] does not single it out. In Lean it is read off the volume expansion of the scaled pair, as Part XII read off translation invariance: `a • (r • K) + b • (s • L) = (ar) • K + (bs) • L`, and `mixedVolume_unique` identifies the nonnegative coefficients. `exists_unitVolume_smul` and the restriction `AlexandrovFenchelMixedVolumeInnerLowerUnitVolume` to polytopes of volume one are not in any source: they are a normalization of this formalization, which removes the freedom of scaling the two polytopes. The Lean statement `alexandrovFenchelMixedVolumeInnerLowerCentered_iff_unitVolume` is what makes the normalization legitimate, and both its implications are proved.
- **Hyperbolic matrices.** [CP22, §3.2] defines: "(Hyp) ⟨v, Mw⟩² ≥ ⟨v, Mv⟩⟨w, Mw⟩ for every v, w ∈ Rd , such that ⟨w, Mw⟩ > 0." `IsHyperbolic M` is this, with `⟨v, w⟩_M` the dot product `v ⬝ᵥ (M *ᵥ w)` (`bform`), for rows and columns indexed by any finite type. It does not assume that `M` is symmetric; the equivalences below do.
- **The three conditions.** [CP22, §3.3]: "A symmetric matrix M satisfies (NDC) if (NDC) There exists g ∈ Rd s.t. ∀ v ∈ Rd , ⟨v, Mg⟩ = 0 =⇒ ⟨v, Mv⟩ ≤ 0." and "A symmetric matrix M satisfies (OPE) if (OPE) M has at most one positive eigenvalue (counting multiplicity)." and "**Lemma 3.5.** Let M be a self-adjoint operator on Rd for an inner product ⟨·, ·⟩. Then: M satisfies (Hyp) ⇐⇒ M satisfies (NDC) ⇐⇒ M satisfies (OPE)." [SvH19, Lemma 2.9]: "Let A be a symmetric matrix. Then the following conditions are equivalent: 1. ⟨x, Ay⟩² ≥ ⟨x, Ax⟩⟨y, Ay⟩ for all x, y such that ⟨y, Ay⟩ ≥ 0. 2. There exists a vector w such that ⟨x, Ax⟩ ≤ 0 for all x such that ⟨x, Aw⟩ = 0. 3. The positive eigenspace of A has dimension at most one."

  In Lean, `isHyperbolic_iff_complement` is (Hyp) ⟺ (NDC), and `isHyperbolic_iff_eigenvectors_parallel` is (Hyp) ⟺ "any two nonzero eigenvectors `v, w` of `M` with eigenvalues `μ, ν > 0` satisfy `v = c • w`". For a real symmetric matrix this is (OPE): the positive eigenspace has dimension at most one exactly when no two such eigenvectors are independent. Lean states and proves the eigenvector form, not the count of eigenvalues with multiplicity. [SvH19] write `⟨y, Ay⟩ ≥ 0` where [CP22] write `> 0`; for `⟨y, Ay⟩ = 0` the inequality reads `⟨x, Ay⟩² ≥ 0` and holds anyway, so the two are the same, and Lean uses `0 < bform M w w`. [CP22, Lemma 3.5] is stated for a self-adjoint operator for an inner product; the Lean statements are for symmetric matrices with the dot product, and the only other inner product of the proof of [CP22, Thm 3.4] is handled by a conjugation (below).
- **The induction step.** [CP22, §3.2]: "we say that atlas A satisfies inheritance property if for every non-sink vertex v ∈ Ω+ , we have: (Inh) (Mv)i = ⟨T⟨i⟩ v, M⟨i⟩ T⟨i⟩ h⟩ for every i ∈ supp(M) and v ∈ Rd", "we say that atlas A satisfies pullback equality property if for every non-sink vertex v ∈ Ω+ , we have: (PullEq) ∑_{i ∈ supp(M)} h_i ⟨T⟨i⟩ v, M⟨i⟩ T⟨i⟩ v⟩ = ⟨v, Mv⟩ for every v ∈ Rd ." [CP22, §3.4]: "**Theorem 3.4** (local–global principle, see [CP21, Thm 5.2]). Let A be a combinatorial atlas that satisfies properties (Inh) and (Pull), and let v ∈ Ω+ be a non-sink regular vertex of Γ. Suppose every out-neighbor of v is hyperbolic. Then v is also hyperbolic." Its proof: "Let D := (Dij ) be the d × d diagonal matrix given by Dii := (Mh)i / hi for every 1 ≤ i ≤ d." "Define a new inner product ⟨·, ·⟩D on Rd by ⟨v, w⟩D := ⟨v, Dw⟩. Let N := D−1 M." "A direct calculation shows that h is an eigenvector of N for eigenvalue λ = 1. Since M is an irreducible matrix and h is a strictly positive vector, it then follows from the Perron–Frobenius theorem that λ = 1 is the largest real eigenvalue of N, and that it has multiplicity one." Then, for a vertex whose out-neighbors are hyperbolic, "(3.1) (Mv)i² = ⟨T⟨i⟩ v, M⟨i⟩ T⟨i⟩ h⟩²", "(3.2) (Mv)i² ≥ ⟨T⟨i⟩ v, M⟨i⟩ T⟨i⟩ v⟩ ⟨T⟨i⟩ h, M⟨i⟩ T⟨i⟩ h⟩", "Here (Hyp) can be applied since ⟨T⟨i⟩ h, M⟨i⟩ T⟨i⟩ h⟩ = (Mh)i > 0.", "(3.3) ⟨Nv, Nv⟩D ≥ ∑_i h_i ⟨T⟨i⟩ v, M⟨i⟩ T⟨i⟩ v⟩ ≥(Pull) ⟨v, Mv⟩ = ⟨v, Nv⟩D", "Now, let λ be an arbitrary eigenvalue of N, and let g be an eigenvector of λ. We have: λ² ⟨g, g⟩D = ⟨Ng, Ng⟩D ≥(3.3) ⟨g, Ng⟩D = λ ⟨g, g⟩D . This implies that λ ≥ 1 or λ ≤ 0. Since λ = 1 is the largest eigenvalue of N and is simple, we obtain the result.", and finally "Applying Lemma 3.5 to the matrix N and the inner product ⟨·, ·⟩D , we have: ⟨v, Nw⟩²_D ≥ ⟨v, Nv⟩D ⟨w, Nw⟩D for every v, w ∈ Rd , such that ⟨w, Mw⟩ > 0."

  The atlas of [CP22, §6.4] has one source vertex whose out-neighbors are all sinks, so the theorem is used one level at a time. `isHyperbolic_of_inh_pull` is that one-level step. Its hypotheses are, for a symmetric `M`, a vector `h` with `h i > 0` and `(M *ᵥ h) i > 0`, and matrices `B i` for each index `i`: `IsHyperbolic (B i)`, `(M *ᵥ v) i = bform (B i) v h` and `bform M v v ≤ ∑ i, h i * bform (B i) v v`. With `B i = T i ᵀ * M i * T i` these are (Inh) and (Pull), since `bform (T i ᵀ * M i * T i) v w = bform (M i) (T i *ᵥ v) (T i *ᵥ w)` (`bform_pullback`) and `IsHyperbolic (M i)` implies `IsHyperbolic (B i)` (`IsHyperbolic.pullback`). `IsHyperbolic` concerns the form only, so the symmetry of the `B i` is not assumed. The pullback enters only through the inequality (3.3): `bochner_of_inh_pull` derives `bform M v v ≤ ∑ i, h i / (M *ᵥ h) i * (M *ᵥ v) i ^ 2` from (Inh), (Pull) and the hyperbolicity of the `B i`, and `isHyperbolic_of_localGlobal` draws the conclusion from (3.3) and the two eigenvalue hypotheses for `normalized M h`, the matrix `N` above (`normalized_mulVec_self` is "h is an eigenvector of N for eigenvalue λ = 1"). The index set is any finite type, not `[d]`, and the step is not tied to an atlas: the inheritance and pullback properties are its hypotheses.
- **The Perron–Frobenius facts.** [CP22] invokes the Perron–Frobenius theorem for two conclusions, printed above: "λ = 1 is the largest real eigenvalue of N", and "it has multiplicity one". Mathlib at the pinned commit has no Perron–Frobenius theorem (§XIII.9). For the matrices of [CP22, §6.3], which are "a symmetric matrix with nonnegative nondiagonal entries" whose "associated matrix M = M_v in the atlas A is irreducible" [CP22, Lem 6.12], the two conclusions are proved for what they are used for: `eigenvalue_le_one_of_irreducible` says that every real eigenvalue of `N` is at most `1`, and `eq_smul_of_eigenvalue_one` that every eigenvector of `N` for the eigenvalue `1` is a multiple of `h`. Both assume `N *ᵥ h = h` and `h > 0`, and that for some `c` the shift `c • 1 + N` is entrywise nonnegative and irreducible (Mathlib's `Matrix.IsIrreducible`), which holds when `N` has nonnegative off-diagonal entries and its facet graph is connected. They do not reprove the Perron–Frobenius theorem: the existence of the positive eigenvector is a hypothesis here, not a conclusion. "Multiplicity one" is proved in the form in which (3.3) uses it: the eigenspace of the eigenvalue `1` is `ℝ h`. `isHyperbolic_of_inh_pull_irreducible` is the induction step with these two theorems in place of the eigenvalue hypotheses.
- **What is not transcribed.** Everything else of [CP22, §§6.2–6.5]: the a-type, the support vectors, [CP22, Lemmas 6.3–6.11, 6.13–6.18] and Theorem 6.15. [Sch14], which [CP22] follows, was not consulted.

## XIII.3 Proof architecture

The new modules are in `lean/MathProofs/PosetSharedMiddle/ACPP/`; the module table is in `lean/docs/poset-shared-middle-budget.md`.

- **The draft of the earlier lane.** Before anything was written, the draft `Api.lean` left by the lane that ran out of time (6,101 bytes) was compiled with `lean -DwarningAsError=true` against the oleans of Part XII: exit 0, 1.54 s, 3,177,104 KB. Its five lemmas, its statement of the unit-volume hypothesis and its two implications are eight of the nine new declarations of `MixedVolume.lean` listed in the table above, with other names and without documentation; their statements are unchanged. They were adapted: each has a docstring with its source, and `exists_unitVolume_smul` keeps the hypothesis `1 ≤ n` of the draft, which its proof needs for `α ^ n = vol(K)` with `α = vol(K) ^ (n : ℝ)⁻¹`. The equivalence `alexandrovFenchelMixedVolumeInnerLowerCentered_iff_unitVolume` is new; it composes the draft's two implications.
- **Scaling** (`MixedVolume.lean`). `IsPolytope.smul` writes `r • K` as `r • K + 1 • {0}`, a Minkowski combination of polytopes. `normalFace_smul_add_smul` with `{0}` gives `normalFace (r • K) u = r • normalFace K u`, and `vectorSpan_smul_add_smul` that scaling does not change the `vectorSpan` of a nonempty set; this is `StronglyIsomorphic.smul`. `mixedVolume_smul` applies `mixedVolume_unique` to the scaled pair. `exists_unitVolume_smul` uses `volume_smul_fin` and `Real.rpow_inv_natCast_pow`. `alexandrovFenchelMixedVolumeInnerLowerCentered_of_unitVolume` scales `K` and `L`, applies the unit-volume hypothesis at `i`, and rewrites by `mixedVolume_smul`; the factor on the left, `r ^ (n - i + 1) * s ^ (i - 1) * r ^ (n - i - 1) * s ^ (i + 1)`, is the square of `r ^ (n - i) * s ^ i`, because `(n - i + 1) + (n - i - 1) = 2 * (n - i)` and `(i - 1) + (i + 1) = 2 * i`, and is divided off as a positive number (`le_of_mul_le_mul_left`).
- **`Hyperbolic.lean`: the three conditions.** `isHyperbolic_of_complement` is the computation of [CP22, Lemma 3.5]: with `z = v - a • w`, `a = bform M v g / bform M w g`, `bform M z g = 0`, so `bform M z z ≤ 0`, and `bform M v w ^ 2 ≥ bform M w w * bform M v v` follows by `nlinarith` from `(bform M v w - a * bform M w w) ^ 2 ≥ 0`. `IsHyperbolic.eigenvectors_parallel` is the argument of [SvH19, Lemma 2.9] (1 ⇒ 3): the inequality for `(v, w)` forces `bform M v w ≠ 0`, hence `μ = ν`; if `v` were not a multiple of `w`, its component `u` orthogonal to `w` would be an eigenvector for `μ` with `bform M u w = 0`, and the inequality for `(u, w)` would be `0 ≥ μ ν ‖u‖² ‖w‖²`. `complement_of_eigenvectors_parallel` is (3 ⇒ 2) through the spectral theorem.
- **The spectral theorem as used.** `rayleigh_identity`: for a real symmetric `S`, `w ⬝ᵥ (S *ᵥ w) = ∑ i, hS.eigenvalues i * ((hS.eigenvectorBasis i).ofLp ⬝ᵥ w) ^ 2`, with Mathlib's `Matrix.IsHermitian.eigenvalues` and `eigenvectorBasis`. Its proof expands `w` in the eigenvector basis, which is orthonormal for the dot product because the eigenvector unitary is a unitary matrix (`symmetric_eigvec_orthonormal`); `mulVec_eq_sum_smul` writes `M *ᵥ y` as a sum of scaled columns. The eigenvectors are nonzero (`symmetric_eigvec_ne_zero`). This is all of the spectral theory that the module uses; no Rayleigh quotient, eigenvalue ordering or multiplicity is invoked.
- **The induction step.** `isHyperbolic_of_localGlobal` conjugates `M` by the diagonal map `E v = (δ_i v_i)`, `δ_i = √((Mh)_i / h_i)`: `S i j = M i j / (δ i * δ j)` is symmetric, `bform S (E v) (E w) = bform M v w`, and `S *ᵥ E v = E (N *ᵥ v)` since `(Mh)_i = δ_i² h_i`. So (3.3) reads `bform S x x ≤ (S *ᵥ x) ⬝ᵥ (S *ᵥ x)`, the two eigenvalue hypotheses of `N` carry over to `S`, and `E h` is an eigenvector of `S` for `1`. `nonpos_of_orthogonal` is the claim in the proof of [CP22, Thm 3.4]: for each eigenvector `e i` of `S`, `λ i = bform S (e i) (e i) ≤ λ i ^ 2` and `λ i ≤ 1`, so `λ i ≤ 0` or `λ i = 1`; in the second case `e i` is a multiple of `g`, so `(e i) ⬝ᵥ x = 0` for `x ⬝ᵥ g = 0`; hence `bform S x x ≤ 0` for such `x`. Taking `g = E h` and `x = E v` with `bform M v h = 0`, which is `(E v) ⬝ᵥ (E h) = ∑ i, (Mh)_i v_i = 0`, gives the complement condition for `M` with `g = h`, and `isHyperbolic_of_complement` ends the proof. This is where [CP22] uses the inner product `⟨·, ·⟩_D`; the conjugation by `δ` replaces it, so that the spectral theorem is needed for the dot product only.
- **The Perron–Frobenius facts.** For `P = c • 1 + N`, `P *ᵥ h = (c + 1) • h` and `P *ᵥ v = (c + μ) • v` if `N *ᵥ v = μ • v` (`shift_mulVec`). `eigenvalue_le_one_of_irreducible` takes an index `i₁` at which `|v i| / h i` is largest (`Finset.exists_max_image`); then `|v j| ≤ (|v i₁| / h i₁) * h j`, and `|c + μ| * |v i₁| = |(P *ᵥ v) i₁| ≤ ∑ j, P i₁ j * |v j| ≤ (|v i₁| / h i₁) * (P *ᵥ h) i₁ = (c + 1) * |v i₁|`. `eq_smul_of_eigenvalue_one` argues by contradiction: if `w` is an eigenvector for `1` that is not a multiple of `h`, one of `w`, `-w` has a negative coordinate; with `t` the least `h i / |w i|` over those coordinates, `z = h + t • w` is nonnegative, nonzero, has a zero coordinate and is an eigenvector. `false_of_nonneg_eigenvector_zero_coord` excludes such a vector for a nonnegative irreducible `P`: `Matrix.isIrreducible_iff_exists_pow_pos` gives `k` with `(P ^ k) i₁ i₂ > 0` between a zero coordinate `i₁` and a positive one `i₂`, and `(P ^ k *ᵥ z) i₁ ≥ (P ^ k) i₁ i₂ * z i₂ > 0`, while `P ^ k *ᵥ z = ρ ^ k • z`, for the eigenvalue `ρ` of `z`, vanishes at `i₁`.
- **The check.** `isHyperbolic_onesTwo` applies `isHyperbolic_of_inh_pull_irreducible` to the all-ones `2 × 2` matrix `J`, with `h = (1, 1)`, both `B i = J / 2` and `c = 1`: the inheritance property is an identity, the pullback property an equality, each `B i` is hyperbolic by a ring identity, and `1 • 1 + normalized J h` has all its entries positive. So the hypotheses of the step are simultaneously satisfiable.

`Main.lean` composes `alexandrovFenchelMixedVolumeInnerLowerCentered_of_unitVolume` with Part XII's route. No earlier proof is altered.

## XIII.4 Fresh build and independent kernel replay

The 60-module import closure was compiled from `2546981beb71e9b38ea8d123c9ed59a4b99a3f03` into a new empty directory, with `dirty=0` for Lean sources outside `lean/docs`. Each compile used:

```
$ systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 \
    env LEAN_PATH=<toolchain lib>:<Mathlib and dependencies>:<fresh13> \
    lean -DwarningAsError=true -R . -o <fresh13>/<module>.olean \
       -i <fresh13>/<module>.ilean <source>.lean
```

The fresh log runs from `2026-12-11T14:03:24Z` to `2026-12-11T14:06:23Z` and records 60 oleans (SHA-256 `8ba510a806adcb025af1a274e7b390e5a1362bbc465bb087806ffe3114881ee3`). Every module was replayed with `leanchecker` under `MemoryMax=4G`, from `2026-12-11T14:07:03Z` to `2026-12-11T14:11:14Z` (log SHA-256 `3f5581a9a92dbdf74218942d126ed2451f1f5ecc91ce0bd573cdeb482f48dd44`). **B** is compile and **R** independent replay; times are seconds. Paths below abbreviate `MathProofs/PosetSharedMiddle/` except for `PosetPairShuffle`.

| Module | B exit | R exit | B wall | R wall |
|---|---:|---:|---:|---:|
| `Statement` | 0 | 0 | 5.10 | 1.78 |
| `PosetPairShuffle` | 0 | 0 | 14.88 | 1.48 |
| `Extension` | 0 | 0 | 7.16 | 1.30 |
| `Imposed` | 0 | 0 | 6.15 | 1.29 |
| `Chain` | 0 | 0 | 8.27 | 1.33 |
| `Binomial` | 0 | 0 | 5.06 | 1.17 |
| `SharedMiddle` | 0 | 0 | 6.57 | 1.33 |
| `MarkedPath` | 0 | 0 | 5.70 | 1.32 |
| `FirstVertex` | 0 | 0 | 5.88 | 1.30 |
| `Margin` | 0 | 0 | 5.17 | 1.05 |
| `Balance` | 0 | 0 | 4.48 | 1.28 |
| `ACPP/Expect` | 0 | 0 | 5.27 | 1.32 |
| `ACPP/Packed` | 0 | 0 | 11.67 | 1.23 |
| `ACPP/Defs` | 0 | 0 | 1.71 | 1.28 |
| `ACPP/Swap` | 0 | 0 | 1.52 | 1.39 |
| `ACPP/Component` | 0 | 0 | 1.55 | 1.40 |
| `ACPP/CaseD` | 0 | 0 | 4.14 | 1.51 |
| `ACPP/Dual` | 0 | 0 | 1.36 | 1.32 |
| `ACPP/Structure` | 0 | 0 | 1.62 | 1.45 |
| `ACPP/ChooseTriple` | 0 | 0 | 2.20 | 1.40 |
| `ACPP/Displacement` | 0 | 0 | 2.65 | 1.57 |
| `ACPP/Theorem13` | 0 | 0 | 1.44 | 1.36 |
| `ACPP/CaseA` | 0 | 0 | 1.63 | 1.34 |
| `ACPP/PackedMono` | 0 | 0 | 3.52 | 1.41 |
| `ACPP/CaseC` | 0 | 0 | 2.60 | 1.41 |
| `ACPP/CaseDIneq` | 0 | 0 | 4.03 | 3.21 |
| `ACPP/ListExt` | 0 | 0 | 0.90 | 2.67 |
| `ACPP/Fishburn` | 0 | 0 | 2.00 | 4.76 |
| `ACPP/Positions` | 0 | 0 | 1.17 | 4.05 |
| `ACPP/LinExtList` | 0 | 0 | 0.97 | 4.93 |
| `ACPP/CrossProduct` | 0 | 0 | 1.51 | 9.94 |
| `ACPP/LogConcave` | 0 | 0 | 1.15 | 3.89 |
| `ACPP/CaseBIneq` | 0 | 0 | 3.64 | 5.94 |
| `ACPP/Shift` | 0 | 0 | 1.45 | 8.37 |
| `ACPP/PairSeq` | 0 | 0 | 1.80 | 5.78 |
| `ACPP/Promotion` | 0 | 0 | 1.42 | 5.82 |
| `ACPP/Lemma23` | 0 | 0 | 1.62 | 6.18 |
| `ACPP/KSSeq` | 0 | 0 | 1.18 | 4.16 |
| `ACPP/PackingSeq` | 0 | 0 | 2.43 | 5.22 |
| `ACPP/Packing` | 0 | 0 | 1.36 | 7.52 |
| `ACPP/CaseB` | 0 | 0 | 1.83 | 8.02 |
| `ACPP/KahnLinialSeq` | 0 | 0 | 1.30 | 4.44 |
| `ACPP/KahnLinial` | 0 | 0 | 1.30 | 7.64 |
| `ACPP/AlexandrovFenchel` | 0 | 0 | 1.54 | 7.20 |
| `ACPP/ChainVolume` | 0 | 0 | 1.51 | 4.88 |
| `ACPP/OrderSlice` | 0 | 0 | 1.07 | 4.63 |
| `ACPP/SliceVolume` | 0 | 0 | 2.03 | 9.53 |
| `ACPP/Subdivision` | 0 | 0 | 1.28 | 4.85 |
| `ACPP/StronglyIsomorphic` | 0 | 0 | 1.53 | 6.62 |
| `ACPP/SlicePolytope` | 0 | 0 | 1.61 | 6.10 |
| `ACPP/KahnSaks` | 0 | 0 | 1.77 | 6.91 |
| `ACPP/PrekopaLeindler` | 0 | 0 | 1.76 | 8.15 |
| `ACPP/Cavalieri` | 0 | 0 | 1.15 | 5.12 |
| `ACPP/BrunnMinkowski` | 0 | 0 | 1.90 | 6.49 |
| `ACPP/MinkowskiQuadratic` | 0 | 0 | 2.29 | 10.57 |
| `ACPP/PolytopeFace` | 0 | 0 | 2.16 | 5.28 |
| `ACPP/Pyramid` | 0 | 0 | 1.90 | 5.91 |
| `ACPP/MixedVolume` | 0 | 0 | 2.23 | 7.63 |
| `ACPP/Hyperbolic` | 0 | 0 | 2.32 | 6.42 |
| `Main` | 0 | 0 | 1.36 | 6.65 |

The largest fresh RSS was 3.75 GB (3749064 KB) and the largest replay RSS 3.22 GB (3219788 KB). No module log has a warning or error. Several replay times are several times those of Part XII (for `ACPP/MinkowskiQuadratic`, 10.57 s against 1.30 s): the machine is shared, a build of the #140 lane was running shortly before and shortly after the replay, and the gate of `run13.sh` waits before each step but does not stop another lane's build once a step has begun. The nonexistent-module control exits 1 with `Could not find any oleans for: MathProofs.PosetSharedMiddle.NoSuchModule`.

## XIII.5 Axiom audit

`Audit318m.lean` (Appendix AJ, SHA-256 `55fca79d31288a4f6511b44b60326f766cfe51cee5f3cda562a0b1ba1711916f`) prints axioms for the 57 new declarations and the 199 of Part XII, checks the new theorem types, and prints the new definitions. It ran against the fresh oleans with:

```
$ systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 \
    env LEAN_PATH=<toolchain lib>:<Mathlib and dependencies>:<fresh13> lean Audit318m.lean
```

Exit 0 (2.94 s, 3,688,160 KB). Full output SHA-256 `b1f626d478b301228deb792192ff23578c9db47976731f63d4e2214c38766617`. All 256 reports have only `propext`, `Classical.choice` and `Quot.sound`; the other 199 are those printed in §XII.5. The 57 new axiom reports are:

```
'PosetSharedMiddle.alexandrovFenchelMixedVolumeInnerLowerCentered_iff_unitVolume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.alexandrovFenchelMixedVolumeInnerLowerCentered_of_unitVolume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.AlexandrovFenchelMixedVolumeInnerLowerCentered.unitVolume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.AlexandrovFenchelMixedVolumeInnerLowerUnitVolume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.bform' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bform_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bform_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bform_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bform_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bform_mulVec_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bform_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bform_onesTwo' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bform_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bform_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bform_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bform_sub_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bform_sub_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bochner_of_inh_pull' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.complement_of_eigenvectors_parallel' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.dotProduct_pos_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.eigenvalue_le_one_of_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.eq_smul_of_eigenvalue_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.exists_unitVolume_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.false_of_nonneg_eigenvector_zero_coord' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_alexandrovFenchelMixedVolumeInnerLowerUnitVolume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.IsHyperbolic' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsHyperbolic.eigenvectors_parallel' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.isHyperbolic_iff_complement' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.isHyperbolic_iff_eigenvectors_parallel' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.isHyperbolic_of_complement' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.isHyperbolic_of_inh_pull' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.isHyperbolic_of_inh_pull_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.isHyperbolic_of_localGlobal' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.isHyperbolic_of_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.isHyperbolic_onesTwo' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsHyperbolic.pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsPolytope.smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.mixedVolume_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.mulVec_eq_sum_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.nonpos_of_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.normalized' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.normalized_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.normalized_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.normalized_mulVec_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.normalized_onesTwo' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.onesTwo' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.onesTwo_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.onesTwo_bform' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.onesTwo_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.onesTwo_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.rayleigh_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.shift_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.shift_mulVec_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.StronglyIsomorphic.smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.symmetric_eigvec_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.symmetric_eigvec_orthonormal' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.zero_mem_interior_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
alexandrovFenchelMixedVolumeInnerLowerCentered_iff_unitVolume : AlexandrovFenchelMixedVolumeInnerLowerCentered ↔
  AlexandrovFenchelMixedVolumeInnerLowerUnitVolume
alexandrovFenchelMixedVolumeInnerLowerCentered_of_unitVolume : AlexandrovFenchelMixedVolumeInnerLowerUnitVolume →
  AlexandrovFenchelMixedVolumeInnerLowerCentered
AlexandrovFenchelMixedVolumeInnerLowerCentered.unitVolume : AlexandrovFenchelMixedVolumeInnerLowerCentered →
  AlexandrovFenchelMixedVolumeInnerLowerUnitVolume
@bform_add_left : ∀ {d : Type u_1} [inst : Fintype d] (M : Matrix d d ℝ) (v₁ v₂ w : d → ℝ),
  bform M (v₁ + v₂) w = bform M v₁ w + bform M v₂ w
@bform_add_right : ∀ {d : Type u_1} [inst : Fintype d] (M : Matrix d d ℝ) (v w₁ w₂ : d → ℝ),
  bform M v (w₁ + w₂) = bform M v w₁ + bform M v w₂
@bform_apply : ∀ {d : Type u_1} [inst : Fintype d] (M : Matrix d d ℝ) (v w : d → ℝ),
  bform M v w = ∑ i, v i * ∑ j, M i j * w j
@bform_comm : ∀ {d : Type u_1} [inst : Fintype d] {M : Matrix d d ℝ},
  M.transpose = M → ∀ (v w : d → ℝ), bform M v w = bform M w v
@bform_mulVec_self : ∀ {d : Type u_1} [inst : Fintype d] (M : Matrix d d ℝ) {w : d → ℝ} {μ : ℝ},
  M.mulVec w = μ • w → ∀ (v : d → ℝ), bform M v w = μ * v ⬝ᵥ w
@bform_one : ∀ {d : Type u_1} [inst : Fintype d] [inst_1 : DecidableEq d] (v w : d → ℝ), bform 1 v w = v ⬝ᵥ w
bform_onesTwo : ∀ (v w : Fin 2 → ℝ), bform onesTwo v w = (v 0 + v 1) * (w 0 + w 1)
@bform_pullback : ∀ {d : Type u_1} [inst : Fintype d] {d' : Type u_2} [inst_1 : Fintype d'] [DecidableEq d]
  (B : Matrix d' d' ℝ) (T : Matrix d' d ℝ) (v w : d → ℝ),
  bform (T.transpose * B * T) v w = bform B (T.mulVec v) (T.mulVec w)
@bform_smul_left : ∀ {d : Type u_1} [inst : Fintype d] (M : Matrix d d ℝ) (a : ℝ) (v w : d → ℝ),
  bform M (a • v) w = a * bform M v w
@bform_smul_right : ∀ {d : Type u_1} [inst : Fintype d] (M : Matrix d d ℝ) (a : ℝ) (v w : d → ℝ),
  bform M v (a • w) = a * bform M v w
@bform_sub_left : ∀ {d : Type u_1} [inst : Fintype d] (M : Matrix d d ℝ) (v₁ v₂ w : d → ℝ),
  bform M (v₁ - v₂) w = bform M v₁ w - bform M v₂ w
@bform_sub_right : ∀ {d : Type u_1} [inst : Fintype d] (M : Matrix d d ℝ) (v w₁ w₂ : d → ℝ),
  bform M v (w₁ - w₂) = bform M v w₁ - bform M v w₂
@bochner_of_inh_pull : ∀ {d : Type u_1} [inst : Fintype d] (M : Matrix d d ℝ) (h : d → ℝ),
  (∀ (i : d), 0 < h i) →
    (∀ (i : d), 0 < M.mulVec h i) →
      ∀ (B : d → Matrix d d ℝ),
        (∀ (i : d), IsHyperbolic (B i)) →
          (∀ (v : d → ℝ) (i : d), M.mulVec v i = bform (B i) v h) →
            (∀ (v : d → ℝ), bform M v v ≤ ∑ i, h i * bform (B i) v v) →
              ∀ (v : d → ℝ), bform M v v ≤ ∑ i, h i / M.mulVec h i * M.mulVec v i ^ 2
@complement_of_eigenvectors_parallel : ∀ {d : Type u_1} [inst : Fintype d] [DecidableEq d] {M : Matrix d d ℝ},
  M.transpose = M →
    (∀ (v w : d → ℝ) (μ ν : ℝ),
        v ≠ 0 → w ≠ 0 → M.mulVec v = μ • v → M.mulVec w = ν • w → 0 < μ → 0 < ν → ∃ c, v = c • w) →
      ∃ g, ∀ (v : d → ℝ), bform M v g = 0 → bform M v v ≤ 0
@dotProduct_pos_of_ne_zero : ∀ {d : Type u_1} [inst : Fintype d] {v : d → ℝ}, v ≠ 0 → 0 < v ⬝ᵥ v
@eigenvalue_le_one_of_irreducible : ∀ {d : Type u_1} [inst : Fintype d] [inst_1 : DecidableEq d] (N : Matrix d d ℝ)
  (h : d → ℝ),
  (∀ (i : d), 0 < h i) →
    N.mulVec h = h → (∃ c, (c • 1 + N).IsIrreducible) → ∀ (v : d → ℝ) (μ : ℝ), v ≠ 0 → N.mulVec v = μ • v → μ ≤ 1
@eq_smul_of_eigenvalue_one : ∀ {d : Type u_1} [inst : Fintype d] [inst_1 : DecidableEq d] (N : Matrix d d ℝ)
  (h : d → ℝ),
  (∀ (i : d), 0 < h i) →
    N.mulVec h = h → (∃ c, (c • 1 + N).IsIrreducible) → ∀ (v : d → ℝ), N.mulVec v = v → ∃ c, v = c • h
@exists_unitVolume_smul : ∀ {n : ℕ},
  1 ≤ n →
    ∀ {K : Set (Fin n → ℝ)},
      IsPolytope K → 0 ∈ interior K → ∃ r, 0 < r ∧ MeasureTheory.volume (r • K) = 1 ∧ 0 ∈ interior (r • K)
@false_of_nonneg_eigenvector_zero_coord : ∀ {d : Type u_1} [inst : Fintype d] [DecidableEq d] (P : Matrix d d ℝ),
  (∀ (i j : d), 0 ≤ P i j) →
    P.IsIrreducible → ∀ {z : d → ℝ} {ρ : ℝ}, P.mulVec z = ρ • z → (∀ (i : d), 0 ≤ z i) → z ≠ 0 → (∃ i, z i = 0) → False
headline_of_alexandrovFenchelMixedVolumeInnerLowerUnitVolume : AlexandrovFenchelMixedVolumeInnerLowerUnitVolume →
  Headline
@IsHyperbolic.eigenvectors_parallel : ∀ {d : Type u_1} [inst : Fintype d] {M : Matrix d d ℝ},
  M.transpose = M →
    IsHyperbolic M →
      ∀ {v w : d → ℝ} {μ ν : ℝ},
        v ≠ 0 → w ≠ 0 → M.mulVec v = μ • v → M.mulVec w = ν • w → 0 < μ → 0 < ν → ∃ c, v = c • w
@isHyperbolic_iff_complement : ∀ {d : Type u_1} [inst : Fintype d] [DecidableEq d] {M : Matrix d d ℝ},
  M.transpose = M → (IsHyperbolic M ↔ ∃ g, ∀ (v : d → ℝ), bform M v g = 0 → bform M v v ≤ 0)
@isHyperbolic_iff_eigenvectors_parallel : ∀ {d : Type u_1} [inst : Fintype d] [DecidableEq d] {M : Matrix d d ℝ},
  M.transpose = M →
    (IsHyperbolic M ↔
      ∀ (v w : d → ℝ) (μ ν : ℝ),
        v ≠ 0 → w ≠ 0 → M.mulVec v = μ • v → M.mulVec w = ν • w → 0 < μ → 0 < ν → ∃ c, v = c • w)
@isHyperbolic_of_complement : ∀ {d : Type u_1} [inst : Fintype d] {M : Matrix d d ℝ},
  M.transpose = M → (∃ g, ∀ (v : d → ℝ), bform M v g = 0 → bform M v v ≤ 0) → IsHyperbolic M
@isHyperbolic_of_inh_pull : ∀ {d : Type u_1} [inst : Fintype d] [inst_1 : DecidableEq d] (M : Matrix d d ℝ),
  M.transpose = M →
    ∀ (h : d → ℝ),
      (∀ (i : d), 0 < h i) →
        (∀ (i : d), 0 < M.mulVec h i) →
          ∀ (B : d → Matrix d d ℝ),
            (∀ (i : d), IsHyperbolic (B i)) →
              (∀ (v : d → ℝ) (i : d), M.mulVec v i = bform (B i) v h) →
                (∀ (v : d → ℝ), bform M v v ≤ ∑ i, h i * bform (B i) v v) →
                  (∀ (v : d → ℝ) (μ : ℝ), v ≠ 0 → (normalized M h).mulVec v = μ • v → μ ≤ 1) →
                    (∀ (v : d → ℝ), (normalized M h).mulVec v = v → ∃ c, v = c • h) → IsHyperbolic M
@isHyperbolic_of_inh_pull_irreducible : ∀ {d : Type u_1} [inst : Fintype d] [inst_1 : DecidableEq d] (M : Matrix d d ℝ),
  M.transpose = M →
    ∀ (h : d → ℝ),
      (∀ (i : d), 0 < h i) →
        (∀ (i : d), 0 < M.mulVec h i) →
          ∀ (B : d → Matrix d d ℝ),
            (∀ (i : d), IsHyperbolic (B i)) →
              (∀ (v : d → ℝ) (i : d), M.mulVec v i = bform (B i) v h) →
                (∀ (v : d → ℝ), bform M v v ≤ ∑ i, h i * bform (B i) v v) →
                  (∃ c, (c • 1 + normalized M h).IsIrreducible) → IsHyperbolic M
@isHyperbolic_of_localGlobal : ∀ {d : Type u_1} [inst : Fintype d] [inst_1 : DecidableEq d] (M : Matrix d d ℝ),
  M.transpose = M →
    ∀ (h : d → ℝ),
      (∀ (i : d), 0 < h i) →
        (∀ (i : d), 0 < M.mulVec h i) →
          (∀ (v : d → ℝ) (μ : ℝ), v ≠ 0 → (normalized M h).mulVec v = μ • v → μ ≤ 1) →
            (∀ (v : d → ℝ), (normalized M h).mulVec v = v → ∃ c, v = c • h) →
              (∀ (v : d → ℝ), bform M v v ≤ ∑ i, h i / M.mulVec h i * M.mulVec v i ^ 2) → IsHyperbolic M
@isHyperbolic_of_nonpos : ∀ {d : Type u_1} [inst : Fintype d] {M : Matrix d d ℝ},
  (∀ (v : d → ℝ), bform M v v ≤ 0) → IsHyperbolic M
isHyperbolic_onesTwo : IsHyperbolic onesTwo
@IsHyperbolic.pullback : ∀ {d : Type u_1} [inst : Fintype d] {d' : Type u_2} [inst_1 : Fintype d'] [DecidableEq d]
  {B : Matrix d' d' ℝ}, IsHyperbolic B → ∀ (T : Matrix d' d ℝ), IsHyperbolic (T.transpose * B * T)
@IsPolytope.smul : ∀ {ι : Type u_1} [Fintype ι] {K : Set (ι → ℝ)}, IsPolytope K → ∀ (r : ℝ), IsPolytope (r • K)
```

The new type and definition output is:

```
@mixedVolume_smul : ∀ {n : ℕ} {K L : Set (Fin n → ℝ)},
  IsPolytope K →
    IsPolytope L →
      ∀ {r s : ℝ}, 0 < r → 0 < s → ∀ i ≤ n, mixedVolume (r • K) (s • L) i = r ^ (n - i) * s ^ i * mixedVolume K L i
@mulVec_eq_sum_smul : ∀ {m : Type u_1} {n : Type u_2} [inst : Fintype n] [DecidableEq n] (M : Matrix m n ℝ) (y : n → ℝ),
  M.mulVec y = ∑ i, y i • fun k => M k i
@nonpos_of_orthogonal : ∀ {d : Type u_1} [inst : Fintype d] [DecidableEq d] (S : Matrix d d ℝ) (g : d → ℝ),
  S.transpose = S →
    (∀ (v : d → ℝ), bform S v v ≤ S.mulVec v ⬝ᵥ S.mulVec v) →
      (∀ (v : d → ℝ) (μ : ℝ), v ≠ 0 → S.mulVec v = μ • v → μ ≤ 1) →
        (∀ (v : d → ℝ), S.mulVec v = v → ∃ c, v = c • g) → ∀ (v : d → ℝ), v ⬝ᵥ g = 0 → bform S v v ≤ 0
@normalized_apply : ∀ {d : Type u_1} [inst : Fintype d] [inst_1 : DecidableEq d] (M : Matrix d d ℝ) (h : d → ℝ)
  (i j : d), normalized M h i j = h i / M.mulVec h i * M i j
@normalized_mulVec : ∀ {d : Type u_1} [inst : Fintype d] [inst_1 : DecidableEq d] (M : Matrix d d ℝ) (h v : d → ℝ)
  (i : d), (normalized M h).mulVec v i = h i / M.mulVec h i * M.mulVec v i
@normalized_mulVec_self : ∀ {d : Type u_1} [inst : Fintype d] [inst_1 : DecidableEq d] (M : Matrix d d ℝ) (h : d → ℝ),
  (∀ (i : d), M.mulVec h i ≠ 0) → (normalized M h).mulVec h = h
normalized_onesTwo : (normalized onesTwo fun x => 1) = (1 / 2) • onesTwo
onesTwo_apply : ∀ (i j : Fin 2), onesTwo i j = 1
onesTwo_bform : ∀ (a : ℝ) (v w : Fin 2 → ℝ), bform (a • onesTwo) v w = a * (v 0 + v 1) * (w 0 + w 1)
onesTwo_mulVec : ∀ (v : Fin 2 → ℝ) (i : Fin 2), onesTwo.mulVec v i = v 0 + v 1
onesTwo_transpose : onesTwo.transpose = onesTwo
@rayleigh_identity : ∀ {d : Type u_1} [inst : Fintype d] [inst_1 : DecidableEq d] (S : Matrix d d ℝ)
  (hS : S.IsHermitian) (w : d → ℝ), w ⬝ᵥ S.mulVec w = ∑ i, hS.eigenvalues i * ((hS.eigenvectorBasis i).ofLp ⬝ᵥ w) ^ 2
@shift_mulVec : ∀ {d : Type u_1} [inst : Fintype d] [inst_1 : DecidableEq d] (c : ℝ) (N : Matrix d d ℝ) {x : d → ℝ}
  {μ : ℝ}, N.mulVec x = μ • x → (c • 1 + N).mulVec x = (c + μ) • x
@shift_mulVec_one : ∀ {d : Type u_1} [inst : Fintype d] [inst_1 : DecidableEq d] (c : ℝ) (N : Matrix d d ℝ) {x : d → ℝ},
  N.mulVec x = x → (c • 1 + N).mulVec x = (c + 1) • x
@StronglyIsomorphic.smul : ∀ {ι : Type u_1} [inst : Fintype ι] {K L : Set (ι → ℝ)},
  StronglyIsomorphic K L → IsPolytope K → IsPolytope L → ∀ {r s : ℝ}, 0 < r → 0 < s → StronglyIsomorphic (r • K) (s • L)
@symmetric_eigvec_ne_zero : ∀ {d : Type u_1} [inst : Fintype d] [inst_1 : DecidableEq d] (S : Matrix d d ℝ)
  (hS : S.IsHermitian) (i : d), (hS.eigenvectorBasis i).ofLp ≠ 0
@symmetric_eigvec_orthonormal : ∀ {d : Type u_1} [inst : Fintype d] [inst_1 : DecidableEq d] (S : Matrix d d ℝ)
  (hS : S.IsHermitian) (i j : d), (hS.eigenvectorBasis i).ofLp ⬝ᵥ (hS.eigenvectorBasis j).ofLp = if i = j then 1 else 0
@zero_mem_interior_smul : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] {K : Set E},
  0 ∈ interior K → ∀ {r : ℝ}, r ≠ 0 → 0 ∈ interior (r • K)
def PosetSharedMiddle.AlexandrovFenchelMixedVolumeInnerLowerUnitVolume : Prop :=
∀ (n : ℕ),
  1 ≤ n →
    ∀ (K L : Set (Fin n → ℝ)),
      IsPolytope K →
        IsPolytope L →
          0 ∈ interior K →
            0 ∈ interior L →
              MeasureTheory.volume K = 1 →
                MeasureTheory.volume L = 1 →
                  StronglyIsomorphic K L →
                    ∀ (i : ℕ),
                      2 ≤ i → 2 * i ≤ n → mixedVolume K L (i - 1) * mixedVolume K L (i + 1) ≤ mixedVolume K L i ^ 2
def PosetSharedMiddle.bform.{u_1} : {d : Type u_1} → [Fintype d] → Matrix d d ℝ → (d → ℝ) → (d → ℝ) → ℝ :=
fun {d} [Fintype d] M v w => v ⬝ᵥ M.mulVec w
def PosetSharedMiddle.IsHyperbolic.{u_1} : {d : Type u_1} → [Fintype d] → Matrix d d ℝ → Prop :=
fun {d} [Fintype d] M => ∀ (v w : d → ℝ), 0 < bform M w w → bform M v w ^ 2 ≥ bform M v v * bform M w w
def PosetSharedMiddle.normalized.{u_1} : {d : Type u_1} →
  [Fintype d] → [DecidableEq d] → Matrix d d ℝ → (d → ℝ) → Matrix d d ℝ :=
fun {d} [Fintype d] [DecidableEq d] M h => (Matrix.diagonal fun i => h i / M.mulVec h i) * M
def PosetSharedMiddle.onesTwo : Matrix (Fin 2) (Fin 2) ℝ :=
Matrix.of fun x x_1 => 1
```

The full inner, lower-half and centered definitions are printed immediately before it and are unchanged from Parts X–XII.

## XIII.6 Forbidden constructs and declaration names

Searches on the final sources found no `sorry`, `admit` or `native_decide`, no declaration beginning `axiom`, `unsafe`, `@[implemented_by` or `@[extern`, and no `set_option` in `ACPP/MixedVolume.lean` or `ACPP/Hyperbolic.lean`. The same scans cover `PosetPairShuffle.lean` as in Part XII.

The root-name check now covers 879 declarations. `gen_names.py` exits 0; `Clash.lean` exits 0 (10.96 s, 3,698,992 KB). They print:

```
gen_names exit=0 lines=879 sha256=38c49fcfaba3d0378f11f5ed08f3d1d66259e90c693aa4fe9a0a4ceb1a3be1fe
ROOT CLASH: DependsOn Statement.lean
checked 879 names
wall=10.96 s maxrss=3698992 KB
```

The only match is the pre-existing `DependsOn`, as in every earlier tranche; none of the 57 new names clashes at root. Among them `bform`, `normalized`, `IsHyperbolic` and `onesTwo` are short names that a later Mathlib could grow: the check will catch that.

## XIII.7 Negative control

`Neg318m.lean` (Appendix AK, SHA-256 `4670ed3fafd385469d0d641f31ad58330c242c9bcea0543f6911741ecbbd3586`) postulates the unit-volume hypothesis as an axiom and separately proves it with `sorry`, deriving `Headline` from each. Same command as §XIII.5; exit 0 (1.17 s, 3,682,656 KB). Output SHA-256 `8c25f6b78bdb43a1c6ff0ff4285e630182ce0a3cdb0720ead7bf18ae5c2008e2`:

```
Neg318m.lean:6:8: warning: declaration uses `sorry`
'neg_headline' depends on axioms: [neg_alexandrovFenchelMVInnerLowerUnitVolume, propext, Classical.choice, Quot.sound]
'neg_headline_sorry' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_alexandrovFenchelMixedVolumeInnerLowerUnitVolume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

The conditional proof itself has neither the custom axiom nor `sorryAx`; either insertion is visible transitively in the headline.

## XIII.8 Continuous integration

The Lean and paper commit `2546981be` has three runs, one for each push and one for the pull request. The PR remains draft and MERGEABLE.

| Commit | Event | Run | Conclusion | Created → completed (UTC) |
|---|---|---|---|---|
| `2546981be` | push (WIP branch `lane/math-verify-318-wip-20261210`) | [48796280169](https://github.com/derekblair/math-proofs/actions/runs/48796280169) | success | 2026-12-11 13:51:54 → 13:54:07 |
| `2546981be` | push (PR branch `brian/poset-shared-middle-budget-20261207`) | [48796334509](https://github.com/derekblair/math-proofs/actions/runs/48796334509) | success | 2026-12-11 13:52:13 → 14:22:37 |
| `2546981be` | pull_request | [48796343114](https://github.com/derekblair/math-proofs/actions/runs/48796343114) | success | 2026-12-11 13:52:16 → 14:24:31 |

All three logs were downloaded and checked with `logcheck8.py` and `notice_check.py` (the scripts of the earlier Parts' appendices, unchanged). Each ended `Build completed successfully (18646 jobs).` and has no `declaration uses 'sorry'`, no `error:` and no unexpected message on a PR file. The only other PR-file messages are the two standard-axiom `info` lines of `PosetPairShuffle.lean` and the module-system notice on exactly the 32 PR modules that import Mathlib directly (`notice: 32; direct Mathlib importers: 32; equal: True`), one more than in Part XII because `ACPP/Hyperbolic.lean` imports Mathlib.

The run for the push to the PR branch and the pull-request run compiled all 60 modules and replayed none (`built: 60; replayed: 0; no line: 0`). The run for the push to the WIP branch, which completed in two minutes, restored a Lake cache: it compiled the three modules whose sources had changed (`ACPP.Hyperbolic`, `ACPP.MixedVolume`, `Main`), replayed 30 from the cache and listed no line for 27 (`built: 3; replayed: 30; no line: 27`). Its success alone would therefore not have shown that the other 57 modules still compile; the other two runs do, and the fresh build and replay of §XIII.4 are a third complete pass. The earlier tranches recorded runs that "replayed none from cache"; the cache behaviour of the workflow is not something this lane changed (no workflow file differs from `8dbe8d2a6`).

## XIII.9 Mathlib

The pinned Mathlib is unchanged. Its full source at commit `56a005855ea17e0b0958f73ec801ae140b0a1679` was read from GitHub (the tree lists 10,748 entries; 8,624 files end in `.lean`). Over it, `grep -rli "perron"` finds six files: `CategoryTheory/MarkovCategory/Positive.lean` and `Probability/Kernel/Deterministic.lean`, which cite "Moss and Perrone"; `Analysis/BoxIntegral/Basic.lean`, `Integrability.lean` and `Partition/Filter.lean`, which cite the Perron integral; and `LinearAlgebra/Matrix/Irreducible/Defs.lean`, whose keyword list ends "perron-frobenius". None of them states the theorem, and no file is named for it. So the two facts of §XIII.2 are proved in `Hyperbolic.lean`.

What the new module takes from Mathlib is in two files. From `Analysis/Matrix/Spectrum.lean`: `Matrix.IsHermitian.eigenvalues`, `eigenvectorBasis`, `mulVec_eigenvectorBasis`, `eigenvectorUnitary` and its lemma `eigenvectorUnitary_apply`, and `Unitary.mem_iff` for the orthogonality of the eigenvectors. From `LinearAlgebra/Matrix/Irreducible/Defs.lean`: `Matrix.IsIrreducible`, `isIrreducible_iff_exists_pow_pos` and `pow_apply_nonneg`. Mathlib still has no mixed volumes, no Alexandrov–Fenchel inequality and no normal fans (§§VII.9, XII.9).

The oleans compiled against are those of the earlier lanes' package directory (`LEAN_PATH` above). Each olean header carries `4.35.0` and the toolchain's commit `eb6cafb7…`, the commit that `lean --version` prints, not a Mathlib revision. That these oleans are those of the pinned commit is witnessed by the API: every lemma used from the two files above is present in them exactly as in the sources read at that commit, and CI, which resolves `lake-manifest.json`, compiled `Hyperbolic.lean` against the same API (§XIII.8).

## XIII.10 Paper and `CONTENTS.md`

Section 18 now includes homogeneity (Lemma 18.13), the normalization to volume one (Lemma 18.15, Definition 18.14) and the equivalence with the centered hypothesis (Corollary 18.16), with the precise remaining gap in Remark 18.17. Section 19 is new: hyperbolic matrices, the three conditions of [CP22, Lemma 3.5] and [SvH19, Lemma 2.9] (Theorem 19.2), the induction step (Theorem 19.3), the Perron–Frobenius facts (Theorem 19.4), the check, and a statement that none of it is applied to mixed volumes. The abstract, the list of results, "What Lean proves", the Lean tables and "What is not claimed" say that the margin is conditional on the unit-volume hypothesis and that Section 19 is used on no route to it. The bibliography is unchanged ([CP], [SvH19]). `CONTENTS.md` names `mixedVolume_smul`, `AlexandrovFenchelMixedVolumeInnerLowerUnitVolume`, the equivalence and the new conditional headline, and the hyperbolic-matrix declarations.

Built offline with Tectonic 0.17.0, the binary of the codex runtime, whose bundle cache (46 MB, 409 files) was copied unchanged into the lane's cache directory because the sandbox exposes a different `XDG_CACHE_HOME`:

```
$ SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --untrusted --keep-logs paper.tex
```

Exit 0, 39 pages. Before the paper was changed, the committed `paper.tex` of `8dbe8d2a6` was rebuilt this way and `cmp` found the PDF byte-identical to the committed one (SHA-256 `d00de522…`). Early revisions of the new text had underfull and overfull lines around the long Lean names and one display, and the table of Section 18 grew too tall for a page; the long names were moved to line starts or to displays, the table was split, and the sixth table uses a wider second column. The final output has no `LaTeX Warning`, underfull or overfull box. A second build in a separate directory produced a byte-identical PDF (`cmp -s` exit 0). `paper.tex` SHA-256 `e1e145d024dc18c233af0146a397f841747aca78a3d57cc0e3b0464fbd51b511`; `paper.pdf` SHA-256 `c7440bd98b2226fa31acb2bf0f8d118a852377eddb9da0c2ab5c97c71bae2823`. The source is ASCII.

Pages 1, 4, 28, 32, 36 and 37 were rendered at 70 dpi and read. The abstract (p. 1) and "What Lean proves" (p. 4) say that Section 19 is not connected to mixed volumes; Lemmas 18.13–18.15 and Corollary 18.16 are on p. 28, the end of Section 19 and "What is not claimed" on p. 32, and the two Lean tables on pp. 36–37. No text runs into the margins.

`paper_names.py` generated 278 checks (`Paper318m.lean`, SHA-256 `b273dbf775071aaaa40710f75da35e86aaed4eb34d7a987d6144badae534a3c9`). Against the fresh oleans, exit 0 (1.47 s, 3,736,872 KB): 276 names report only `propext`, `Classical.choice` and `Quot.sound`, while `Imposed`, `F_four` report no axioms. Output SHA-256 `c053ff36e211587326a54f5d6823e27821c65d15974cc8845a08a06ee7b045dd`. The paper's two Mathlib names outside the namespace, `Matrix.IsIrreducible` and `Matrix.isIrreducible_iff_exists_pow_pos`, are set in `\texttt`, not `\lean`, so that they are not resolved in `PosetSharedMiddle`.

## XIII.11 The exact remaining gap

The sufficient hypothesis is now `AlexandrovFenchelMixedVolumeInnerLowerUnitVolume`: for every `n ≥ 1`, all strongly isomorphic polytopes `K, L ⊆ ℝⁿ` with `0 ∈ interior K`, `0 ∈ interior L`, `vol(K) = 1` and `vol(L) = 1`, and every `2 ≤ i` with `2i ≤ n`,

```
mixedVolume K L (i-1) * mixedVolume K L (i+1) ≤ mixedVolume K L i ^ 2.
```

This is a strict restriction of Part XII's `AlexandrovFenchelMixedVolumeInnerLowerCentered`: it adds that both polytopes have volume one. Lean proves both implications, by scaling each polytope to volume one and using homogeneity of mixed volumes, of polytopes, of interiors and of strong isomorphism. Thus no inner-index assertion is lost, while the remaining geometric instances are explicitly fewer. The normalization is a reduction of this formalization, not a step of [CP22].

The hypothesis was not discharged in this tranche. What would discharge it is the proof of [CP22, §6.4–6.5] for two bodies, and its parts are these:

- the mixed volume matrix of the polytopes of an a-type ([CP22, §6.3]), through the support vectors, the angles between facet normals and the mixed volumes of the ridges ([CP22, Lemmas 6.4–6.9]);
- its inheritance and pullback properties ([CP22, Lemmas 6.10, 6.11, 6.14]), which need the facet formula ([CP22, Lemma 6.8]) and the perturbation of support vectors of [CP22, Lemma 6.4] to reach all vectors;
- the positivity of its associated vector and matrix ([CP22, Lemma 6.13]), which uses the positivity of mixed volumes ([CP22, Lemma 6.3]) and hence their monotonicity;
- the irreducibility of its facet graph ([CP22, Lemma 6.12]);
- the case `m = 2` ([CP22, Lemma 6.17]), which is (NDC) for polygons from the Brunn–Minkowski inequality in the plane;
- the passage from simple to general strongly isomorphic polytopes by a perturbation and a limit, of which [CP22] writes "We omit the details."

Of these, the engine into which the first four feed is now formalized: the local–global principle for hyperbolic matrices and its lemma, with the Perron–Frobenius facts. None of the geometric parts is. The earlier planar Brunn–Minkowski inequality and Minkowski's quadratic inequality remain proved; by [SvH19, §1] that route "only yields special cases of Theorem 1.1 in higher dimension". So no further Alexandrov–Fenchel case is proved in this tranche, and the verdict is PARTIAL, with a strictly smaller explicit hypothesis.

Compared with §XII.11:

- `Headline` is now proved from `AlexandrovFenchelMixedVolumeInnerLowerUnitVolume` (`headline_of_alexandrovFenchelMixedVolumeInnerLowerUnitVolume`). The earlier forms remain proved, with the same statements: `headline_of_alexandrovFenchelMixedVolumeInnerLowerCentered`, `headline_of_alexandrovFenchelMixedVolumeInnerLower`, `headline_of_alexandrovFenchelMixedVolumeInner`, `headline_of_alexandrovFenchelStronglyIsomorphicInner`, `headline_of_alexandrovFenchelStronglyIsomorphic`, `headline_of_alexandrovFenchel`, `headline_of_logConcave`, `headline_of_kahnLinial_logConcave`, `headline_of_kahnLinial_packing_logConcave`, `headline_of_kahnLinial_packing_caseB`, `headline_of_bft` and `headline_of_cited`.
- `ACPP/Hyperbolic.lean` is new and is on no route to `Headline`. It is a prerequisite of the remaining geometric work, not a reduction of it.

## XIII.12 Files changed by this lane

- `lean/MathProofs/PosetSharedMiddle/ACPP/Hyperbolic.lean` (new): `bform`, `IsHyperbolic`, the three equivalent conditions, the Rayleigh identity, `nonpos_of_orthogonal`, the Perron–Frobenius facts, `normalized`, the inequality (3.3), the induction step in three forms, and the check.
- `lean/MathProofs/PosetSharedMiddle/ACPP/MixedVolume.lean`: scaling, homogeneity, the normalization to volume one, the unit-volume hypothesis and both implications.
- `lean/MathProofs/PosetSharedMiddle/Main.lean`: the import of `ACPP/Hyperbolic.lean`, `headline_of_alexandrovFenchelMixedVolumeInnerLowerUnitVolume` and updated documentation.
- `lean/docs/poset-shared-middle-budget.md`, `preprints/poset-shared-middle-budget/paper.tex` and `paper.pdf`, and `CONTENTS.md`.
- `VERIFY-318.md`: this Part XIII, its verdict-history row and the Part XII supersession note.

The scratch scripts are the tranche-13 versions of those of Part XII, in `$S`: `fresh-build.sh`, `leanchecker-all.sh`, `audit.sh`, `clash.sh`, `paper-check.sh` and `run13.sh`, with fresh output and log paths, and one change. `run13.sh` waits for "an actual Lean, Lake or leanchecker process": its pattern is anchored at the start of the command line, because the shared lane's shell commands quote these tools in their text, which the pattern of Part XII matched and which kept this lane waiting after the shared build had ended. The module list gains `ACPP/Hyperbolic.lean` before `Main.lean`; all other checks are unchanged.

## Appendix AJ: `Audit318m.lean` (SHA-256 `55fca79d31288a4f6511b44b60326f766cfe51cee5f3cda562a0b1ba1711916f`)

`Audit318m.lean` is `Audit318l.lean` (Appendix AH) with exactly the following additions at its end, after a blank line and the comment line `-- Part XIII: 57 new declarations`. In this order:

```lean
#print axioms alexandrovFenchelMixedVolumeInnerLowerCentered_iff_unitVolume
#print axioms alexandrovFenchelMixedVolumeInnerLowerCentered_of_unitVolume
#print axioms AlexandrovFenchelMixedVolumeInnerLowerCentered.unitVolume
#print axioms AlexandrovFenchelMixedVolumeInnerLowerUnitVolume
#print axioms bform
#print axioms bform_add_left
#print axioms bform_add_right
#print axioms bform_apply
#print axioms bform_comm
#print axioms bform_mulVec_self
#print axioms bform_one
#print axioms bform_onesTwo
#print axioms bform_pullback
#print axioms bform_smul_left
#print axioms bform_smul_right
#print axioms bform_sub_left
#print axioms bform_sub_right
#print axioms bochner_of_inh_pull
#print axioms complement_of_eigenvectors_parallel
#print axioms dotProduct_pos_of_ne_zero
#print axioms eigenvalue_le_one_of_irreducible
#print axioms eq_smul_of_eigenvalue_one
#print axioms exists_unitVolume_smul
#print axioms false_of_nonneg_eigenvector_zero_coord
#print axioms headline_of_alexandrovFenchelMixedVolumeInnerLowerUnitVolume
#print axioms IsHyperbolic
#print axioms IsHyperbolic.eigenvectors_parallel
#print axioms isHyperbolic_iff_complement
#print axioms isHyperbolic_iff_eigenvectors_parallel
#print axioms isHyperbolic_of_complement
#print axioms isHyperbolic_of_inh_pull
#print axioms isHyperbolic_of_inh_pull_irreducible
#print axioms isHyperbolic_of_localGlobal
#print axioms isHyperbolic_of_nonpos
#print axioms isHyperbolic_onesTwo
#print axioms IsHyperbolic.pullback
#print axioms IsPolytope.smul
#print axioms mixedVolume_smul
#print axioms mulVec_eq_sum_smul
#print axioms nonpos_of_orthogonal
#print axioms normalized
#print axioms normalized_apply
#print axioms normalized_mulVec
#print axioms normalized_mulVec_self
#print axioms normalized_onesTwo
#print axioms onesTwo
#print axioms onesTwo_apply
#print axioms onesTwo_bform
#print axioms onesTwo_mulVec
#print axioms onesTwo_transpose
#print axioms rayleigh_identity
#print axioms shift_mulVec
#print axioms shift_mulVec_one
#print axioms StronglyIsomorphic.smul
#print axioms symmetric_eigvec_ne_zero
#print axioms symmetric_eigvec_orthonormal
#print axioms zero_mem_interior_smul
```

then `#check @` for the 52 of these that are theorems (all but the definitions `AlexandrovFenchelMixedVolumeInnerLowerUnitVolume`, `bform`, `IsHyperbolic`, `normalized` and `onesTwo`), in the same order, then `#print` for those five definitions. The resulting 409-line file has the SHA-256 in the heading and produces the output of §XIII.5. This explicit delta avoids duplicating the 293 lines of Appendix AH while making the driver exactly reproducible.

## Appendix AK: `Neg318m.lean` (SHA-256 `4670ed3fafd385469d0d641f31ad58330c242c9bcea0543f6911741ecbbd3586`)

```lean
import MathProofs.PosetSharedMiddle.Main
open PosetSharedMiddle
axiom neg_alexandrovFenchelMVInnerLowerUnitVolume : AlexandrovFenchelMixedVolumeInnerLowerUnitVolume
theorem neg_headline : Headline :=
  headline_of_alexandrovFenchelMixedVolumeInnerLowerUnitVolume neg_alexandrovFenchelMVInnerLowerUnitVolume
theorem neg_sorryAlexandrovFenchelMVInnerLowerUnitVolume : AlexandrovFenchelMixedVolumeInnerLowerUnitVolume := sorry
theorem neg_headline_sorry : Headline :=
  headline_of_alexandrovFenchelMixedVolumeInnerLowerUnitVolume neg_sorryAlexandrovFenchelMVInnerLowerUnitVolume
#print axioms neg_headline
#print axioms neg_headline_sorry
#print axioms headline_of_alexandrovFenchelMixedVolumeInnerLowerUnitVolume
```

# Part XIV: formalization lane `math-formalize14-318` (nibbles), 2026-12-11

- **Brief.** Tranche 14, after Part XIII's PARTIAL verdict. Merge current `master` if it has moved, union-resolve and push, the WIP branch included; discharge `AlexandrovFenchelMixedVolumeInnerLowerUnitVolume` by the largest faithful increment, checking the transcription verbatim against its source; if that is infeasible in the tranche, prove the largest increment and restate the gap as a strictly smaller explicit hypothesis, without weakening `Headline` or any earlier hypothesis; make the paper claim exactly what Lean proves and add the `CONTENTS.md` entry; append this Part with the verdict, the commands, their exit codes and the axiom output. Merge nothing.
- **Start.** PR #318 at `0d2601191` (Part XIII's report commit), draft, MERGEABLE, with three successful CI runs (48802892814, 48802897883, 48802911864). The paper had 39 pages (SHA-256 `c7440bd98b2226fa31acb2bf0f8d118a852377eddb9da0c2ab5c97c71bae2823`). The worktree was clean on `lane/math-verify-318-wip-20261210`. `origin/master` was `07cd3e281`, already an ancestor (§XIV.1).
- **Lane commits.**
  - `94cbfb5b4`: adds `ACPP/Support.lean` (162 lines, 12 declarations), `ACPP/Faces.lean` (714 lines, 28 declarations) and `ACPP/MixedVolumeRecursion.lean` (273 lines, 4 declarations); factors the induction step of `ACPP/MixedVolume.lean` into a decomposition and adds its degenerate case as a lemma (2 declarations, the statement of `minkowski_succ_of_centered` unchanged); adds the reflexivity, symmetry and transitivity of strong isomorphism to `ACPP/StronglyIsomorphic.lean` (3 declarations); `Main.lean` imports the three new modules.
  - `9986f963d`: module documentation, `lean/docs/poset-shared-middle-budget.md`, the paper and its PDF (43 pages), and `CONTENTS.md`. No Lean source changes. The Lean sources are final as of this commit.
  - A last commit adds this Part XIV and its CI evidence, with no Lean or paper change.
- **Toolchain.** Unchanged: Lean 4.35.0 (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` as pinned in `lean/lake-manifest.json`, and Tectonic 0.17.0 with its offline bundle cache. Nothing was installed. This lane ran in a sandbox in which `/tmp` itself is not writable; its scratch directory is `/tmp/fh-math-run-lvr3un5x/mf14`, written `$S` below. Only the oleans of the earlier lanes' package directory were compiled against. Builds and replays ran one at a time under the stated memory limits: each began only when no `lean`, `lake` or `leanchecker` process was running, and waited for the shared #140 lane to finish. Free disk stayed at 436 GB, above the 100 GB floor.

## Verdict: PARTIAL

**Proved in Lean** (namespace `PosetSharedMiddle`), with only the standard axioms:

| Statement | Lean | Content |
|---|---|---|
| The support function | `support`, `le_support`, `support_eq_of_mem_normalFace`, `mem_normalFace_iff_support_eq`, `exists_support_eq` | `h_K(u) = sup_{x ∈ K} ⟨u, x⟩`; for compact `K`, `F(K, u) = {x ∈ K : ⟨u, x⟩ = h_K(u)}`, and `h_K(u)` is attained |
| Support of a translate | `support_add_singleton` | `h_{K + {p}}(u) = h_K(u) + ⟨u, p⟩` for nonempty compact `K` |
| Support of a Minkowski sum | `support_smul_add_smul` | `h_{aK + bL}(u) = a h_K(u) + b h_L(u)` for nonempty compact `K, L` and `a, b > 0` [CP22, §6.2] |
| Positivity of the support | `support_pos_of_mem_interior`, `support_nonneg_of_zero_mem` | `h_K(u) > 0` for `u ≠ 0` if `0 ∈ interior K`; `h_K ≥ 0` if `0 ∈ K` |
| The face of a face | `normalFace_normalFace`, `exists_normalFace_normalFace_eq_normalFace` | For a polytope `K` and vectors `u, v` there is a `τ ≥ 0` with `F(F(K, u), v) = F(K, v + τ′u)` for every `τ′ ≥ τ` |
| Faces of strongly isomorphic polytopes | `StronglyIsomorphic.face` | [CP22, Lemma 6.5] without simplicity: `F(K, u)` and `F(L, u)` are strongly isomorphic when `K, L` are |
| Projection | `normalFace_removeNth_image`, `finrank_vectorSpan_removeNth_image`, `injective_pyramidMap` | Deleting a coordinate `j` with `u_j ≠ 0` maps faces to faces and keeps the dimension of the affine hull of a set in a hyperplane `⟨u, x⟩ = c` |
| Projected faces and facets | `StronglyIsomorphic.removeNth_image`, `StronglyIsomorphic.facet_removeNth_image`, `interior_removeNth_image_normalFace_nonempty` | The projected faces of strongly isomorphic polytopes are strongly isomorphic; a projected facet is an `m`-dimensional polytope of `ℝᵐ` |
| Strong isomorphism is an equivalence | `StronglyIsomorphic.refl`, `.symm`, `.trans` | [CP22, §6.2] |
| Interior and affine hull | `interior_nonempty_iff_finrank_vectorSpan`, `interior_nonempty_of_volume_pos`, `interior_nonempty_of_finrank_vectorSpan`, `span_eq_top_of_interior_nonempty` | A nonempty convex set has nonempty interior iff its affine hull is the whole space; a polytope of positive volume has nonempty interior |
| Facets exist | `exists_facet_of_mem_interior`, `finrank_vectorSpan_normalFace_le`, `exists_facet_removeNth_image_of_mem_interior` | A polytope with `0 ∈ int K` in `ℝⁿ`, `n ≥ 1`, has a face `F(K, u)`, `u ≠ 0`, of affine dimension `n − 1`; no face has a larger one |
| The decomposition of the induction step | `volume_smul_add_smul_eq_zero_of_span_ne_top`, `minkowski_succ_decomposition` | `vol(aK + bL)` as a sum over the faces of `aK + bL`, for given nonnegative coefficients of the projected faces |
| Mixed volumes through facets | `mixedVolume_eq_sum_binomLift`, `mixedVolume_eq_zero_of_lt` | [CP22, Lemma 6.8] for two polytopes: `V_j(K, L) = ∑_{u ∈ U} κ_u ((m + 1 − j) h_K(u) W_u(j) + j h_L(u) W_u(j − 1)) / (m + 1)` |
| Positivity of mixed volumes | `mixedVolume_pos_of_stronglyIsomorphic` | [CP22, Lemma 6.3] for two strongly isomorphic polytopes with nonempty interior: `V(K[m − j], L[j]) > 0` for `j ≤ m` |

**The hypothesis was not reduced in this tranche.** The sufficient hypothesis is still `AlexandrovFenchelMixedVolumeInnerLowerUnitVolume`, word for word as in Part XIII; no conditional headline theorem was added or changed. The brief's fallback asks for a strictly smaller restated gap; that part was not met. The one reduction that the proof of [CP22] would suggest, restricting the hypothesis to simple polytopes, is justified in [CP22] only by the perturbation and limit of its §6.5, of which it writes "We omit the details." (§XIV.11). Restating the hypothesis for simple polytopes without that argument would not make it smaller: it would add an unproved implication. No other reduction was found that is both smaller and proved (§XIV.11).

The increment is the part of the proof of [CP22, Thm 6.2] that concerns faces and their mixed volumes: [CP22, Lemmas 6.3, 6.5 and 6.8] for two polytopes, the support vectors, and the existence of facets, in three new modules. It is the first part of the geometric side of that proof that touches mixed volumes: [CP22, Lemma 6.8] expresses the mixed volumes of two polytopes through those of their faces. It is **not** connected to the Alexandrov–Fenchel inequality. None of its theorems is used on any route to `Headline`, and it yields no new case of the inequality: the mixed volume matrix of [CP22, §6.3] that these lemmas feed is not formalized.

**Not proved:** `Headline`. The remaining hypothesis is the centered lower half of the inner-index Alexandrov–Fenchel inequality for the mixed volumes of two strongly isomorphic polytopes of volume one.

`Headline`, `AlexandrovFenchelMixedVolumeInnerLowerUnitVolume`, `AlexandrovFenchelMixedVolumeInnerLowerCentered`, `AlexandrovFenchelMixedVolumeInnerLower`, `AlexandrovFenchelMixedVolumeInner`, `AlexandrovFenchelStronglyIsomorphicInner`, and every earlier hypothesis are unchanged. `git diff 0d2601191..9986f963d -- lean/MathProofs/PosetSharedMiddle/Statement.lean lean/MathProofs/PosetSharedMiddle/Main.lean` shows, in `Main.lean`, three import lines and nothing in `Statement.lean`. No lakefile, toolchain, manifest or workflow file changes.

## XIV.1 `master` and branch synchronization

At the start, `git fetch origin` left `origin/master = 07cd3e281292b9e13387a5982d4298a4bdfb8d5c`, and `git merge-base HEAD origin/master` returned that same hash, so current `master` was already an ancestor and there was nothing to merge. The two commits above were pushed together to `lane/math-verify-318-wip-20261210` and, as a fast-forward, to `brian/poset-shared-middle-budget-20261207` (`0d2601191..9986f963d`). The report commit is pushed to both branches. The PR remains draft and was not merged, un-drafted or commented on.

## XIV.2 Source transcription

The source is the PDF of Part VII: [CP22] S. H. Chan and I. Pak, *Introduction to the combinatorial atlas*, arXiv:2203.01533v1 (SHA-256 `0a72f940f33f0812758568fc46361d6f7d1edb54ad43cdf1031caee4ef502921`), §6.2, read on its `pdftotext -layout` text and, before anything was proved for this Part, on its pages 17, 18, 19, 20 and 24 rendered at 80 dpi (the text garbles the subscripts of the displayed formulas).

- **Faces, dimension, strong isomorphism.** "Let W ⊆ Rn be a linear subspace of dimension dim(W) = m ≥ 1. All polytopes in this paper are assumed to be convex. A convex polytope P ⊂ W is called m-dimensional if it has nonempty interior. An m-dimensional polytope P ⊂ W is simple if each vertex is contained in exactly m facets." "Denote by F(P, u) the face of the polytope P with normal direction u ∈ Sn−1." The faces and strong isomorphism are as in Parts VII–VIII; simplicity is not formalized. "m-dimensional" is nonempty interior: `interior_nonempty_iff_finrank_vectorSpan` says that a nonempty convex set of `ℝᵐ` has nonempty interior if and only if its affine hull has dimension `m`, which is the form in which the lemmas below use it.
- **Lemma 6.3.** "**Lemma 6.3** (cf. [Sch14, Thm 5.1.8]). Let P1 , . . . , Pm ⊂ W be convex m-dimensional polytopes. Then V(P1 , . . . , Pm ) > 0." Its proof: "Since P1 , . . . , Pm are m-dimensional, there exists line segments Si ⊂ Pi , 1 ≤ i ≤ m, such that S1 , . . . , Sm span W. By the monotonicity of mixed volumes, we have: V(P1 , . . . , Pm ) ≥ V(S1 , . . . , Sm )." Lean states it for two polytopes: `mixedVolume_pos_of_stronglyIsomorphic`, for strongly isomorphic polytopes `K, L` of `ℝⁿ` with nonempty interior and every `i ≤ n`, `0 < mixedVolume K L i`. Two things differ. Monotonicity of mixed volumes is not formalized; the proof is an induction on `n` through Lemma 6.8 (below). And the induction needs the facets of `K` and `L` in a common direction to be `(n − 1)`-dimensional polytopes of `ℝⁿ⁻¹` at once, which [CP22, Lemma 6.5] gives for strongly isomorphic polytopes; so the Lean lemma assumes strong isomorphism, which [CP22, Lemma 6.3] does not. That is the form in which [CP22] uses the lemma: "By Lemma 6.3, the RHS is strictly positive" in its Lemma 6.13, for the facets `F⟨i⟩`, `F₂⟨i⟩`, … of polytopes of one a-type.
- **Strong isomorphism as an equivalence.** "This is a very strong condition which implies that polytopes P and P0 are combinatorially equivalent (have isomorphic face lattices), with the corresponding faces parallel to each other. Being strongly isomorphic is an equivalence relation on polytopes in W, and the equivalence classes of this relation are called a-types." Only the equivalence relation is transcribed: `StronglyIsomorphic.refl`, `.symm`, `.trans`. That the face lattices are isomorphic, and the a-types, are not formalized.
- **Support vectors.** "For a polytope P ∈ A, the support vector hP is given by hP i := suphuhii , xi, the distance to the origin 0 of the supporting hyperplane of P whose normal direction is uhii. Note that the polytope P ∈ A is uniquely determined by the support vector hP . Note also that hP is strictly positive if and only if 0 is contained in the interior of P. Finally, note that support vectors convert Minkowski sum into scalar sum, i.e. haA+bB = a hA + b hB for all a, b ≥ 0." `support K u` is `sSup ((fun x => u ⬝ᵥ x) '' K)`, with no a-type and no list of facet normals: the support vector is the function `u ↦ support K u`. Transcribed: `support_pos_of_mem_interior` ("if"), `support_smul_add_smul` (for `a, b > 0`), and `support_add_singleton`, which [CP22] does not state. Not transcribed: that the support vector determines the polytope; the "only if"; and the cases `a = 0` or `b = 0`, which the proof does not need: it reads the face of the Minkowski sum from `normalFace_smul_add_smul`, which assumes `a, b > 0`.
- **Lemma 6.5.** "**Lemma 6.5** (cf. [Sch14, Lemma 2.4.10]). Let P1, P2 ∈ A be simple strongly isomorphic m-dimensional polytopes. Suppose F1 and F2 are facets of P1 and P2 corresponding to the same normal direction. Then F1 and F2 are simple, strongly isomorphic (m−1)-dimensional polytopes." Its proof: "By definition, the facets of a simple m-dimensional polytope are again simple (m − 1)-dimensional polytopes. It thus suffices to show that F1 and F2 are strongly isomorphic polytopes. Let F′1 and F′2 be faces of F1 and F2 with the same unit normal direction. Then there exists u ∈ Sn−1 , such that F′1 and F′2 are faces of P1 and P2 with the normal direction u. Since P1 and P2 are strongly isomorphic, it then follows that dim F′1 = dim F(P1 , u) = dim F(P2 , u) = dim F′2 , as desired."

  In Lean, "there exists `u`" is `exists_normalFace_normalFace_eq_normalFace` and `normalFace_normalFace` (§XIV.3). `StronglyIsomorphic.face` is the conclusion, for any strongly isomorphic polytopes and any common direction `u`: the proof of [CP22] uses neither simplicity nor that `F₁, F₂` are facets. `StronglyIsomorphic.removeNth_image` is the same after the projection `π_j` to `ℝᵐ`, and `StronglyIsomorphic.facet_removeNth_image` adds that the projected facets have nonempty interior in `ℝᵐ` when `K` has and `F(K, u)` has affine dimension `m`: that is "simple, strongly isomorphic (m−1)-dimensional polytopes" without the simplicity. The facets are "translated into the (m − 1)-dimensional subspace" of [CP22] by deleting a coordinate with `u_j ≠ 0`, a linear identification of the hyperplane with `ℝᵐ` that is not an isometry; the factor `κ_u` below absorbs it.
- **Lemma 6.7 and Lemma 6.8.** "The next lemma relates the volume of a polytope to the volumes of its facets." "(6.5) Vol_m(P) = (1/m) ∑_{i=1}^d (h_P)_{⟨i⟩} Vol_{m−1}(F^{⟨i⟩})." From its proof: "we may assume that the origin 0 is contained in the interior of P. Then P is the union of the pyramids conv(F^{⟨i⟩} ∪ {0}) , 1 ≤ i ≤ d, which have disjoint interiors." These were formalized in Part X (`volume_eq_sum_volume_pyramid`, `volume_pyramid`). "Let P1, . . . , Pm ∈ A. By a slight abuse of notation, we write V(F₁^{⟨i⟩}, . . . , F_{m−1}^{⟨i⟩}) to denote the (m − 1)-dimensional mixed volume of the facets translated into the (m − 1)-dimensional subspace W^{⟨i⟩}." "**Lemma 6.8** (cf. [Sch14, Lemma 5.1.1]). Let m ≥ 1, let A be an a-type of W, and let P1 , . . . , Pm ∈ A. Then (6.7) V(P1 , . . . , Pm ) = (1/m) ∑_{i=1}^{d} (h_{P1})_{⟨i⟩} V(F₂^{⟨i⟩}, . . . , F_m^{⟨i⟩})." The formulas are as printed on p. 19. The Lean statement `mixedVolume_eq_sum_binomLift` is (6.7) for `m + 1` polytopes of which `m + 1 − j` are `K` and `j` are `L`, with the multilinearity of [CP22, §6.1] in each argument applied: the sum over `i ∈ [d]` is a sum over a finite set `U` of nonzero directions with one direction for each pair of faces `(F(K, v), F(L, v))`, `v ≠ 0`; `h_{P₁}⟨i⟩` is `h_K(u)` if the first polytope is `K` and `h_L(u)` if it is `L`; and the `(m)`-dimensional mixed volume of the facets "translated into the (m − 1)-dimensional subspace W⟨i⟩" is `κ_u` times the mixed volume of the facets projected to `ℝᵐ` by deleting the coordinate `j u`, with `κ_u = 1/((m + 1)|det T_u|)` and `T_u x = (⟨u, x⟩, π_{j u} x)` the map of Part X's `volume_pyramid`. For `j ≤ m + 1`,
  `mixedVolume K L j = ∑_{u ∈ U} pyramidConst u (j u) * binomLift m (support K u) (support L u) (W u) j`, where `binomLift m α β W j = ((m + 1 − j) α W j + j β W (j − 1)) / (m + 1)` is `α W(j − 1)` for `j − 1` copies of `L` and `α W(j)` otherwise, divided by `m + 1`, and `W u i` is the `i`-th mixed volume of the two projected faces in `ℝᵐ`. For `j > m + 1` both sides are `0`. [CP22] does not state the two-body form; the passage from (6.7) to it is the multilinearity of [CP22, §6.1] that Part XIII used for homogeneity, in each argument. The proof of [CP22] is by induction on `m` and shows that its right-hand side `U(P1, …, Pm)` is symmetric in its arguments, which identifies it with the mixed volume; in Lean the mixed volumes are already defined by Part X's Minkowski theorem, and `mixedVolume_unique_of_interior` identifies the right-hand side with them.
- **What is not transcribed.** The a-type, simple polytopes, [CP22, Lemmas 6.4, 6.6, 6.9–6.18] and Theorem 6.15; the monotonicity of mixed volumes. [Sch14], which [CP22] follows, was not consulted.

## XIV.3 Proof architecture

The new modules are in `lean/MathProofs/PosetSharedMiddle/ACPP/`; the module table is in `lean/docs/poset-shared-middle-budget.md`.

- **`Support.lean`.** `support_eq_of_isMax` computes the supremum from a maximizer: if `z ∈ K` maximizes `⟨u, ·⟩` on any set `K`, then `h_K(u) = ⟨u, z⟩`, by `le_antisymm (csSup_le …) (le_csSup …)`; `le_support` is `le_csSup` for a compact set. So every point of a face has the value of the support there (`support_eq_of_mem_normalFace`), with no compactness. For compact `K`, `mem_normalFace_iff_support_eq` is Part VIII's `normalFace_eq_sSup`, and `exists_support_eq` takes the point in the face. `support_add_singleton` maximizes `⟨u, ·⟩` on `K + {p}` at `x + p` for a maximizer `x` on `K`. `support_smul_add_smul` takes maximizers `x ∈ F(K, u)`, `y ∈ F(L, u)`: `a • x + b • y ∈ F(a • K + b • L, u)` by `normalFace_smul_add_smul`, and `⟨u, a • x + b • y⟩ = a h_K(u) + b h_L(u)`. `support_pos_of_mem_interior` is `dotProduct_pos_of_mem_normalFace` of Part X. `support_zero` and `support_nonneg_of_zero_mem` use that the supremum of a set of reals is `0` when the set is empty or not bounded above.
- **`Faces.lean`: the face of a face.** `normalFace_normalFace` is the two-inclusion argument for any set: with `h` the common value of `⟨u, ·⟩` on `F(K, u)` and `M` its maximum of `⟨v, ·⟩`, if `⟨v, y⟩ − M < τ(h − ⟨u, y⟩)` for every `y ∈ K` off the face, then a point of `F(F(K, u), v)` maximizes `v + τu` over `K`, because off the face `v + τu` is less than `M + τh`, and a point of `K` that maximizes `v + τu` lies on the face and maximizes `v` on it. `exists_normalFace_normalFace_eq_normalFace` produces such a `τ` for a polytope `K = conv(A)`: `τ = 1 + ∑_{a ∈ A ∖ F(A, u)} |⟨v, a⟩ − M| / (h − ⟨u, a⟩)`, with positive denominators, makes the inequality strict on the generators off the face; by `convexHull_union` and `mem_convexJoin` a point of `K` is `s y₁ + t y₂` with `y₁` in the convex hull of `F(A, u)` and `y₂` in that of its complement, the inequality passes to `y₂`, and `h − ⟨u, y⟩ = t (h − ⟨u, y₂⟩)`; `t = 0` would put `y` on the face. `normalFace_normalFace_of_le` passes from `τ` to any larger `τ′`.
- **Faces of strongly isomorphic polytopes.** In `StronglyIsomorphic.face`, for `u ≠ 0` and `v ≠ 0`, the two `τ` of `K` and `L` are replaced by their maximum, so that `F(F(K, u), v) = F(K, v + τu)` and `F(F(L, u), v) = F(L, v + τu)`. If `v + τu ≠ 0`, strong isomorphism gives the equal dimensions. If `v + τu = 0`, then `F(F(K, u), v) = F(K, 0) = K`, so `F(K, u) = K` and likewise `F(L, u) = L`, and the claim is the strong isomorphism of `K` and `L` in the direction `u`.
- **Projections.** `normalFace_removeNth_image` is the identity `⟨w′, x⟩ = ⟨w, π_j x⟩` for `w′` the vector `w` with a zero inserted at `j` (`Fin.sum_univ_succAbove`): the maximizers correspond. `finrank_vectorSpan_removeNth_image`: `AffineMap.map_vectorSpan` writes the affine hull of `π_j(G)` as the image under `π_j` of that of `G`, and `π_j` is injective on the latter because `π_j(z) = 0` and `⟨u, z⟩ = 0` for `z` in the span of `G − G` give `T z = 0` for `T x = (⟨u, x⟩, π_j x)`, which is injective when `u_j ≠ 0` (`injective_pyramidMap`, from `det_pyramidMap_ne_zero` of Part X). So `LinearMap.finrank_range_of_inj` applies. `StronglyIsomorphic.removeNth_image` combines the two, and `StronglyIsomorphic.facet_removeNth_image` adds the interiors: a projected facet has an affine hull of dimension `m`, the whole of `ℝᵐ`.
- **Interior and facets.** `interior_nonempty_iff_finrank_vectorSpan` is Mathlib's `Convex.interior_nonempty_iff_affineSpan_eq_top` and `AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty`, with the dimension of `⊤`. `finrank_vectorSpan_normalFace_le` projects a face in its hyperplane. `exists_facet_of_mem_interior` argues by contradiction: `volume_eq_sum_volume_pyramid` over one nonzero direction per face, which is not `K` itself because `h_K(u) > 0`; if every face had an affine hull of dimension at most `n − 2`, its linear span would have dimension at most `n − 1`, by `finrank_span_le_finrank_vectorSpan_add_one` (Mathlib's `finrank_vectorSpan_insert_le_set`: adding the origin to a set raises the dimension of the affine hull by at most one); the pyramid `pyramid F = [0, 1] • F` lies in that span (`pyramid_subset_span`), a proper linear subspace, of volume `0` by `Measure.addHaar_submodule`; so `vol(K) = 0`, against `measure_pos_of_nonempty_interior`.
- **`MixedVolume.lean`: the decomposition.** `minkowski_succ_of_centered` had one proof with two cases: the degenerate case, where `K ∪ L` spans a proper subspace and the volume is `0`, which used no induction hypothesis, and the volume identity, which used it for the projected faces. The first is now `volume_smul_add_smul_eq_zero_of_span_ne_top`. The second is `minkowski_succ_decomposition`, whose statement does not mention an induction: for polytopes `K, L ∋ 0` with `-cK ⊆ K`, `-cL ⊆ L` and `span(K ∪ L) = ℝᵐ⁺¹`, a function `j` choosing a coordinate `j u` with `u (j u) ≠ 0`, and nonnegative coefficients `W u` of Minkowski's theorem for the projected faces `π_{j u} F(K, u)`, `π_{j u} F(L, u)`, it produces a finite set `U` of nonzero directions, one for each pair of faces `(F(K, v), F(L, v))` with `v ≠ 0`, such that for `a, b > 0`, `vol(aK + bL) = ∑_{u ∈ U} κ_u · binomForm (m + 1) (binomLift m (support K u) (support L u) (W u)) a b`. Its proof is the former proof of the volume identity, with `W` and `j` as inputs and the support in place of the chosen points of the faces. `minkowski_succ_of_centered` has its former statement and now applies the decomposition to the coefficients of its induction hypothesis, summing the `binomForm`s by `binomForm_sum` and `binomForm_const_mul`. So Minkowski's theorem and everything defined from it are unchanged.
- **`MixedVolumeRecursion.lean`.** `exists_neg_smul_subset_of_mem_interior`: a ball `B(0, ε)` lies in `K`, `K` is bounded by `C + ‖x₀‖`, and `-c x = c(-x)` lies in the ball for `c = ε/(C + ‖x₀‖ + 1)`. `mixedVolume_eq_sum_binomLift` applies the decomposition with `W u := mixedVolume (π_{j u} F(K, u)) (π_{j u} F(L, u))`, whose Minkowski identity is `volume_smul_add_smul_eq_mixedVolume` in `ℝᵐ`; the right-hand side is `binomForm (m + 1) V′ a b` with `V′ j` the `j`-th sum, and `mixedVolume_unique_of_interior` gives `V′ j = mixedVolume K L j` for `j ≤ m + 1`; for larger `j` both vanish (`mixedVolume_eq_zero_of_lt`). `mixedVolume_pos_of_stronglyIsomorphic` is an induction on `n`. For `n = 0` the mixed volume is `1`, by `mixedVolume_unique_of_interior` with `V = 1`. For `n = m + 1`, interior points are translated to the origin (`mixedVolume_add_singleton`, `StronglyIsomorphic.add_singleton`); `exists_facet_of_mem_interior` gives a direction `u*` with `F(K, u*)` of affine dimension `m`; `U` contains `u` with `F(K, u) = F(K, u*)` and `F(L, u) = F(L, u*)`; `StronglyIsomorphic.facet_removeNth_image` makes the two projected facets strongly isomorphic `(m)`-dimensional polytopes of `ℝᵐ`, so their mixed volumes are positive by the induction hypothesis. In the sum of Lemma 6.8 every term is nonnegative, and the term of `u` is positive: `pyramidConst_pos`, `support_pos_of_mem_interior` for `K` and for `L`, and for `j ≤ m + 1` one of `m + 1 − j` and `j` is positive and multiplies a positive mixed volume.

`Main.lean` only imports the three modules. No earlier proof is altered, and no headline theorem is added.

## XIV.4 Fresh build and independent kernel replay

The 63-module import closure was compiled from `9986f963d1986e0082f0b78cf93db916f7b122b8` into a new empty directory, with `dirty=0` for Lean sources outside `lean/docs`. Each compile used:

```
$ systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 \
    env LEAN_PATH=<toolchain lib>:<Mathlib and dependencies>:<fresh14> \
    lean -DwarningAsError=true -R . -o <fresh14>/<module>.olean \
       -i <fresh14>/<module>.ilean <source>.lean
```

The fresh log runs from `2026-12-11T18:17:05Z` to `2026-12-11T18:18:57Z` and records 63 oleans (SHA-256 `08ecb5778f1158e097afcc6d56a9a6132f2b3d95c8f02713f9ba392177c2d494`). Every module was replayed with `leanchecker` under `MemoryMax=4G`, from `2026-12-11T18:19:37Z` to `2026-12-11T18:21:02Z` (log SHA-256 `6becb5cac872cb274568639365648c17106f38deeee9a6d0c043f87d0a4b24de`). **B** is compile and **R** independent replay; times are seconds. Paths below abbreviate `MathProofs/PosetSharedMiddle/` except for `PosetPairShuffle`.

| Module | B exit | R exit | B wall | R wall |
|---|---:|---:|---:|---:|
| `Statement` | 0 | 0 | 1.01 | 1.22 |
| `PosetPairShuffle` | 0 | 0 | 1.68 | 1.50 |
| `Extension` | 0 | 0 | 1.33 | 1.32 |
| `Imposed` | 0 | 0 | 1.37 | 1.33 |
| `Chain` | 0 | 0 | 1.82 | 1.36 |
| `Binomial` | 0 | 0 | 1.34 | 1.19 |
| `SharedMiddle` | 0 | 0 | 1.31 | 1.32 |
| `MarkedPath` | 0 | 0 | 1.42 | 1.32 |
| `FirstVertex` | 0 | 0 | 1.26 | 1.30 |
| `Margin` | 0 | 0 | 1.03 | 1.07 |
| `Balance` | 0 | 0 | 1.31 | 1.31 |
| `ACPP/Expect` | 0 | 0 | 1.45 | 1.34 |
| `ACPP/Packed` | 0 | 0 | 4.69 | 1.24 |
| `ACPP/Defs` | 0 | 0 | 1.39 | 1.34 |
| `ACPP/Swap` | 0 | 0 | 1.58 | 1.39 |
| `ACPP/Component` | 0 | 0 | 1.58 | 1.44 |
| `ACPP/CaseD` | 0 | 0 | 3.67 | 1.56 |
| `ACPP/Dual` | 0 | 0 | 1.36 | 1.34 |
| `ACPP/Structure` | 0 | 0 | 1.62 | 1.42 |
| `ACPP/ChooseTriple` | 0 | 0 | 2.17 | 1.43 |
| `ACPP/Displacement` | 0 | 0 | 2.55 | 1.56 |
| `ACPP/Theorem13` | 0 | 0 | 1.47 | 1.35 |
| `ACPP/CaseA` | 0 | 0 | 1.63 | 1.37 |
| `ACPP/PackedMono` | 0 | 0 | 3.53 | 1.46 |
| `ACPP/CaseC` | 0 | 0 | 2.60 | 1.45 |
| `ACPP/CaseDIneq` | 0 | 0 | 3.98 | 2.23 |
| `ACPP/ListExt` | 0 | 0 | 0.89 | 0.96 |
| `ACPP/Fishburn` | 0 | 0 | 1.93 | 1.25 |
| `ACPP/Positions` | 0 | 0 | 1.14 | 1.08 |
| `ACPP/LinExtList` | 0 | 0 | 0.98 | 1.07 |
| `ACPP/CrossProduct` | 0 | 0 | 1.54 | 1.37 |
| `ACPP/LogConcave` | 0 | 0 | 1.12 | 1.05 |
| `ACPP/CaseBIneq` | 0 | 0 | 3.65 | 1.29 |
| `ACPP/Shift` | 0 | 0 | 1.49 | 1.46 |
| `ACPP/PairSeq` | 0 | 0 | 1.82 | 1.61 |
| `ACPP/Promotion` | 0 | 0 | 1.46 | 1.41 |
| `ACPP/Lemma23` | 0 | 0 | 1.65 | 1.47 |
| `ACPP/KSSeq` | 0 | 0 | 1.07 | 1.32 |
| `ACPP/PackingSeq` | 0 | 0 | 2.42 | 1.24 |
| `ACPP/Packing` | 0 | 0 | 1.35 | 1.34 |
| `ACPP/CaseB` | 0 | 0 | 1.87 | 1.43 |
| `ACPP/KahnLinialSeq` | 0 | 0 | 1.37 | 1.13 |
| `ACPP/KahnLinial` | 0 | 0 | 1.30 | 1.30 |
| `ACPP/AlexandrovFenchel` | 0 | 0 | 1.09 | 1.23 |
| `ACPP/ChainVolume` | 0 | 0 | 1.51 | 1.25 |
| `ACPP/OrderSlice` | 0 | 0 | 1.11 | 1.09 |
| `ACPP/SliceVolume` | 0 | 0 | 2.02 | 1.46 |
| `ACPP/Subdivision` | 0 | 0 | 1.28 | 1.14 |
| `ACPP/StronglyIsomorphic` | 0 | 0 | 1.49 | 1.31 |
| `ACPP/SlicePolytope` | 0 | 0 | 1.55 | 1.39 |
| `ACPP/KahnSaks` | 0 | 0 | 1.82 | 1.40 |
| `ACPP/PrekopaLeindler` | 0 | 0 | 1.45 | 1.26 |
| `ACPP/Cavalieri` | 0 | 0 | 1.16 | 1.23 |
| `ACPP/BrunnMinkowski` | 0 | 0 | 1.94 | 1.28 |
| `ACPP/MinkowskiQuadratic` | 0 | 0 | 2.28 | 1.35 |
| `ACPP/PolytopeFace` | 0 | 0 | 2.16 | 1.24 |
| `ACPP/Pyramid` | 0 | 0 | 1.66 | 1.33 |
| `ACPP/Support` | 0 | 0 | 1.21 | 1.29 |
| `ACPP/Faces` | 0 | 0 | 2.38 | 1.38 |
| `ACPP/MixedVolume` | 0 | 0 | 2.11 | 1.53 |
| `ACPP/MixedVolumeRecursion` | 0 | 0 | 1.65 | 1.34 |
| `ACPP/Hyperbolic` | 0 | 0 | 2.24 | 1.38 |
| `Main` | 0 | 0 | 1.36 | 1.39 |

The largest fresh RSS was 3.76 GB (3760964 KB) and the largest replay RSS 3.32 GB (3317652 KB). No module log has a warning or error. The machine is shared with the #140 lane, whose `CheckAll.lean` ran during the first part of this tranche; the gate of `run14.sh` waits before each step but does not stop another lane's build once a step has begun. A first run of the sequence is not the one recorded: the scratch copy of `build.sh` of this tranche had a fixed output directory, so that the 63 compiles, all of exit 0, wrote their oleans into the scratch tree `out` and none into the empty directory, the count at the end of the log was `0 oleans`, and the replay failed for every module with `Could not find any oleans for`. The copy now takes its output directory from the environment, as the tranche-13 script did; the whole sequence was rerun from the start, and everything in this Part is from the rerun. The nonexistent-module control exits 1 with `Could not find any oleans for: MathProofs.PosetSharedMiddle.NoSuchModule`.

## XIV.5 Axiom audit

`Audit318n.lean` (Appendix AL, SHA-256 `00b5072eb648c55a615049bffc0e90333a5f66cb5c07b18329c221d67e0b2699`) prints axioms for the 49 new declarations and the 256 of Parts XII–XIII, checks the new theorem types, and prints the new definition. It ran against the fresh oleans with:

```
$ systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 \
    env LEAN_PATH=<toolchain lib>:<Mathlib and dependencies>:<fresh14> lean Audit318n.lean
```

Exit 0 (1.90 s, 3,747,608 KB). Full output SHA-256 `846251fe8bfbd3d10c8ab17672721a5298525f4ebe56719519c3fc209746e641`. All 305 reports have only `propext`, `Classical.choice` and `Quot.sound`. The other 256 reports are those printed in §§XII.5 and XIII.5. The 49 new axiom reports are:

```
'PosetSharedMiddle.StronglyIsomorphic.refl' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.StronglyIsomorphic.symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.StronglyIsomorphic.trans' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.volume_smul_add_smul_eq_zero_of_span_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.minkowski_succ_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.support' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.le_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.support_eq_of_isMax' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.support_eq_of_mem_normalFace' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.mem_normalFace_iff_support_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.mem_normalFace_of_support_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.exists_support_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.support_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.support_add_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.support_nonneg_of_zero_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.support_smul_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.support_pos_of_mem_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.dotProduct_eq_of_mem_normalFace' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.normalFace_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.convex_dotProduct_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.dotProduct_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.mem_normalFace_of_dotProduct_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.normalFace_normalFace' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.normalFace_normalFace_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.exists_normalFace_normalFace_eq_normalFace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.StronglyIsomorphic.face' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.dotProduct_eq_zero_of_mem_vectorSpan' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.normalFace_removeNth_image' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.injective_pyramidMap' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.finrank_vectorSpan_removeNth_image' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.StronglyIsomorphic.removeNth_image' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.finrank_vectorSpan_removeNth_image_normalFace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.interior_nonempty_iff_finrank_vectorSpan' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.finrank_fin_fun' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.interior_nonempty_iff_finrank_vectorSpan_fin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.interior_nonempty_of_finrank_vectorSpan' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.span_eq_top_of_interior_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.interior_nonempty_of_volume_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.finrank_vectorSpan_normalFace_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.finrank_span_le_finrank_vectorSpan_add_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.pyramid_subset_span' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.exists_facet_of_mem_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.exists_facet_removeNth_image_of_mem_interior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.interior_removeNth_image_normalFace_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.StronglyIsomorphic.facet_removeNth_image' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.exists_neg_smul_subset_of_mem_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.mixedVolume_eq_zero_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.mixedVolume_eq_sum_binomLift' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.mixedVolume_pos_of_stronglyIsomorphic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The new type and definition output is:

```
@StronglyIsomorphic.refl : ∀ {ι : Type u_1} [inst : Fintype ι] (K : Set (ι → ℝ)), StronglyIsomorphic K K
@StronglyIsomorphic.symm : ∀ {ι : Type u_1} [inst : Fintype ι] {K L : Set (ι → ℝ)},
  StronglyIsomorphic K L → StronglyIsomorphic L K
@StronglyIsomorphic.trans : ∀ {ι : Type u_1} [inst : Fintype ι] {K L M : Set (ι → ℝ)},
  StronglyIsomorphic K L → StronglyIsomorphic L M → StronglyIsomorphic K M
@volume_smul_add_smul_eq_zero_of_span_ne_top : ∀ {n : ℕ} {K L : Set (Fin n → ℝ)},
  Submodule.span ℝ (K ∪ L) ≠ ⊤ → ∀ (a b : ℝ), MeasureTheory.volume (a • K + b • L) = 0
@minkowski_succ_decomposition : ∀ {m : ℕ} (j : (Fin (m + 1) → ℝ) → Fin (m + 1)),
  (∀ (u : Fin (m + 1) → ℝ), u ≠ 0 → u (j u) ≠ 0) →
    ∀ {K L : Set (Fin (m + 1) → ℝ)},
      IsPolytope K →
        IsPolytope L →
          0 ∈ K →
            0 ∈ L →
              ∀ {c : ℝ},
                0 < c →
                  (∀ x ∈ K, -(c • x) ∈ K) →
                    (∀ x ∈ L, -(c • x) ∈ L) →
                      Submodule.span ℝ (K ∪ L) = ⊤ →
                        ∀ (W : (Fin (m + 1) → ℝ) → ℕ → ℝ),
                          (∀ (u : Fin (m + 1) → ℝ) (i : ℕ), 0 ≤ W u i) →
                            (∀ (u : Fin (m + 1) → ℝ) (a b : ℝ),
                                0 < a →
                                  0 < b →
                                    MeasureTheory.volume
                                        (a • (j u).removeNth '' normalFace K u +
                                          b • (j u).removeNth '' normalFace L u) =
                                      ENNReal.ofReal (binomForm m (W u) a b)) →
                              ∃ U,
                                (∀ u ∈ U, u ≠ 0) ∧
                                  (∀ (v : Fin (m + 1) → ℝ),
                                      v ≠ 0 →
                                        ∃ u ∈ U, normalFace K v = normalFace K u ∧ normalFace L v = normalFace L u) ∧
                                    ∀ (a b : ℝ),
                                      0 < a →
                                        0 < b →
                                          MeasureTheory.volume (a • K + b • L) =
                                            ENNReal.ofReal
                                              (∑ u ∈ U,
                                                pyramidConst u (j u) *
                                                  binomForm (m + 1) (binomLift m (support K u) (support L u) (W u)) a b)
@le_support : ∀ {ι : Type u_1} [inst : Fintype ι] {K : Set (ι → ℝ)},
  IsCompact K → ∀ {u x : ι → ℝ}, x ∈ K → u ⬝ᵥ x ≤ support K u
@support_eq_of_isMax : ∀ {ι : Type u_1} [inst : Fintype ι] {K : Set (ι → ℝ)} {u z : ι → ℝ},
  z ∈ K → (∀ y ∈ K, u ⬝ᵥ y ≤ u ⬝ᵥ z) → support K u = u ⬝ᵥ z
@support_eq_of_mem_normalFace : ∀ {ι : Type u_1} [inst : Fintype ι] {K : Set (ι → ℝ)} {u x : ι → ℝ},
  x ∈ normalFace K u → u ⬝ᵥ x = support K u
@mem_normalFace_iff_support_eq : ∀ {ι : Type u_1} [inst : Fintype ι] {K : Set (ι → ℝ)},
  IsCompact K → ∀ (u x : ι → ℝ), x ∈ normalFace K u ↔ x ∈ K ∧ u ⬝ᵥ x = support K u
@mem_normalFace_of_support_eq : ∀ {ι : Type u_1} [inst : Fintype ι] {K : Set (ι → ℝ)},
  IsCompact K → ∀ {u x : ι → ℝ}, x ∈ K → u ⬝ᵥ x = support K u → x ∈ normalFace K u
@exists_support_eq : ∀ {ι : Type u_1} [inst : Fintype ι] {K : Set (ι → ℝ)},
  IsCompact K → K.Nonempty → ∀ (u : ι → ℝ), ∃ x ∈ K, u ⬝ᵥ x = support K u
@support_zero : ∀ {ι : Type u_1} [inst : Fintype ι] (K : Set (ι → ℝ)), support K 0 = 0
@support_add_singleton : ∀ {ι : Type u_1} [inst : Fintype ι] {K : Set (ι → ℝ)},
  IsCompact K → K.Nonempty → ∀ (p u : ι → ℝ), support (K + {p}) u = support K u + u ⬝ᵥ p
@support_nonneg_of_zero_mem : ∀ {ι : Type u_1} [inst : Fintype ι] {K : Set (ι → ℝ)},
  0 ∈ K → ∀ (u : ι → ℝ), 0 ≤ support K u
@support_smul_add_smul : ∀ {ι : Type u_1} [inst : Fintype ι] {K L : Set (ι → ℝ)},
  IsCompact K →
    K.Nonempty →
      IsCompact L →
        L.Nonempty →
          ∀ (u : ι → ℝ) {a b : ℝ}, 0 < a → 0 < b → support (a • K + b • L) u = a * support K u + b * support L u
@support_pos_of_mem_interior : ∀ {ι : Type u_1} [inst : Fintype ι] {K : Set (ι → ℝ)},
  IsCompact K → K.Nonempty → 0 ∈ interior K → ∀ {u : ι → ℝ}, u ≠ 0 → 0 < support K u
@dotProduct_eq_of_mem_normalFace : ∀ {ι : Type u_1} [inst : Fintype ι] {K : Set (ι → ℝ)} {u x y : ι → ℝ},
  x ∈ normalFace K u → y ∈ normalFace K u → u ⬝ᵥ x = u ⬝ᵥ y
@normalFace_zero : ∀ {ι : Type u_1} [inst : Fintype ι] (K : Set (ι → ℝ)), normalFace K 0 = K
@convex_dotProduct_lt : ∀ {ι : Type u_1} [inst : Fintype ι] (u : ι → ℝ) (c : ℝ), Convex ℝ {x | u ⬝ᵥ x < c}
@dotProduct_add_smul : ∀ {ι : Type u_1} [inst : Fintype ι] (v w : ι → ℝ) (τ : ℝ) (x : ι → ℝ),
  (v + τ • w) ⬝ᵥ x = v ⬝ᵥ x + τ * w ⬝ᵥ x
@mem_normalFace_of_dotProduct_eq : ∀ {ι : Type u_1} [inst : Fintype ι] {K : Set (ι → ℝ)} {u : ι → ℝ} {h : ℝ}
  {x y : ι → ℝ}, x ∈ normalFace K u → u ⬝ᵥ x = h → y ∈ K → u ⬝ᵥ y = h → y ∈ normalFace K u
@normalFace_normalFace : ∀ {ι : Type u_1} [inst : Fintype ι] {K : Set (ι → ℝ)} {u v : ι → ℝ} {h M τ : ℝ},
  (∀ x ∈ normalFace K u, u ⬝ᵥ x = h) →
    (∃ x ∈ normalFace K u, v ⬝ᵥ x = M ∧ ∀ y ∈ normalFace K u, v ⬝ᵥ y ≤ M) →
      (∀ x ∈ K, u ⬝ᵥ x < h → v ⬝ᵥ x - M < τ * (h - u ⬝ᵥ x)) → normalFace (normalFace K u) v = normalFace K (v + τ • u)
@normalFace_normalFace_of_le : ∀ {ι : Type u_1} [inst : Fintype ι] {K : Set (ι → ℝ)} {u v : ι → ℝ} {h M τ τ' : ℝ},
  τ ≤ τ' →
    (∀ x ∈ normalFace K u, u ⬝ᵥ x = h) →
      (∃ x ∈ normalFace K u, v ⬝ᵥ x = M ∧ ∀ y ∈ normalFace K u, v ⬝ᵥ y ≤ M) →
        (∀ x ∈ K, u ⬝ᵥ x < h → v ⬝ᵥ x - M < τ * (h - u ⬝ᵥ x)) →
          normalFace (normalFace K u) v = normalFace K (v + τ' • u)
@exists_normalFace_normalFace_eq_normalFace : ∀ {ι : Type u_1} [inst : Fintype ι] {K : Set (ι → ℝ)},
  IsPolytope K →
    ∀ (u v : ι → ℝ), ∃ τ, 0 ≤ τ ∧ ∀ (τ' : ℝ), τ ≤ τ' → normalFace (normalFace K u) v = normalFace K (v + τ' • u)
@StronglyIsomorphic.face : ∀ {ι : Type u_1} [inst : Fintype ι] {K L : Set (ι → ℝ)},
  StronglyIsomorphic K L →
    IsPolytope K → IsPolytope L → ∀ (u : ι → ℝ), StronglyIsomorphic (normalFace K u) (normalFace L u)
@dotProduct_eq_zero_of_mem_vectorSpan : ∀ {ι : Type u_1} [inst : Fintype ι] {G : Set (ι → ℝ)} {u : ι → ℝ} {c : ℝ},
  (∀ x ∈ G, u ⬝ᵥ x = c) → ∀ z ∈ vectorSpan ℝ G, u ⬝ᵥ z = 0
@normalFace_removeNth_image : ∀ {m : ℕ} (j : Fin (m + 1)) (F : Set (Fin (m + 1) → ℝ)) (w : Fin m → ℝ),
  normalFace (j.removeNth '' F) w = j.removeNth '' normalFace F (j.insertNth 0 w)
@injective_pyramidMap : ∀ {m : ℕ} {u : Fin (m + 1) → ℝ} {j : Fin (m + 1)},
  u j ≠ 0 → Function.Injective ⇑(pyramidMap u j)
@finrank_vectorSpan_removeNth_image : ∀ {m : ℕ} {j : Fin (m + 1)} {u : Fin (m + 1) → ℝ},
  u j ≠ 0 →
    ∀ {G : Set (Fin (m + 1) → ℝ)},
      G.Nonempty →
        ∀ {c : ℝ},
          (∀ x ∈ G, u ⬝ᵥ x = c) →
            Module.finrank ℝ ↥(vectorSpan ℝ (j.removeNth '' G)) = Module.finrank ℝ ↥(vectorSpan ℝ G)
@StronglyIsomorphic.removeNth_image : ∀ {m : ℕ} {K L : Set (Fin (m + 1) → ℝ)},
  StronglyIsomorphic K L →
    IsPolytope K →
      IsPolytope L →
        ∀ (u : Fin (m + 1) → ℝ) {j : Fin (m + 1)},
          u j ≠ 0 → StronglyIsomorphic (j.removeNth '' normalFace K u) (j.removeNth '' normalFace L u)
@finrank_vectorSpan_removeNth_image_normalFace : ∀ {m : ℕ} {K : Set (Fin (m + 1) → ℝ)},
  IsCompact K →
    K.Nonempty →
      ∀ (u : Fin (m + 1) → ℝ) {j : Fin (m + 1)},
        u j ≠ 0 →
          Module.finrank ℝ ↥(vectorSpan ℝ (j.removeNth '' normalFace K u)) =
            Module.finrank ℝ ↥(vectorSpan ℝ (normalFace K u))
@interior_nonempty_iff_finrank_vectorSpan : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Set E},
  Convex ℝ K → K.Nonempty → ((interior K).Nonempty ↔ Module.finrank ℝ ↥(vectorSpan ℝ K) = Module.finrank ℝ E)
finrank_fin_fun : ∀ (n : ℕ), Module.finrank ℝ (Fin n → ℝ) = n
@interior_nonempty_iff_finrank_vectorSpan_fin : ∀ {n : ℕ} {K : Set (Fin n → ℝ)},
  Convex ℝ K → K.Nonempty → ((interior K).Nonempty ↔ Module.finrank ℝ ↥(vectorSpan ℝ K) = n)
@interior_nonempty_of_finrank_vectorSpan : ∀ {n : ℕ} {K : Set (Fin n → ℝ)},
  IsPolytope K → Module.finrank ℝ ↥(vectorSpan ℝ K) = n → (interior K).Nonempty
@span_eq_top_of_interior_nonempty : ∀ {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Set E}, Convex ℝ K → K.Nonempty → (interior K).Nonempty → Submodule.span ℝ K = ⊤
@interior_nonempty_of_volume_pos : ∀ {n : ℕ} {K : Set (Fin n → ℝ)},
  IsPolytope K → 0 < MeasureTheory.volume K → (interior K).Nonempty
@finrank_vectorSpan_normalFace_le : ∀ {n : ℕ} {K : Set (Fin n → ℝ)},
  Convex ℝ K →
    IsCompact K → K.Nonempty → ∀ {u : Fin n → ℝ}, u ≠ 0 → Module.finrank ℝ ↥(vectorSpan ℝ (normalFace K u)) ≤ n - 1
@finrank_span_le_finrank_vectorSpan_add_one : ∀ {ι : Type u_1} [Fintype ι] {F : Set (ι → ℝ)},
  Module.finrank ℝ ↥(Submodule.span ℝ F) ≤ Module.finrank ℝ ↥(vectorSpan ℝ F) + 1
@pyramid_subset_span : ∀ {E : Type u_1} [inst : AddCommGroup E] [inst_1 : Module ℝ E] {F : Set E},
  pyramid F ⊆ ↑(Submodule.span ℝ F)
@exists_facet_of_mem_interior : ∀ {n : ℕ} {K : Set (Fin n → ℝ)},
  1 ≤ n → IsPolytope K → 0 ∈ interior K → ∃ u, u ≠ 0 ∧ Module.finrank ℝ ↥(vectorSpan ℝ (normalFace K u)) = n - 1
@exists_facet_removeNth_image_of_mem_interior : ∀ {m : ℕ} {K : Set (Fin (m + 1) → ℝ)},
  IsPolytope K → 0 ∈ interior K → ∃ u j, u ≠ 0 ∧ u j ≠ 0 ∧ (interior (j.removeNth '' normalFace K u)).Nonempty
@interior_removeNth_image_normalFace_nonempty : ∀ {m : ℕ} {K : Set (Fin (m + 1) → ℝ)},
  IsPolytope K →
    ∀ {u : Fin (m + 1) → ℝ},
      Module.finrank ℝ ↥(vectorSpan ℝ (normalFace K u)) = m →
        ∀ {j : Fin (m + 1)}, u j ≠ 0 → (interior (j.removeNth '' normalFace K u)).Nonempty
@StronglyIsomorphic.facet_removeNth_image : ∀ {m : ℕ} {K L : Set (Fin (m + 1) → ℝ)},
  StronglyIsomorphic K L →
    IsPolytope K →
      IsPolytope L →
        (interior K).Nonempty →
          ∀ {u : Fin (m + 1) → ℝ},
            Module.finrank ℝ ↥(vectorSpan ℝ (normalFace K u)) = m →
              ∀ {j : Fin (m + 1)},
                u j ≠ 0 →
                  StronglyIsomorphic (j.removeNth '' normalFace K u) (j.removeNth '' normalFace L u) ∧
                    (interior (j.removeNth '' normalFace K u)).Nonempty ∧
                      (interior (j.removeNth '' normalFace L u)).Nonempty
@exists_neg_smul_subset_of_mem_interior : ∀ {n : ℕ} {K : Set (Fin n → ℝ)},
  IsPolytope K → 0 ∈ interior K → ∃ c, 0 < c ∧ ∀ x ∈ K, -(c • x) ∈ K
@mixedVolume_eq_zero_of_lt : ∀ {n : ℕ} {K L : Set (Fin n → ℝ)} {i : ℕ}, n < i → mixedVolume K L i = 0
@mixedVolume_eq_sum_binomLift : ∀ {m : ℕ} (j : (Fin (m + 1) → ℝ) → Fin (m + 1)),
  (∀ (u : Fin (m + 1) → ℝ), u ≠ 0 → u (j u) ≠ 0) →
    ∀ {K L : Set (Fin (m + 1) → ℝ)},
      IsPolytope K →
        IsPolytope L →
          0 ∈ interior K →
            0 ∈ interior L →
              ∃ U,
                (∀ u ∈ U, u ≠ 0) ∧
                  (∀ (v : Fin (m + 1) → ℝ),
                      v ≠ 0 → ∃ u ∈ U, normalFace K v = normalFace K u ∧ normalFace L v = normalFace L u) ∧
                    ∀ (i : ℕ),
                      mixedVolume K L i =
                        ∑ u ∈ U,
                          pyramidConst u (j u) *
                            binomLift m (support K u) (support L u)
                              (fun i =>
                                mixedVolume ((j u).removeNth '' normalFace K u) ((j u).removeNth '' normalFace L u) i)
                              i
mixedVolume_pos_of_stronglyIsomorphic : ∀ (n : ℕ) (K L : Set (Fin n → ℝ)),
  IsPolytope K →
    IsPolytope L →
      (interior K).Nonempty → (interior L).Nonempty → StronglyIsomorphic K L → ∀ i ≤ n, 0 < mixedVolume K L i
def PosetSharedMiddle.support.{u_1} : {ι : Type u_1} → [Fintype ι] → Set (ι → ℝ) → (ι → ℝ) → ℝ :=
fun {ι} [Fintype ι] K u => sSup ((fun x => u ⬝ᵥ x) '' K)
```

## XIV.6 Forbidden constructs and declaration names

Searches on the final sources found no `sorry`, `admit` or `native_decide`, no declaration beginning `axiom`, `unsafe`, `@[implemented_by` or `@[extern`, and no `set_option` in `ACPP/Support.lean`, `ACPP/Faces.lean`, `ACPP/MixedVolumeRecursion.lean`, `ACPP/MixedVolume.lean` or `ACPP/StronglyIsomorphic.lean`. The same scans cover `PosetPairShuffle.lean` as in Part XII.

The root-name check now covers 928 declarations. `gen_names.py` exits 0; `Clash.lean` exits 0. They print:

```
gen_names exit=0 lines=928 sha256=7a0b9c3794df1a3ba03fc7b643319a4a32a388b17f2618591eabb29d07eee930
ROOT CLASH: DependsOn Statement.lean
checked 928 names
wall=1.51 s maxrss=3716980 KB
```

The only match is the pre-existing `DependsOn`, as in every earlier tranche; none of the 49 new names clashes at root. Among them `support`, `le_support` and `normalFace_zero` are short names that a later Mathlib could grow: the check will catch that.

## XIV.7 Negative control

`Neg318n.lean` (Appendix AM, SHA-256 `4670ed3fafd385469d0d641f31ad58330c242c9bcea0543f6911741ecbbd3586`) is `Neg318m.lean` unchanged: it postulates the unit-volume hypothesis as an axiom and separately proves it with `sorry`, deriving `Headline` from each. Same command as §XIV.5; exit 0 (1.16 s, 3,719,128 KB). Output SHA-256 `da2ee4a283271a8c940de775476481068103195f3062a0dde7972b2884b8cd1b`:

```
Neg318n.lean:6:8: warning: declaration uses `sorry`
'neg_headline' depends on axioms: [neg_alexandrovFenchelMVInnerLowerUnitVolume, propext, Classical.choice, Quot.sound]
'neg_headline_sorry' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_alexandrovFenchelMixedVolumeInnerLowerUnitVolume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

The conditional proof itself has neither the custom axiom nor `sorryAx`; either insertion is visible transitively in the headline.

## XIV.8 Continuous integration

The Lean and paper commit `9986f963d` has three runs, one for each push and one for the pull request. The PR remains draft and MERGEABLE.

| Commit | Event | Run | Conclusion | Created → completed (UTC) |
|---|---|---|---|---|
| `9986f963d` | push (WIP branch `lane/math-verify-318-wip-20261210`) | [48843771401](https://github.com/derekblair/math-proofs/actions/runs/48843771401) | success | 2026-12-11 18:07:13 → 18:09:41 |
| `9986f963d` | push (PR branch `brian/poset-shared-middle-budget-20261207`) | [48843776993](https://github.com/derekblair/math-proofs/actions/runs/48843776993) | success | 2026-12-11 18:07:14 → 18:27:04 |
| `9986f963d` | pull_request | [48843786790](https://github.com/derekblair/math-proofs/actions/runs/48843786790) | success | 2026-12-11 18:07:17 → 18:27:52 |

All three logs were downloaded and checked with `logcheck8.py` and `notice_check.py` (the scripts of the earlier Parts' appendices, unchanged). Each ended `Build completed successfully (18652 jobs).` and has no `declaration uses 'sorry'`, no `error:` and no unexpected message on a PR file. The only other PR-file messages are the two standard-axiom `info` lines of `PosetPairShuffle.lean` and the module-system notice on exactly the 33 PR modules that import Mathlib directly (`notice: 33; direct Mathlib importers: 33; equal: True`), one more than in Part XIII because `ACPP/Faces.lean` imports Mathlib; `ACPP/Support.lean` and `ACPP/MixedVolumeRecursion.lean` import PR modules only.

The run for the push to the PR branch and the pull-request run compiled all 63 modules and replayed none (`built: 63; replayed: 0; no line: 0`). The run for the push to the WIP branch, which completed in two and a half minutes, restored a Lake cache: it compiled the eleven modules whose sources or imports had changed (`ACPP.StronglyIsomorphic`, `ACPP.PolytopeFace`, `ACPP.Pyramid`, `ACPP.Support`, `ACPP.Faces`, `ACPP.MinkowskiQuadratic`, `ACPP.SlicePolytope`, `ACPP.KahnSaks`, `ACPP.MixedVolume`, `ACPP.MixedVolumeRecursion` and `Main`), replayed 27 from the cache and listed no line for 25 (`built: 11; replayed: 27; no line: 25`). Its success alone would therefore not have shown that the other 52 modules still compile; the other two runs do, and the fresh build and replay of §XIV.4 are a third complete pass. No workflow file differs from `8dbe8d2a6`.

## XIV.9 Mathlib

The pinned Mathlib is unchanged. Its full source at commit `56a005855ea17e0b0958f73ec801ae140b0a1679` is the tarball of Part XIII (24,000,184 bytes). Over it, the phrase "support function" occurs in two files, `Algebra/Polynomial/Derivative.lean` and `Data/TypeVec.lean`, for other notions; "facet" in two, `LinearAlgebra/AffineSpace/Simplex/Centroid.lean` and `Analysis/Convex/SimplicialComplex/Basic.lean`, for simplicial complexes; "polytope" in four; "mixed volume" in none. So `support` is defined in `Support.lean`.

What the new modules take from Mathlib. From `Analysis/Normed/Affine/AddTorsorBases.lean`: `Convex.interior_nonempty_iff_affineSpan_eq_top`. From `LinearAlgebra/AffineSpace/AffineSubspace/Defs.lean`: `AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty`. From `LinearAlgebra/AffineSpace/FiniteDimensional.lean`: `finrank_vectorSpan_insert_le_set`. From `Analysis/Convex/Join.lean`: `convexHull_union`, `mem_convexJoin`. From `MeasureTheory/Measure/Lebesgue/EqHaar.lean`: `Measure.addHaar_submodule`, `Measure.addHaar_affineSubspace`. From `MeasureTheory/Measure/OpenPos.lean`: `measure_pos_of_nonempty_interior`. Also `Submodule.span_induction`, `LinearMap.finrank_range_of_inj`, `AffineMap.map_vectorSpan`, `Function.invFunOn` and `Fin.sum_univ_succAbove`. Mathlib still has no mixed volumes, no Alexandrov–Fenchel inequality and no normal fans (§§VII.9, XII.9, XIII.9).

The oleans compiled against are those of the earlier lanes' package directory (`LEAN_PATH` above), witnessed as in Part XIII by the API and by CI (§XIV.8).

## XIV.10 Paper and `CONTENTS.md`

Section 20 is new: the support function (Lemma 20.1), the face of a face (Theorem 20.2), projections (Lemma 20.3), the faces of strongly isomorphic polytopes (Corollary 20.4, [CP22, Lemma 6.5]), interior and facets (Lemma 20.5, Theorem 20.6), the mixed volume recursion (Theorem 20.7, [CP22, Lemma 6.8]) and positivity (Theorem 20.8, [CP22, Lemma 6.3]), with a statement that none of it is applied to the inequality. The remark that precedes Section 19 now cites Theorems 20.7 and 20.8 for two polytopes and says that the hypothesis is not reduced further. The list of results gains an item, "What Lean proves" a fifteenth part, the Lean table seven rows, and "What is not claimed" the transcription of Section 20 and the parts of [CP22, §§6.2–6.5] that are still missing. The bibliography is unchanged. `CONTENTS.md` names the new declarations and says that the hypothesis has not been reduced further.

Built offline with Tectonic 0.17.0 as in Part XIII:

```
$ SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --untrusted --keep-logs paper.tex
```

Exit 0, 43 pages. The first build had an underfull and an overfull line in the headings of Lemma 20.3 and Corollary 20.4, around the long Lean names; the names were moved into the statements. The final output has no `LaTeX Warning`, underfull or overfull box. A second build in a separate directory produced a byte-identical PDF (`cmp -s` exit 0). `paper.tex` SHA-256 `b8cf9e0cad7e735a1575d23e4a795cafc5ee59442bd535af9eef56375f8f9f02`; `paper.pdf` SHA-256 `201a96f2c338558482d9118462d2383d23793b965a4baf36bde94d3e93d66d12`. The source is ASCII.

Pages 3, 29, 32, 33, 34, 35, 40 and 41 were rendered at 70 dpi and read. The new item of the list of results is on p. 3, the changed remark on p. 29, Section 20 on pp. 32–35, its rows of the Lean table on p. 40 and the first bullet of "What is not claimed" on p. 41. No text runs into the margins.

`paper_names.py` generated 307 checks (`Paper318n.lean`, SHA-256 `05ec9c9bfc22affc724a64dbc5c6d6671a27ec461635637ea06e77e29816a16e`). Against the fresh oleans, exit 0 (1.59 s, 3,732,412 KB): 305 names report only `propext`, `Classical.choice` and `Quot.sound`, while `Imposed`, `F_four` report no axioms. Output SHA-256 `1024399d9e9c4bb821757ed03ac40d562084da11510817ec7ce4209615db90fb`. The Mathlib names outside the namespace are set in `\texttt`, not `\lean`, as in Part XIII.

## XIV.11 The exact remaining gap

The sufficient hypothesis is unchanged, `AlexandrovFenchelMixedVolumeInnerLowerUnitVolume`: for every `n ≥ 1`, all strongly isomorphic polytopes `K, L ⊆ ℝⁿ` with `0 ∈ interior K`, `0 ∈ interior L`, `vol(K) = 1` and `vol(L) = 1`, and every `2 ≤ i` with `2i ≤ n`,

```
mixedVolume K L (i-1) * mixedVolume K L (i+1) ≤ mixedVolume K L i ^ 2.
```

The hypothesis was neither discharged nor reduced in this tranche. Of the parts of the proof of [CP22, §6.4–6.5] listed in §XIII.11:

- the facet formula ([CP22, Lemma 6.8]) is now formalized for two polytopes, with the support vectors and the faces of strongly isomorphic polytopes ([CP22, Lemma 6.5]) that it rests on;
- the positivity of mixed volumes ([CP22, Lemma 6.3]) is now formalized for two strongly isomorphic polytopes, by induction rather than by monotonicity;
- not formalized: the mixed volume matrix of [CP22, §6.3], its angles between facet normals and its entries ([CP22, Lemmas 6.4–6.6, 6.9]), its inheritance and pullback properties ([CP22, Lemmas 6.10, 6.11, 6.14]), the irreducibility of its facet graph ([CP22, Lemma 6.12]), the case `m = 2` ([CP22, Lemma 6.17]), and the passage from simple to general strongly isomorphic polytopes ([CP22, §6.5]).

**Why the hypothesis was not restated more narrowly.** The proof of [CP22] establishes its inequality (6.18) for simple strongly isomorphic polytopes and passes to general ones by writing: "Suppose now that A, B, P1 , . . . , . . . Pn−2 ∈ Rn are general simple convex polytopes. Let ε > 0, and define Q := A + B + P1 + . . . + Pn−2 . By Lemma 6.18, polytopes A + εQ, B + εQ, P1 + εQ, . . . , Pn−2 + εQ are all strongly isomorphic. Note that they are not necessarily simple; in that case use Q ← Q + Q0 where Q0 is a generic polytope obtained as a Minkowski sum of vectors orthogonal to unit vectors u for which F(Q, u) is a non-simple vertex. Taking the limit ε → 0 and using monotonicity of mixed volumes, we obtain (6.18) for general polytopes. We omit the details." (The text file prints the prime of `Q′` as `0`.) A hypothesis restricted to simple polytopes would be implied by this passage, not by a theorem of Lean. To state it as a smaller gap would need in Lean: simple polytopes; a perturbation that makes a strongly isomorphic pair simple and keeps it strongly isomorphic; and the continuity of mixed volumes under that perturbation, which [CP22] takes from monotonicity, also not formalized. None of these exists, and the lane judged that they would not be finished in this tranche alongside the geometric lemmas. The passage also needs more than it says: a Minkowski sum with a polytope in general position is not simple in general. For a cube and a tetrahedron in general position, the normal cone at a vertex of the sum is the intersection of an orthant with a trihedral cone, which then has an extreme ray for each pair of faces, six in all; so the sum has a vertex at which six facets meet. Whatever perturbation [CP22] has in mind, its existence is a theorem that [CP22] does not prove. Other candidate reductions were examined and rejected as not reductions: restricting the index `j` (no inequality follows from the others for the same pair), restricting the dimension, or normalizing the pair further (beyond volume one, every further normalization is cosmetic, not a step of any proof). So the gap of §XIII.11 stands.

Compared with §XIII.11:

- `Headline` is proved from the same hypotheses as before, with the same statements: `headline_of_alexandrovFenchelMixedVolumeInnerLowerUnitVolume` and the twelve earlier conditional headlines listed in §XIII.11.
- `ACPP/Support.lean`, `ACPP/Faces.lean` and `ACPP/MixedVolumeRecursion.lean` are new and are on no route to `Headline`. They are prerequisites of the remaining geometric work, not a reduction of it.

So no Alexandrov–Fenchel case is proved in this tranche beyond those of Parts VII–XII, and the verdict is PARTIAL, with the same explicit hypothesis as in Part XIII.

## XIV.12 Files changed by this lane

- `lean/MathProofs/PosetSharedMiddle/ACPP/Support.lean` (new): the support function and its properties.
- `lean/MathProofs/PosetSharedMiddle/ACPP/Faces.lean` (new): the face of a face, faces of strongly isomorphic polytopes, projections, interior and facets.
- `lean/MathProofs/PosetSharedMiddle/ACPP/MixedVolumeRecursion.lean` (new): the mixed volume recursion and the positivity of mixed volumes.
- `lean/MathProofs/PosetSharedMiddle/ACPP/MixedVolume.lean`: `volume_smul_add_smul_eq_zero_of_span_ne_top` and `minkowski_succ_decomposition`, factored out of the proof of `minkowski_succ_of_centered`, whose statement is unchanged; documentation.
- `lean/MathProofs/PosetSharedMiddle/ACPP/StronglyIsomorphic.lean`: `StronglyIsomorphic.refl`, `.symm`, `.trans`; a source quotation.
- `lean/MathProofs/PosetSharedMiddle/Main.lean`: three imports.
- `lean/docs/poset-shared-middle-budget.md`, `preprints/poset-shared-middle-budget/paper.tex` and `paper.pdf`, and `CONTENTS.md`.
- `VERIFY-318.md`: this Part XIV, its verdict-history row and the Part XIII supersession note.

The scratch scripts are the tranche-13 versions of those of Part XII, in `$S`: `fresh-build.sh`, `leanchecker-all.sh`, `audit.sh`, `clash.sh`, `paper-check.sh` and `run14.sh`, with fresh output and log paths. The tranche-14 copy of `build.sh` lacked the `OUT=${OUT:-…}` default of the tranche-13 script at first (§XIV.4); it was restored before the recorded run, and the logs of the void run are kept as `*-first.txt`. The module list gains `ACPP/Support.lean` and `ACPP/Faces.lean` after `ACPP/Pyramid.lean` and `ACPP/MixedVolumeRecursion.lean` after `ACPP/MixedVolume.lean`; all other checks are unchanged.

## Appendix AL: `Audit318n.lean` (SHA-256 `00b5072eb648c55a615049bffc0e90333a5f66cb5c07b18329c221d67e0b2699`)

`Audit318n.lean` is `Audit318m.lean` (Appendix AJ) with exactly the following additions at its end, after a blank line and the comment line `-- Part XIV: 49 new declarations`. In this order:

```lean
#print axioms StronglyIsomorphic.refl
#print axioms StronglyIsomorphic.symm
#print axioms StronglyIsomorphic.trans
#print axioms volume_smul_add_smul_eq_zero_of_span_ne_top
#print axioms minkowski_succ_decomposition
#print axioms support
#print axioms le_support
#print axioms support_eq_of_isMax
#print axioms support_eq_of_mem_normalFace
#print axioms mem_normalFace_iff_support_eq
#print axioms mem_normalFace_of_support_eq
#print axioms exists_support_eq
#print axioms support_zero
#print axioms support_add_singleton
#print axioms support_nonneg_of_zero_mem
#print axioms support_smul_add_smul
#print axioms support_pos_of_mem_interior
#print axioms dotProduct_eq_of_mem_normalFace
#print axioms normalFace_zero
#print axioms convex_dotProduct_lt
#print axioms dotProduct_add_smul
#print axioms mem_normalFace_of_dotProduct_eq
#print axioms normalFace_normalFace
#print axioms normalFace_normalFace_of_le
#print axioms exists_normalFace_normalFace_eq_normalFace
#print axioms StronglyIsomorphic.face
#print axioms dotProduct_eq_zero_of_mem_vectorSpan
#print axioms normalFace_removeNth_image
#print axioms injective_pyramidMap
#print axioms finrank_vectorSpan_removeNth_image
#print axioms StronglyIsomorphic.removeNth_image
#print axioms finrank_vectorSpan_removeNth_image_normalFace
#print axioms interior_nonempty_iff_finrank_vectorSpan
#print axioms finrank_fin_fun
#print axioms interior_nonempty_iff_finrank_vectorSpan_fin
#print axioms interior_nonempty_of_finrank_vectorSpan
#print axioms span_eq_top_of_interior_nonempty
#print axioms interior_nonempty_of_volume_pos
#print axioms finrank_vectorSpan_normalFace_le
#print axioms finrank_span_le_finrank_vectorSpan_add_one
#print axioms pyramid_subset_span
#print axioms exists_facet_of_mem_interior
#print axioms exists_facet_removeNth_image_of_mem_interior
#print axioms interior_removeNth_image_normalFace_nonempty
#print axioms StronglyIsomorphic.facet_removeNth_image
#print axioms exists_neg_smul_subset_of_mem_interior
#print axioms mixedVolume_eq_zero_of_lt
#print axioms mixedVolume_eq_sum_binomLift
#print axioms mixedVolume_pos_of_stronglyIsomorphic
```

then `#check @` for the 48 of these that are theorems (all but the definition `support`), in the same order, then `#print support`. The resulting 511-line file has the SHA-256 in the heading and produces the output of §XIV.5. This explicit delta avoids duplicating the 409 lines of Appendix AJ while making the driver exactly reproducible.

## Appendix AM: `Neg318n.lean` (SHA-256 `4670ed3fafd385469d0d641f31ad58330c242c9bcea0543f6911741ecbbd3586`)

`Neg318n.lean` is `Neg318m.lean` (Appendix AK) byte for byte; its SHA-256 is that of Appendix AK.

# Part XV: formalization lane `math-formalize15-318` (nibbles), 2026-12-12

- **Brief.** Tranche 15, after Part XIV's PARTIAL verdict, which recorded that the gap had not been reduced. Merge current `master` if it has moved, union-resolve and push, the WIP branch included; discharge `AlexandrovFenchelMixedVolumeInnerLowerUnitVolume`, or prove the largest increment toward it: the mixed volume matrix of [CP22, §6.3] and Lemmas 6.6, 6.9–6.14, then the irreducibility of the facet graph (6.12) and the planar case (6.17); or, alternatively, the perturbation passage of [CP22, §6.5] if it yields a genuinely smaller restated gap, never an unproved implication; transcription checked against the page images before proving; never weaken `Headline` or any earlier hypothesis. Make the paper claim exactly what Lean proves and add the `CONTENTS.md` entry; append this Part with the verdict, the commands, their exit codes and the axiom output. Merge nothing.
- **Start.** PR #318 at `8b2ceb57e` (Part XIV's report commit), draft, MERGEABLE, with three successful CI runs (48875481888, 48875484941, 48875499461). The paper had 43 pages (SHA-256 `201a96f2c338558482d9118462d2383d23793b965a4baf36bde94d3e93d66d12`). The worktree was clean on `lane/math-verify-318-wip-20261210`. `origin/master` was `07cd3e281`, already an ancestor (§XV.1).
- **Lane commits.**
  - `b87d3a7e4`: adds `ACPP/Ridges.lean` with Lemma 6.6 of [CP22] in its two parts, the shared face, the second facet of a ridge, a set in a hyperplane has an affine hull of dimension at most `n − 1`, and the two lemmas on mixed volumes under linear maps (16 declarations); `Main.lean` imports it.
  - `7bdde35dc`: adds the face in a positive combination of two directions, the uniqueness of the second facet (a ridge lies in exactly two facets), and the facet of a facet that combines the two (3 declarations).
  - `867e35c1e`: module documentation, `lean/docs/poset-shared-middle-budget.md`, the paper and its PDF (46 pages), and `CONTENTS.md`. No Lean source changes.
  - `2aa1f044e`: renames one declaration of `ACPP/Ridges.lean`, `vectorSpan_mono` as `vectorSpan_subset`, and the two mentions of it in the module table of `lean/docs/poset-shared-middle-budget.md` (§XV.6). The Lean sources are final as of this commit; the paper does not name the declaration and is unchanged.
  - A last commit adds this Part XV and its CI evidence, with no Lean or paper change.
- **Toolchain.** Unchanged: Lean 4.35.0 (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` as pinned in `lean/lake-manifest.json`, and Tectonic 0.17.0 with its offline bundle cache. Nothing was installed. This lane ran in a sandbox in which `/tmp` itself is not writable; its scratch directory is `/tmp/fh-math-run-lvr3un5x/mf15`, written `$S` below. Only the oleans of the earlier lanes' package directory were compiled against. Builds and replays ran one at a time under the stated memory limits: each began only when no `lean`, `lake` or `leanchecker` process was running. Free disk stayed above 420 GB, above the 100 GB floor.

## Verdict: PARTIAL

**Proved in Lean** (namespace `PosetSharedMiddle`), with only the standard axioms:

| Statement | Lean | Content |
|---|---|---|
| Monotonicity of the support | `support_mono`, `bddAbove_image_dotProduct` | On a nonempty subset of a set whose image is bounded, the support is monotone |
| Support toward a ridge, (6.3) | `support_normalFace_sub_smul` | [CP22, Lemma 6.6]: `h_{F(K,u)}(v − c u) = h_{F(K,u)}(v) − c h_K(u)` for compact nonempty `K` and every `c` |
| Support toward a neighboring facet, (6.4) | `support_normalFace_eq_of_mem` | [CP22, Lemma 6.6]: if `F(K, u)` meets `F(K, v)`, then `h_{F(K,u)}(v) = h_K(v)` |
| Lemma 6.6 | `support_normalFace_sub_smul_of_mem` | The two together: `h_{F(K,u)}(v − c u) = h_K(v) − c h_K(u)` when the faces meet |
| Support of a projection | `support_image_removeNth` | `h_{π_j F}(w) = h_F(w′)` for `w′` the vector `w` with a zero inserted at `j` |
| The shared face | `normalFace_normalFace_eq_inter`, `normalFace_add_eq_inter`, `normalFace_smul_add_smul_eq_inter` | If `x ∈ F(K, u) ∩ F(K, v)`: `F(F(K,u), v) = F(K,u) ∩ F(K,v) = F(K,u+v) = F(K, a u + b v)` for `a, b > 0` |
| Face of a face | `normalFace_normalFace_eq_of_subset` | For compact nonempty `K`: a face of `K` contained in a face is a face of that face |
| The affine hull | `vectorSpan_subset`, `vectorSpan_le`, `finrank_vectorSpan_le_of_hyperplane` | Monotone; a set in a hyperplane has an affine hull of dimension at most `n − 1` |
| The second facet | `exists_second_facet` | A facet of a facet of a polytope with nonempty interior lies in a second facet, which it meets in exactly that face |
| Exactly two facets | `normalFace_eq_or_eq_of_subset_ridge`, `facet_of_facet_eq_or_eq` | A ridge lies in exactly two facets: a nonempty face of dimension `n − 2` that lies in the facets `F(K,u)`, `F(K,v)` and in the facet `F(K,w)` has `F(K,w) = F(K,u)` or `F(K,w) = F(K,v)`, for any polytope with nonempty interior, without simplicity |
| Mixed volumes under a linear isomorphism | `mixedVolume_image` | `V_i(FK, FL) = |det F| · V_i(K, L)` |
| Mixed volumes scale as volumes | `mixedVolume_comp_smul_volume`, `mixedVolume_comp_smul_volume'` | Two linear maps that are injective on a subspace `V` and send a polytope `P ⊆ V` to polytopes with nonempty interior multiply the mixed volumes and the volumes by the same factor; the second takes `V` to be the affine hull of `P ∪ Q`, for sets `P`, `Q` containing the origin |

**The hypothesis was not reduced in this tranche.** The sufficient hypothesis is still `AlexandrovFenchelMixedVolumeInnerLowerUnitVolume`, word for word as in Parts XIII–XIV; no conditional headline theorem was added or changed. The brief's alternative route, a strictly smaller gap through the perturbation passage of [CP22, §6.5], was not taken: §XIV.11 records why that passage does not yield a genuinely smaller gap without an unproved implication, and nothing in this tranche changed that. No other reduction was found that is both smaller and proved. The verdict is PARTIAL on the brief's bar: `Headline` is not proved.

The increment is the next layer of the proof of [CP22, Thm 6.2] after the facet recursion of Part XIV: the facts about ridges, the faces shared by two facets, on which the mixed volume matrix of [CP22, §6.3] is indexed: Lemma 6.6 of [CP22] and the fact that a ridge lies in exactly two facets, which is what the index set `J` of the matrix records and what the proof of [CP22, Lemma 6.8] uses when it applies the induction hypothesis to the facets; and the invariance that lets the facet recursion be iterated through the ridges. It is **not** connected to the Alexandrov–Fenchel inequality. None of its theorems is used on any route to `Headline`, and it yields no new case of the inequality: the matrix itself is not formalized.

**Not proved:** `Headline`. The remaining hypothesis is the centered lower half of the inner-index Alexandrov–Fenchel inequality for the mixed volumes of two strongly isomorphic polytopes of volume one.

`Headline`, `AlexandrovFenchelMixedVolumeInnerLowerUnitVolume`, `AlexandrovFenchelMixedVolumeInnerLowerCentered`, `AlexandrovFenchelMixedVolumeInnerLower`, `AlexandrovFenchelMixedVolumeInner`, `AlexandrovFenchelStronglyIsomorphicInner`, and every earlier hypothesis are unchanged. `git diff 8b2ceb57e..2aa1f044e -- lean/MathProofs/PosetSharedMiddle/Statement.lean lean/MathProofs/PosetSharedMiddle/Main.lean` shows, in `Main.lean`, one import line and documentation, and nothing in `Statement.lean`. No lakefile, toolchain, manifest or workflow file changes.

## XV.1 `master` and branch synchronization

At the start, `git fetch origin` left `origin/master = 07cd3e281292b9e13387a5982d4298a4bdfb8d5c`, and `git merge-base HEAD origin/master` returned that same hash, so current `master` was already an ancestor and there was nothing to merge. The commits above were pushed to `lane/math-verify-318-wip-20261210` as they were made, and to `brian/poset-shared-middle-budget-20261207` as fast-forwards, the first two together with the third (`8b2ceb57e..2aa1f044e`). The report commit is pushed to both branches. The PR remains draft and was not merged, un-drafted or commented on.

## XV.2 Source transcription

The source is the PDF of Part VII: [CP22] S. H. Chan and I. Pak, *Introduction to the combinatorial atlas*, arXiv:2203.01533v1 (SHA-256 `0a72f940f33f0812758568fc46361d6f7d1edb54ad43cdf1031caee4ef502921`), §6.2, on its `pdftotext -layout` text; pages 17, 18, 19, 20 and 24 were rendered at 80 dpi and read in Part XIV, and the passages quoted below were collated with them there. No other page of the source was consulted for this Part.

- **Lemma 6.6.** "**Lemma 6.6** (cf. [Sch14, Eq. (5.4)]). Let m ≥ 2, let P ∈ A be an m-dimensional polytope. Then, for all (i, j) ∈ J, (h_{F⟨i⟩)_j = (h_P)_j csc θ⟨ij⟩ − (h_P)_i cot θ⟨ij⟩." Its proof: "Proof. Let u⟨ij⟩ ⊥ u⟨i⟩ be the unit normal vector of the (m − 1)-polytope F⟨i⟩ at its (m − 2)-face F⟨ij⟩. Note that u⟨j⟩ = u⟨i⟩ cos θ⟨ij⟩ + u⟨ij⟩ sin θ⟨ij⟩. This implies that (h_{F⟨i⟩)_j = sup_{x∈F⟨i⟩ ⟨u⟨ij⟩, x⟩ = sup_{x∈F⟨i⟩ ⟨u⟨j⟩, x⟩ csc θ⟨ij⟩ − ⟨u⟨i⟩, x⟩ cot θ⟨ij⟩. On the other hand, we have sup_{x∈F⟨i⟩ ⟨u⟨j⟩, x⟩ = (h_P)_j and ⟨u⟨i⟩, x⟩ = (h_P)_i for all x ∈ F⟨i⟩, where the first equality hold because we have F⟨i⟩ ∩ F⟨j⟩ ≠ ∅ by the assumption that (i, j) ∈ J. The lemma now follows by combining equations (6.3) and (6.4)."

  In Lean, `support K u` is `sSup ((fun x => u ⬝ᵥ x) '' K)` for any set `K ⊂ ι → ℝ`, with no a-type and no list of unit facet normals: the support vector is the function `u ↦ support K u`. `support_normalFace_sub_smul` is (6.3) and `support_normalFace_eq_of_mem` is (6.4), for a compact nonempty set `K` and any directions `u`, `v`, and `support_normalFace_sub_smul_of_mem` is the lemma. They are stated for every real `c` in place of `cot θ⟨ij⟩ / csc θ⟨ij⟩`: the direction `v − c u` is any direction that agrees with `v` on the hyperplane of the face `F(K, u)` up to a multiple of its normal. [CP22] states the lemma for unit normals and for the unit normal `u⟨ij⟩` of the ridge; that differs from `v − c u` by the factor `sin θ⟨ij⟩`, which is not transcribed: the cotangents and cosecants belong to the matrix, which is not formalized. The premise `(i, j) ∈ J`, whose definition "J := {(i, j) ∈ [d]² s.t. dim F⟨ij⟩ = m − 2}" uses the dimension of the shared face, is replaced by its consequence that [CP22]'s proof uses, "F⟨i⟩ ∩ F⟨j⟩ ≠ ∅". The lemma holds for any compact nonempty set, with no polytope, interior or a-type hypothesis.
- **The ridges.** The index set `J` and the proof of [CP22, Lemma 6.8] (quoted in §XIV.2) sum over the faces `F⟨ij⟩` of dimension `m − 2` shared by facets `F⟨i⟩`, `F⟨j⟩`, and identify them with the facets of the facet `F⟨i⟩`. [CP22] does not state or prove that each such face is shared by exactly two facets; it is a property of the face lattice of a polytope. `exists_second_facet` proves that a facet of a facet lies in a second facet and is the intersection of the two; `normalFace_eq_or_eq_of_subset_ridge` proves that there are at most two: any facet containing the ridge is one of them. So the `(m − 2)`-faces are the ridges, each in exactly two facets, and the facets of `F⟨i⟩` are the ridges through it, indexed by `j` with `(i, j) ∈ J`. In the other direction, `normalFace_normalFace_eq_inter` makes the shared face `F(K, u) ∩ F(K, v)` of two facets with a common point a face of `F(K, u)`; so the facets of a facet are exactly the ridges through it. No simplicity is needed. [CP22] defines `J` after "let P ∈ A be a simple polytope", and states §6.3, Lemmas 6.5 and 6.9–6.11, 6.14 and 6.17 and Theorem 6.15 for simple polytopes, which Lemma 6.4 needs and by which the facets of a simple polytope are simple (the proof of Lemma 6.5); Lemma 6.6, Theorem 6.16 and Lemma 6.18 are stated without simplicity. [CP22] also notes that `θ⟨ij⟩ ∉ {0, π}` for `(i, j) ∈ J`, so that the cosecant and cotangent of the matrix are defined; the proof of `normalFace_eq_or_eq_of_subset_ridge` shows, at the corresponding place, that two facets whose intersection has dimension `n − 2` have linearly independent directions. [Sch14], which [CP22] follows, was not consulted.
- **What is not transcribed.** The mixed volume matrix of [CP22, §6.3], [CP22, Lemmas 6.4, 6.9–6.18] and Theorem 6.15; the monotonicity of mixed volumes.

## XV.3 Proof architecture

The new module is `lean/MathProofs/PosetSharedMiddle/ACPP/Ridges.lean` (968 lines, 19 declarations); the module table is in `lean/docs/poset-shared-middle-budget.md`. It imports `ACPP/MixedVolume.lean`, `ACPP/Faces.lean` and `Mathlib.LinearAlgebra.Matrix.ToLin`.

- **Lemma 6.6.** `support_eq_of_isMax` of `Support.lean` computes the support from a maximizer. `support_normalFace_sub_smul`: a maximizer `z` of `v − c u` over the face `F(K, u)` is a maximizer of `v`, since `⟨u, ·⟩` equals `h_K(u)` on the face; the two values at `z` differ by `c h_K(u)`. `support_normalFace_eq_of_mem`: the support of the face is at most `h_K(v)` (`support_mono`, the face being contained in `K`) and is attained at the shared point, by (6.4) of `Faces.lean`. `support_image_removeNth` is the same for a projection that deletes a coordinate: the inserted zero gives `⟨w′, y⟩ = ⟨w, π_j y⟩`.
- **The shared face.** If `x` lies in both faces, then every point of `F(K, u)` has `⟨u, ·⟩ = h_K(u)`; so the points of the face where `⟨v, ·⟩ is largest are those where it equals `h_K(v)`, which is `F(K, v)`; and a point of `K` maximizes `u + v` exactly when it maximizes both. `normalFace_smul_add_smul_eq_inter` is the same for `a u + b v`, `a, b > 0`: with `u ⬝ᵥ z ≤ u ⬝ᵥ x` and `v ⬝ᵥ z ≤ v ⬝ᵥ x`, the inequality `a u ⬝ᵥ x + b v ⬝ᵥ x ≤ a u ⬝ᵥ z + b v ⬝ᵥ z` forces both equalities.
- **Dimensions.** `finrank_vectorSpan_le_of_hyperplane`: the functional `⟨z, ·⟩`, `z ≠ 0`, vanishes on the direction space of a set in the hyperplane, by `dotProduct_eq_zero_of_mem_vectorSpan` of `Faces.lean`; it is surjective onto `ℝ`, so its kernel has dimension `n − 1` by rank–nullity.
- **The second facet.** `exists_second_facet` is the proof sketched in the paper (Theorem 20.11). `K = conv(A)`, `F = F(K, u)`, `G = F(F, v)`, `x ∈ G`. For `τ ≥ 0` the generators of `K` on the face stay below `x` in direction `v + τ u`; a generator `a` off the face, with `⟨u, a⟩ < h_K(u)`, does so once `τ` is at least `(⟨v, a⟩ − ⟨v, x⟩)/(h_K(u) − ⟨u, a⟩)`. `τ` is the largest of these quotients (`Set.exists_max_image`), attained at a generator `y` off the face. Then `G ⊆ F(K, z)` for `z = v + τ u`, by `convexHull_min`, and `y ∈ F(K, z)`. The face `F(K, z)` contains `G`, whose direction space has dimension `n − 2`, and the point `y`, which is outside the hyperplane of `F`; `z ≠ 0` (else `G = F`), so the face lies in a hyperplane and has dimension at most `n − 1`, and its direction space contains that of `G` and the vector `y − x`, on which `⟨u, ·⟩` is not zero: a rank–nullity argument with `u` gives dimension at least `n − 1`. Finally `F ∩ F(K, z) = G`, since `v + τ u` and `v` agree on `F` up to `τ h_K(u)`.
- **Exactly two facets.** `normalFace_eq_or_eq_of_subset_ridge`. The facet directions `u`, `v`, `w` vanish on the direction space `V` of the ridge `G`, a space of dimension `n − 2`, since each is constant on its facet and `G` lies in all three. The map `z ↦ (y ∈ V ↦ ⟨z, y⟩)` from `ℝⁿ` to the dual of `V` is linear, surjective (`LinearMap.exists_extend`, and every functional on `ℝⁿ` is `⟨z, ·⟩`), so its kernel has dimension `n − (n − 2) = 2`. It contains `u`, `v` and `w`; `u` and `v` are linearly independent, since they are not parallel (`LinearIndependent.pair_iff`); so their span is the kernel and `w = a u + b v` (`Submodule.mem_span_pair`). An interior point `y₀` of `K` is strictly below every supporting hyperplane of a facet, since `y₀ + t z ∈ K` for small `t > 0`: `⟨z, y₀ − x⟩ < 0` for `z = u, v, w`. Then: if `a, b ≤ 0`, `⟨w, y₀ − x⟩ = a⟨u, y₀ − x⟩ + b⟨v, y₀ − x⟩ ≥ 0`, a contradiction. If `a, b ≥ 0`, `F(K, w) = F(K, u) ∩ F(K, v) = G` has dimension `n − 2`. If `a > 0 > b`, then `u` is a positive combination of `w` and `v`, so `F(K, u) = F(K, w) ∩ F(K, v) ⊆ F(K, v)` and `F(K, u) ∩ F(K, v) = F(K, u)` has dimension `n − 2`; symmetrically for `b > 0 > a`. A facet has dimension `n − 1`. `facet_of_facet_eq_or_eq` combines this with `exists_second_facet`.
- **Mixed volumes and linear maps.** `mixedVolume_image`: `a F K + b F L = F (a K + b L)` and `vol(F S) = |det F| vol(S)`, so `|det F| V_i(K, L)` are coefficients of Minkowski's theorem for `F K`, `F L`, which determine them (`mixedVolume_unique`); when `K` or `L` is not a polytope nor `F K` nor `F L`, both sides are `0`. `mixedVolume_comp_smul_volume`: the restrictions of `φ` and `ψ` to `V` are bijections onto `ℝᵐ`, because the images of `P` have nonempty interior and so span; so `φ = T ∘ ψ` on `V` for a linear isomorphism `T` of `ℝᵐ`, and `mixedVolume_image` and the change-of-variables formula for the volume apply. `mixedVolume_comp_smul_volume'` is the same with `V` the affine hull of `P ∪ Q` for a polytope `P` and a set `Q` that contain the origin, so that the hypothesis is that `ψ` is injective on that affine hull.

`Main.lean` only imports the module and documents it. No earlier proof is altered, and no headline theorem is added.

## XV.4 Fresh build and independent kernel replay

The 64-module import closure was compiled from `2aa1f044eb4282d50f1d77d6d6f0428b9e304094` into a new empty directory, with `dirty=0` for Lean sources outside `lean/docs`. Each compile used:

```
$ systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 \
    env LEAN_PATH=<toolchain lib>:<Mathlib and dependencies>:<fresh15> \
    lean -DwarningAsError=true -R . -o <fresh15>/<module>.olean \
       -i <fresh15>/<module>.ilean <source>.lean
```

The fresh log runs from `2026-12-12T07:12:08Z` to `2026-12-12T07:14:04Z` and records 64 oleans (SHA-256 `f3c183cd15d97a152a9aa35ca112cd39671f5a2bd648c73de8ee62b6b71c407c`). Every module was replayed with `leanchecker` under `MemoryMax=4G`, from `2026-12-12T07:14:44Z` to `2026-12-12T07:16:11Z` (log SHA-256 `f79a463593fe7cd5b5727f2f53b69aac1e46a7781faba5b15bc1dfb43d941f3f`). **B** is compile and **R** independent replay; times are seconds. Paths below abbreviate `MathProofs/PosetSharedMiddle/` except for `PosetPairShuffle`.

| Module | B exit | R exit | B wall | R wall |
|---|---:|---:|---:|---:|
| `Statement` | 0 | 0 | 1.07 | 1.38 |
| `PosetPairShuffle` | 0 | 0 | 1.66 | 1.49 |
| `Extension` | 0 | 0 | 1.28 | 1.29 |
| `Imposed` | 0 | 0 | 1.37 | 1.30 |
| `Chain` | 0 | 0 | 1.78 | 1.34 |
| `Binomial` | 0 | 0 | 1.30 | 1.18 |
| `SharedMiddle` | 0 | 0 | 1.28 | 1.31 |
| `MarkedPath` | 0 | 0 | 1.37 | 1.34 |
| `FirstVertex` | 0 | 0 | 1.25 | 1.30 |
| `Margin` | 0 | 0 | 1.02 | 1.07 |
| `Balance` | 0 | 0 | 1.27 | 1.30 |
| `ACPP/Expect` | 0 | 0 | 1.40 | 1.34 |
| `ACPP/Packed` | 0 | 0 | 4.61 | 1.23 |
| `ACPP/Defs` | 0 | 0 | 1.38 | 1.31 |
| `ACPP/Swap` | 0 | 0 | 1.56 | 1.38 |
| `ACPP/Component` | 0 | 0 | 1.53 | 1.41 |
| `ACPP/CaseD` | 0 | 0 | 3.72 | 1.52 |
| `ACPP/Dual` | 0 | 0 | 1.33 | 1.31 |
| `ACPP/Structure` | 0 | 0 | 1.62 | 1.39 |
| `ACPP/ChooseTriple` | 0 | 0 | 2.19 | 1.41 |
| `ACPP/Displacement` | 0 | 0 | 2.69 | 1.55 |
| `ACPP/Theorem13` | 0 | 0 | 1.45 | 1.34 |
| `ACPP/CaseA` | 0 | 0 | 1.61 | 1.34 |
| `ACPP/PackedMono` | 0 | 0 | 3.43 | 1.40 |
| `ACPP/CaseC` | 0 | 0 | 2.61 | 1.41 |
| `ACPP/CaseDIneq` | 0 | 0 | 3.97 | 2.20 |
| `ACPP/ListExt` | 0 | 0 | 0.87 | 0.92 |
| `ACPP/Fishburn` | 0 | 0 | 1.94 | 1.24 |
| `ACPP/Positions` | 0 | 0 | 1.13 | 1.06 |
| `ACPP/LinExtList` | 0 | 0 | 0.96 | 1.06 |
| `ACPP/CrossProduct` | 0 | 0 | 1.57 | 1.31 |
| `ACPP/LogConcave` | 0 | 0 | 1.12 | 1.04 |
| `ACPP/CaseBIneq` | 0 | 0 | 3.64 | 1.27 |
| `ACPP/Shift` | 0 | 0 | 1.49 | 1.42 |
| `ACPP/PairSeq` | 0 | 0 | 1.80 | 1.60 |
| `ACPP/Promotion` | 0 | 0 | 1.40 | 1.38 |
| `ACPP/Lemma23` | 0 | 0 | 1.63 | 1.46 |
| `ACPP/KSSeq` | 0 | 0 | 1.22 | 1.29 |
| `ACPP/PackingSeq` | 0 | 0 | 2.49 | 1.21 |
| `ACPP/Packing` | 0 | 0 | 1.35 | 1.31 |
| `ACPP/CaseB` | 0 | 0 | 1.88 | 1.42 |
| `ACPP/KahnLinialSeq` | 0 | 0 | 1.30 | 1.13 |
| `ACPP/KahnLinial` | 0 | 0 | 1.25 | 1.29 |
| `ACPP/AlexandrovFenchel` | 0 | 0 | 1.07 | 1.20 |
| `ACPP/ChainVolume` | 0 | 0 | 1.50 | 1.23 |
| `ACPP/OrderSlice` | 0 | 0 | 1.11 | 1.06 |
| `ACPP/SliceVolume` | 0 | 0 | 2.03 | 1.44 |
| `ACPP/Subdivision` | 0 | 0 | 1.20 | 1.13 |
| `ACPP/StronglyIsomorphic` | 0 | 0 | 1.49 | 1.27 |
| `ACPP/SlicePolytope` | 0 | 0 | 1.52 | 1.37 |
| `ACPP/KahnSaks` | 0 | 0 | 1.80 | 1.40 |
| `ACPP/PrekopaLeindler` | 0 | 0 | 1.47 | 1.26 |
| `ACPP/Cavalieri` | 0 | 0 | 1.17 | 1.23 |
| `ACPP/BrunnMinkowski` | 0 | 0 | 1.98 | 1.27 |
| `ACPP/MinkowskiQuadratic` | 0 | 0 | 2.24 | 1.29 |
| `ACPP/PolytopeFace` | 0 | 0 | 2.18 | 1.21 |
| `ACPP/Pyramid` | 0 | 0 | 1.64 | 1.30 |
| `ACPP/Support` | 0 | 0 | 1.21 | 1.26 |
| `ACPP/Faces` | 0 | 0 | 2.31 | 1.35 |
| `ACPP/MixedVolume` | 0 | 0 | 2.18 | 1.49 |
| `ACPP/MixedVolumeRecursion` | 0 | 0 | 1.61 | 1.29 |
| `ACPP/Ridges` | 0 | 0 | 4.69 | 2.79 |
| `ACPP/Hyperbolic` | 0 | 0 | 2.26 | 1.34 |
| `Main` | 0 | 0 | 1.40 | 1.39 |

The largest fresh RSS was 3.76 GB (3762280 KB) and the largest replay RSS 3.32 GB (3319440 KB). Of the 64 module logs, 63 hold only the timing and the exit line, and `PosetPairShuffle.lean`'s holds also the two `info` lines that print the axioms of its two theorems, the standard three, as in every earlier Part; no log has a warning or an error. The scratch copy of `build.sh` deletes the previous output files before each compile, so that no stale olean or ilean of a rebuilt module survives. The development oleans of `$S/out` began as hard links to those of Part XIV, and each module recompiled in this tranche replaced its links; the fresh build does not use that directory. The nonexistent-module control exits 1 with `Could not find any oleans for: MathProofs.PosetSharedMiddle.NoSuchModule`.

## XV.5 Axiom audit

`Audit318o.lean` (Appendix AN, SHA-256 `30a5483095d6e297f2ba410a64cd3d641c63ab2fcca1a223d3b06ea9e200c1b0`) prints axioms for the 19 new declarations and the 305 of Parts XII–XIV, checks the new theorem types, and prints no new definition (all 19 are theorems). It ran against the fresh oleans with:

```
$ systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 \
    env LEAN_PATH=<toolchain lib>:<Mathlib and dependencies>:<fresh15> lean Audit318o.lean
```

Exit 0 (1.93 s, 3,756,984 KB). Full output SHA-256 `0b6292f20c3ffbbaaad13780fe1030d0144803955be1c0ccc8fcd64ea11f95e9`. All 324 reports have only `propext`, `Classical.choice` and `Quot.sound`. The other 305 reports are those printed in §§XII.5, XIII.5 and XIV.5. The 19 new axiom reports are:

```
'PosetSharedMiddle.bddAbove_image_dotProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.exists_second_facet' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.facet_of_facet_eq_or_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.finrank_vectorSpan_le_of_hyperplane' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.mixedVolume_comp_smul_volume' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.mixedVolume_comp_smul_volume'' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.mixedVolume_image' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.normalFace_add_eq_inter' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.normalFace_eq_or_eq_of_subset_ridge' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.normalFace_normalFace_eq_inter' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.normalFace_normalFace_eq_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.normalFace_smul_add_smul_eq_inter' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.support_image_removeNth' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.support_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.support_normalFace_eq_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.support_normalFace_sub_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.support_normalFace_sub_smul_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.vectorSpan_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.vectorSpan_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The new type output is:

```
@bddAbove_image_dotProduct : ∀ {ι : Type u_1} [inst : Fintype ι] {K : Set (ι → ℝ)},
  IsCompact K → ∀ (u : ι → ℝ), BddAbove ((fun x => u ⬝ᵥ x) '' K)
@exists_second_facet : ∀ {ι : Type u_1} [inst : Fintype ι] {K : Set (ι → ℝ)},
  IsPolytope K →
    (interior K).Nonempty →
      2 ≤ Fintype.card ι →
        ∀ {u v : ι → ℝ},
          Module.finrank ℝ ↥(vectorSpan ℝ (normalFace K u)) = Fintype.card ι - 1 →
            Module.finrank ℝ ↥(vectorSpan ℝ (normalFace (normalFace K u) v)) = Fintype.card ι - 2 →
              ∃ z,
                z ≠ 0 ∧
                  normalFace (normalFace K u) v = normalFace K u ∩ normalFace K z ∧
                    Module.finrank ℝ ↥(vectorSpan ℝ (normalFace K z)) = Fintype.card ι - 1 ∧
                      ∃ y ∈ normalFace K z, y ∉ normalFace K u
@facet_of_facet_eq_or_eq : ∀ {ι : Type u_1} [inst : Fintype ι] {K : Set (ι → ℝ)},
  IsPolytope K →
    (interior K).Nonempty →
      2 ≤ Fintype.card ι →
        ∀ {u v : ι → ℝ},
          Module.finrank ℝ ↥(vectorSpan ℝ (normalFace K u)) = Fintype.card ι - 1 →
            Module.finrank ℝ ↥(vectorSpan ℝ (normalFace (normalFace K u) v)) = Fintype.card ι - 2 →
              ∃ z,
                Module.finrank ℝ ↥(vectorSpan ℝ (normalFace K z)) = Fintype.card ι - 1 ∧
                  normalFace (normalFace K u) v = normalFace K u ∩ normalFace K z ∧
                    ∀ (w : ι → ℝ),
                      Module.finrank ℝ ↥(vectorSpan ℝ (normalFace K w)) = Fintype.card ι - 1 →
                        normalFace (normalFace K u) v ⊆ normalFace K w →
                          normalFace K w = normalFace K u ∨ normalFace K w = normalFace K z
@finrank_vectorSpan_le_of_hyperplane : ∀ {ι : Type u_1} [inst : Fintype ι] {S : Set (ι → ℝ)} {z : ι → ℝ},
  z ≠ 0 → ∀ {c : ℝ}, (∀ x ∈ S, z ⬝ᵥ x = c) → Module.finrank ℝ ↥(vectorSpan ℝ S) ≤ Fintype.card ι - 1
@mixedVolume_comp_smul_volume : ∀ {n m : ℕ} (φ ψ : (Fin n → ℝ) →ₗ[ℝ] Fin m → ℝ) (V : Submodule ℝ (Fin n → ℝ))
  {P Q : Set (Fin n → ℝ)},
  IsPolytope P →
    P ⊆ ↑V →
      Q ⊆ ↑V →
        (∀ x ∈ V, ψ x = 0 → x = 0) →
          (interior (⇑φ '' P)).Nonempty →
            (interior (⇑ψ '' P)).Nonempty →
              ∀ (k : ℕ),
                ENNReal.ofReal (mixedVolume (⇑φ '' P) (⇑φ '' Q) k) * MeasureTheory.volume (⇑ψ '' P) =
                  ENNReal.ofReal (mixedVolume (⇑ψ '' P) (⇑ψ '' Q) k) * MeasureTheory.volume (⇑φ '' P)
@mixedVolume_comp_smul_volume' : ∀ {n m : ℕ} (φ ψ : (Fin n → ℝ) →ₗ[ℝ] Fin m → ℝ) {P Q : Set (Fin n → ℝ)},
  IsPolytope P →
    0 ∈ P →
      0 ∈ Q →
        (∀ x ∈ vectorSpan ℝ P ⊔ vectorSpan ℝ Q, ψ x = 0 → x = 0) →
          (interior (⇑φ '' P)).Nonempty →
            (interior (⇑ψ '' P)).Nonempty →
              ∀ (k : ℕ),
                ENNReal.ofReal (mixedVolume (⇑φ '' P) (⇑φ '' Q) k) * MeasureTheory.volume (⇑ψ '' P) =
                  ENNReal.ofReal (mixedVolume (⇑ψ '' P) (⇑ψ '' Q) k) * MeasureTheory.volume (⇑φ '' P)
@mixedVolume_image : ∀ {n : ℕ} (F : (Fin n → ℝ) ≃ₗ[ℝ] Fin n → ℝ) (K L : Set (Fin n → ℝ)) (i : ℕ),
  mixedVolume (⇑F '' K) (⇑F '' L) i = |LinearMap.det ↑F| * mixedVolume K L i
@normalFace_add_eq_inter : ∀ {ι : Type u_1} [inst : Fintype ι] {K : Set (ι → ℝ)} {u v x : ι → ℝ},
  x ∈ normalFace K u → x ∈ normalFace K v → normalFace K (u + v) = normalFace K u ∩ normalFace K v
@normalFace_eq_or_eq_of_subset_ridge : ∀ {ι : Type u_1} [inst : Fintype ι] {K : Set (ι → ℝ)},
  IsPolytope K →
    (interior K).Nonempty →
      2 ≤ Fintype.card ι →
        ∀ {u v w : ι → ℝ},
          Module.finrank ℝ ↥(vectorSpan ℝ (normalFace K u)) = Fintype.card ι - 1 →
            Module.finrank ℝ ↥(vectorSpan ℝ (normalFace K v)) = Fintype.card ι - 1 →
              Module.finrank ℝ ↥(vectorSpan ℝ (normalFace K w)) = Fintype.card ι - 1 →
                Module.finrank ℝ ↥(vectorSpan ℝ (normalFace K u ∩ normalFace K v)) = Fintype.card ι - 2 →
                  (normalFace K u ∩ normalFace K v).Nonempty →
                    normalFace K u ∩ normalFace K v ⊆ normalFace K w →
                      normalFace K w = normalFace K u ∨ normalFace K w = normalFace K v
@normalFace_normalFace_eq_inter : ∀ {ι : Type u_1} [inst : Fintype ι] {K : Set (ι → ℝ)} {u v x : ι → ℝ},
  x ∈ normalFace K u → x ∈ normalFace K v → normalFace (normalFace K u) v = normalFace K u ∩ normalFace K v
@normalFace_normalFace_eq_of_subset : ∀ {ι : Type u_1} [inst : Fintype ι] {K : Set (ι → ℝ)},
  IsCompact K →
    K.Nonempty → ∀ {u w : ι → ℝ}, normalFace K w ⊆ normalFace K u → normalFace (normalFace K u) w = normalFace K w
@normalFace_smul_add_smul_eq_inter : ∀ {ι : Type u_1} [inst : Fintype ι] {K : Set (ι → ℝ)},
  IsCompact K →
    ∀ {u v x : ι → ℝ} {a b : ℝ},
      0 < a →
        0 < b → x ∈ normalFace K u → x ∈ normalFace K v → normalFace K (a • u + b • v) = normalFace K u ∩ normalFace K v
@support_image_removeNth : ∀ {m : ℕ} {j : Fin (m + 1)} {F : Set (Fin (m + 1) → ℝ)},
  IsCompact F → F.Nonempty → ∀ (w : Fin m → ℝ), support (j.removeNth '' F) w = support F (j.insertNth 0 w)
@support_mono : ∀ {ι : Type u_1} [inst : Fintype ι] {s t : Set (ι → ℝ)},
  s.Nonempty → s ⊆ t → ∀ (u : ι → ℝ), BddAbove ((fun x => u ⬝ᵥ x) '' t) → support s u ≤ support t u
@support_normalFace_eq_of_mem : ∀ {ι : Type u_1} [inst : Fintype ι] {K : Set (ι → ℝ)},
  IsCompact K → ∀ {u v x : ι → ℝ}, x ∈ normalFace K u → x ∈ normalFace K v → support (normalFace K u) v = support K v
@support_normalFace_sub_smul : ∀ {ι : Type u_1} [inst : Fintype ι] {K : Set (ι → ℝ)},
  IsCompact K →
    K.Nonempty →
      ∀ (u v : ι → ℝ) (c : ℝ), support (normalFace K u) (v - c • u) = support (normalFace K u) v - c * support K u
@support_normalFace_sub_smul_of_mem : ∀ {ι : Type u_1} [inst : Fintype ι] {K : Set (ι → ℝ)},
  IsCompact K →
    K.Nonempty →
      ∀ {u v x : ι → ℝ},
        x ∈ normalFace K u →
          x ∈ normalFace K v → ∀ (c : ℝ), support (normalFace K u) (v - c • u) = support K v - c * support K u
@vectorSpan_le : ∀ {ι : Type u_1} {p : Submodule ℝ (ι → ℝ)} {s : Set (ι → ℝ)}, s ⊆ ↑p → vectorSpan ℝ s ≤ p
@vectorSpan_subset : ∀ {ι : Type u_1} {s t : Set (ι → ℝ)}, s ⊆ t → vectorSpan ℝ s ≤ vectorSpan ℝ t
```

## XV.6 Forbidden constructs and declaration names

Searches on the final sources found no `sorry`, `admit` or `native_decide`, no declaration beginning `axiom`, `unsafe`, `@[implemented_by` or `@[extern`, and no `set_option` in `ACPP/Ridges.lean` or `Main.lean`. The same scans cover `PosetPairShuffle.lean` as in Part XII. For each of the three files, `grep -cE` with the patterns below returns:

| File | `sorry` | `admit` | `native_decide` | declaration `axiom` | `unsafe` | `@[implemented_by` | `@[extern` | `set_option` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `ACPP/Ridges.lean` | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `Main.lean` | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `PosetPairShuffle.lean` | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

The patterns are `sorry`, `admit`, `native_decide`, `^[[:space:]]*(private[[:space:]]+|protected[[:space:]]+|noncomputable[[:space:]]+)*axiom[[:space:]]`, `(^|[[:space:]])unsafe`, `@\[implemented_by`, `@\[extern` and `set_option`; they search comments as well as code.

Two name checks ran against the fresh oleans. `gen_names.py`, `gen_opencheck.py` and `Clash.lean` exit 0. `OpenCheck.lean` exits 1, on exactly the three lines accounted for below and on none for a new name. They print:

```
gen_names exit=0 lines=947 sha256=fc90d2c984b6653bdc20f0649aa1b1d9140afd010df7372bb76e4c777d3181f4
ROOT CLASH: DependsOn Statement.lean
checked 947 names
wall=1.52 s maxrss=3721408 KB
gen_opencheck exit=0 lines=949 sha256=f662ef2e29653a911c91940e56721e9ba2c802af54b1629a07949fe4056218ae
opencheck exit=1 errors=3 ambiguous=1 unknown=2 ambiguous-names=DependsOn unknown-names=exists_pairSeq_one exists_moveRight_aux
wall=2.55 s maxrss=3789504 KB
```

- **Root names.** `Clash.lean` asks of each of the 947 declarations whether the environment has a root declaration of the same name. The only match is the pre-existing `DependsOn`, as in every earlier tranche; none of the 19 new names clashes at root.
- **Names under `open PosetSharedMiddle`.** New in this Part. `OpenCheck.lean` is `import MathProofs.PosetSharedMiddle.Main`, `open PosetSharedMiddle`, and `#check @name` for each of the 947 names (written `#check @PosetSharedMiddle.name` for the one name that ends in a prime, which is not a token boundary). Of the 947, 944 resolve without ambiguity. Two are not found, `exists_pairSeq_one` and `exists_moveRight_aux`: both are `private` declarations of Parts VII–IX and cannot be named from another file by design. One is ambiguous, `DependsOn`, the root clash above.

**A clash found and removed.** The first full run of the checks in this tranche, on `867e35c1e`, failed: the axiom audit exited 1 at its `#check @vectorSpan_mono` line with "Ambiguous term", the candidates being the new `PosetSharedMiddle.vectorSpan_mono` and Mathlib's `_root_.vectorSpan_mono` (`Mathlib/LinearAlgebra/AffineSpace/AffineSubspace/Defs.lean`, line 75: `theorem vectorSpan_mono {s₁ s₂ : Set P} (h : s₁ ⊆ s₂) : vectorSpan k s₁ ≤ vectorSpan k s₂` for an `AddTorsor`). The root-name check does not see such a clash, because the new declaration is inside the namespace; but in any file with `open PosetSharedMiddle` the short name would have been unusable. The declaration is renamed `vectorSpan_subset` (commit `2aa1f044e`); Mathlib has no declaration of that name. The run's log, fresh-build log and audit output are kept in `$S/run1/` and none of its output is used in this Part; every number below is from the second run, on `2aa1f044e`. The check under `open` is kept in `clash.sh` for later tranches. Among the new names, `support_mono`, `vectorSpan_le`, `vectorSpan_subset` and `exists_second_facet` are short, and a later Mathlib could grow a namesake: the second check will report it.

## XV.7 Negative control

`Neg318o.lean` (Appendix AO, SHA-256 `4670ed3fafd385469d0d641f31ad58330c242c9bcea0543f6911741ecbbd3586`) is `Neg318n.lean` unchanged: it postulates the unit-volume hypothesis as an axiom and separately proves it with `sorry`, deriving `Headline` from each. Same command as §XV.5; exit 0 (1.33 s, 3,723,476 KB). Output SHA-256 `3510afc2c67de623c09c2fb56d29ae9491e2f1189f5ba344e2970e5524b24c95`:

```
Neg318o.lean:6:8: warning: declaration uses `sorry`
'neg_headline' depends on axioms: [neg_alexandrovFenchelMVInnerLowerUnitVolume, propext, Classical.choice, Quot.sound]
'neg_headline_sorry' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_alexandrovFenchelMixedVolumeInnerLowerUnitVolume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

The conditional proof itself has neither the custom axiom nor `sorryAx`; either insertion is visible transitively in the headline.

## XV.8 Continuous integration

Each of `867e35c1e` (paper) and `2aa1f044e` (final Lean sources) has three runs: one for the push to each branch and one for the pull request. All six succeeded. The PR is draft and MERGEABLE at `2aa1f044e`.

| Commit | Event | Run | Conclusion | Created → completed (UTC) |
|---|---|---|---|---|
| `867e35c1e` | push (WIP branch `lane/math-verify-318-wip-20261210`) | [48922876543](https://github.com/derekblair/math-proofs/actions/runs/48922876543) | success | 2026-12-12 03:03:40 → 03:05:49 |
| `867e35c1e` | push (PR branch `brian/poset-shared-middle-budget-20261207`) | [48922878908](https://github.com/derekblair/math-proofs/actions/runs/48922878908) | success | 2026-12-12 03:03:41 → 03:24:13 |
| `867e35c1e` | pull_request | [48922882838](https://github.com/derekblair/math-proofs/actions/runs/48922882838) | success | 2026-12-12 03:03:44 → 03:29:47 |
| `2aa1f044e` | push (WIP branch `lane/math-verify-318-wip-20261210`) | [48945505611](https://github.com/derekblair/math-proofs/actions/runs/48945505611) | success | 2026-12-12 07:10:32 → 07:41:49 |
| `2aa1f044e` | push (PR branch `brian/poset-shared-middle-budget-20261207`) | [48945770400](https://github.com/derekblair/math-proofs/actions/runs/48945770400) | success | 2026-12-12 07:13:29 → 07:47:33 |
| `2aa1f044e` | pull_request | [48945774245](https://github.com/derekblair/math-proofs/actions/runs/48945774245) | success | 2026-12-12 07:13:32 → 07:15:42 |

All six logs were downloaded and checked with `logcheck8.py` and `notice_check.py` (the scripts of the earlier Parts' appendices, unchanged). Each ended `Build completed successfully (18654 jobs).`, two jobs more than in Part XIV, one module more, and has no `declaration uses 'sorry'`, no `error:` and no unexpected message on a PR file. The only other PR-file messages are the two standard-axiom `info` lines of `PosetPairShuffle.lean` and the module-system notice on exactly the 34 PR modules that import Mathlib directly (`notice: 34; direct Mathlib importers: 34; equal: True`), one more than in Part XIV because `ACPP/Ridges.lean` imports `Mathlib.LinearAlgebra.Matrix.ToLin`.

For `867e35c1e`, which changes no Lean source relative to `7bdde35dc`, the run for the push to the WIP branch restored a Lake cache and compiled nothing (`built: 0; replayed: 34; no line: 30`); the run for the push to the PR branch and the pull-request run compiled all 64 modules and replayed none (`built: 64; replayed: 0; no line: 0`).

For `2aa1f044e`, the final Lean sources, the pull-request run restored a Lake cache: it compiled the two modules whose sources or imports had changed (`ACPP.Ridges` and `Main`), replayed 33 from the cache and listed no line for 29 (`built: 2; replayed: 33; no line: 29`). Its success alone would therefore not have shown that the other 62 modules still compile. The run for the push to the WIP branch and the run for the push to the PR branch found no cache and compiled all 64 modules (`built: 64; replayed: 0; no line: 0`), in 31 and 34 minutes. So the final sources have two complete CI passes, besides the fresh build and replay of §XV.4.

The two earlier pushes to the WIP branch also succeeded and their logs were checked the same way: `b87d3a7e4` ([48920061402](https://github.com/derekblair/math-proofs/actions/runs/48920061402), `built: 64`) and `7bdde35dc` ([48922555618](https://github.com/derekblair/math-proofs/actions/runs/48922555618), `built: 2; replayed: 33; no line: 29`). They were not pushed to the PR branch. No workflow file differs from `8dbe8d2a6`.

## XV.9 Mathlib

The pinned Mathlib is unchanged. Its full source at commit `56a005855ea17e0b0958f73ec801ae140b0a1679` is the tarball of Part XIII (24,000,184 bytes). What the new module takes from Mathlib: `dotProductBilin` (`LinearAlgebra/Matrix/ToLin.lean`), `LinearMap.finrank_range_add_finrank_ker` (`LinearAlgebra/FiniteDimensional/Lemmas.lean`), `LinearMap.exists_extend` (`LinearAlgebra/Basis/VectorSpace.lean`), `Subspace.dual_finrank_eq` (`LinearAlgebra/Dual/Lemmas.lean`), `finrank_span_eq_card` (`LinearAlgebra/Dimension/Constructions.lean`), `LinearMap.finrank_range_of_inj` (`LinearAlgebra/Dimension/Finrank.lean`), `Submodule.eq_of_le_of_finrank_eq` (`LinearAlgebra/FiniteDimensional/Basic.lean`), `Submodule.mem_span_pair` (`LinearAlgebra/Span/Defs.lean`), `LinearMap.ker_eq_bot'` (`Algebra/Module/Submodule/Ker.lean`), `convexHull_min` (`Analysis/Convex/Hull.lean`), `Measure.addHaar_image_linearMap` (`MeasureTheory/Measure/Lebesgue/EqHaar.lean`), `Finset.univ_sum_single` (`Algebra/BigOperators/Finsupp/Basic.lean`), `Pi.single_smul'` (`Algebra/GroupWithZero/Action/Pi.lean`) and `LinearMap.funLeft` (`Algebra/Module/Equiv/Basic.lean`); and `Submodule.finrank_eq_zero`, `LinearIndependent.pair_iff`, `Set.exists_max_image`, `Matrix.range_cons` with `Matrix.range_empty`, `Fin.sum_univ_succAbove` and `Finset.sum_pos'`. The one new direct Mathlib import of the closure is `Mathlib.LinearAlgebra.Matrix.ToLin`. Mathlib still has no mixed volumes, no Alexandrov–Fenchel inequality, no support function of a set and no theory of faces or ridges of a polytope (§§VII.9, XII.9, XIII.9, XIV.9).

The oleans compiled against are those of the earlier lanes' package directory (`LEAN_PATH` above), witnessed as in Parts XIII–XIV by the API and by CI (§XV.8).

## XV.10 Paper and `CONTENTS.md`

Section 20 gains a paragraph "Ridges" with Lemma 6.6 of [CP22] (Lemma 20.9), the shared face (Lemma 20.10), the two facets of a ridge (Theorem 20.11) and the scaling of mixed volumes (Lemma 20.12). The item of the list of results in the introduction, the remarks at the end of Sections 16 and 18, the theorem table of Section 21 (four new rows, in a seventh table split off from the sixth) and "What is not claimed" say that the facet recursion can now be iterated through the ridges, that the structure of the faces of dimension `m − 2` is proved without simplicity, and that none of it is applied to the inequality or used on any route to the margin. The bibliography is unchanged. `CONTENTS.md` names the new declarations.

Built offline with Tectonic 0.17.0 as in Parts XIII–XIV:

```
$ SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --untrusted --keep-logs paper.tex
```

Exit 0, 46 pages. A first build had underfull lines in the headings of the three new statements, a duplicate label and a table that outgrew its page; the Lean names were moved into the text, the label renamed and the last table of Section 21 split. The final output has no `LaTeX Warning`, underfull or overfull box. A second build in a separate directory produced a byte-identical PDF (`cmp -s` exit 0). `paper.tex` SHA-256 `de8d5b2b160d8b318ee73852816e40ea21f34bf79af005282b81e9e7d3bac03b`; `paper.pdf` SHA-256 `9a04ff1a078e6081deeef592e9daf61c72d58c513556a39e03af3827586f7855`. The source is ASCII.

Pages 3, 36, 37, 43 and 44 were rendered at 70 dpi and read. The amended item of the list of results is on p. 3, the new statements on pp. 36–37, the rows of the Lean table on p. 43 and "What is not claimed" on p. 44. No text runs into the margins.

`paper_names.py` generated 322 checks (`Paper318o.lean`, SHA-256 `3597c2b3eec06b3c002eac2fba004fdf601aabea98af9d5a0d5c92154564e9d1`). Against the fresh oleans, exit 0 (1.57 s, 3,737,532 KB): 320 names report only `propext`, `Classical.choice` and `Quot.sound`, while `Imposed`, `F_four` report no axioms. Output SHA-256 `9e57809de8598db2dfc83ca129cea70e11090879da95762ff43f285852d15380`. The Mathlib names outside the namespace are set in `\texttt`, not `\lean`, as in Parts XIII–XIV.

## XV.11 The exact remaining gap

The sufficient hypothesis is unchanged, `AlexandrovFenchelMixedVolumeInnerLowerUnitVolume`: for every `n ≥ 1`, all strongly isomorphic polytopes `K, L ⊆ ℝⁿ` with `0 ∈ interior K`, `0 ∈ interior L`, `vol(K) = 1` and `vol(L) = 1`, and every `2 ≤ i` with `2i ≤ n`,

```
mixedVolume K L (i-1) * mixedVolume K L (i+1) ≤ mixedVolume K L i ^ 2.
```

The hypothesis was neither discharged nor reduced in this tranche. Of the parts of the proof of [CP22, §6.4–6.5] listed in §XIII.11:

- proved in Parts XIII–XIV: the algebraic engine into which the first four feed; the facet formula ([CP22, Lemma 6.8]) for two polytopes, with the support vectors and the faces of strongly isomorphic polytopes ([CP22, Lemma 6.5]); the positivity of mixed volumes ([CP22, Lemma 6.3]) for two strongly isomorphic polytopes;
- proved in this Part: the support of a facet toward a ridge ([CP22, Lemma 6.6]); the fact that a ridge lies in exactly two facets, which is the index set `J` of the matrix and the identification of the facets of a facet with the ridges; and that mixed volumes scale as volumes under a linear change of coordinates;
- not formalized: the mixed volume matrix of [CP22, §6.3] and the identities that relate it to mixed volumes ([CP22, Lemmas 6.9–6.11, 6.14]), the irreducibility of its facet graph ([CP22, Lemma 6.12]), the case `m = 2` ([CP22, Lemma 6.17]), the perturbation of the support vector of a simple polytope ([CP22, Lemma 6.4]), and the passage from simple to general polytopes ([CP22, §6.5]).

**What the matrix still needs, after this Part.** [CP22, §6.3] defines `M = M(W, A, P₁, …, P_{m−2})` for simple, strongly isomorphic `m`-dimensional polytopes by `M_ii = −(m−2)! ∑_{(i,j)∈J} cot θ⟨ij⟩ V(F₁^⟨ij⟩, …, F_{m−2}^⟨ij⟩)`, by `M_ij = (m−2)! csc θ⟨ij⟩ V(F₁^⟨ij⟩, …, F_{m−2}^⟨ij⟩)` for `(i, j) ∈ J`, and by `0` otherwise. Each step of [CP22, §§6.3–6.5] that concerns it, with what it uses and its status in Lean:

| Step of [CP22] | Uses | In Lean |
|---|---|---|
| (6.9) `(M h_A)_i = (m−1)! V(F_A^⟨i⟩, F₁, …, F_{m−2})` | Lemma 6.6, then Lemma 6.8 for the `m − 1` polytopes of the hyperplane `W^⟨i⟩` | Lemma 6.6 is proved (`support_normalFace_sub_smul_of_mem`), and the facets of `F_A^⟨i⟩` are the ridges `(i, j) ∈ J` (`facet_of_facet_eq_or_eq`, `normalFace_normalFace_eq_inter`). The facet formula of Part XIV (`mixedVolume_eq_sum_binomLift`) is stated for two polytopes with multiplicities, in the ambient space and averaged over which polytope is distinguished, not with `F_A^⟨i⟩` distinguished among `m − 1` distinct polytopes in a hyperplane. |
| (6.10) `⟨h_A, M h_B⟩ = m! V(A, B, P₁, …, P_{m−2})` | (6.9), then Lemma 6.8 for `m` distinct polytopes with `A` distinguished | the facet formula for distinct polytopes with one of them distinguished; not formalized |
| (6.11) `⟨T^⟨i⟩ h_A, M^⟨i⟩ T^⟨i⟩ h_B⟩ = (m−1)! V(F_A^⟨i⟩, F_B^⟨i⟩, F₂, …, F_{m−2})` | Lemma 6.6, which gives `T^⟨i⟩ h_A = h_{F_A^⟨i⟩}`; then (6.10) for the matrix of the hyperplane `W^⟨i⟩` | Lemma 6.6 is proved. The polytopes of `W^⟨i⟩` are handled through a projection onto `ℝᵐ⁻¹`; `mixedVolume_comp_smul_volume` is the invariance such a step needs. (6.10) is not formalized. |
| Lemma 6.11 (Inh) | Lemma 6.4, then (6.9) and Lemma 6.3 | Lemma 6.3 is proved for two polytopes (`mixedVolume_pos_of_stronglyIsomorphic`), not for the `m − 1` distinct polytopes of (6.9); Lemma 6.4 is not formalized |
| Lemma 6.12 (`M` irreducible) | Lemma 6.3, so that `M_ij > 0` if and only if `(i, j) ∈ J`; and "G is the facet graph of every polytope A ∈ A, and thus connected" | not formalized. The connectivity of the facet graph is asserted by [CP22] as known. This Part proves what is local to a ridge, that each lies in exactly two facets; connectivity is a statement about all ridges at once and is not proved. |
| Lemma 6.13 (`h_v` and `M h_v` positive) | (6.9) and Lemma 6.3 | as for Lemma 6.11, without Lemma 6.4 |
| Lemma 6.14 (PullEq) | Lemma 6.4, (6.11), (6.9) and Lemma 6.8 | not formalized |
| Lemma 6.17 (`m = 2`) | Brunn–Minkowski in the plane (Theorem 6.16), Lemma 6.4 and (6.10) | Brunn–Minkowski in the plane is proved (`brunnMinkowski_plane`, Part IX); the rest is not |
| Theorem 6.15 | Lemmas 6.11, 6.12, 6.13 and 6.14, the induction on `m`, and Theorem 3.4 for a regular vertex | the step of Theorem 3.4 for a vertex with (Inh), (PullEq) and an irreducible matrix is `isHyperbolic_of_inh_pull_irreducible` (Part XIII); its hypotheses are not |

Two obstacles come before any of these steps.

- **The mixed volumes of distinct polytopes.** The entries of `M` and the identities (6.9)–(6.11) are mixed volumes `V(P₁, …, P_r)` of `r` pairwise distinct polytopes. Lean's `mixedVolume K L i` is defined for two polytopes with multiplicities, `V(K[n−i], L[i])`, from the volume of `a K + b L`. To state the matrix one needs mixed volumes of a list of distinct polytopes, defined in the same way from the volume of the Minkowski sum, or a proved reduction of them to the two-polytope volumes. Neither exists.
- **The facet formula with a distinguished polytope, and in a hyperplane.** Part XIV's `mixedVolume_eq_sum_binomLift` is [CP22, Lemma 6.8] for two polytopes in the form in which the pyramid decomposition gives it at once: `(m + 1) V_i(K, L) = ∑_u κ_u ((m + 1 − i) h_K(u) W_u(i) + i h_L(u) W_u(i − 1))`, weighted by the numbers of copies of `K` and `L`, that is, averaged over which polytope is distinguished. The identities (6.9) and (6.10) use the lemma with one polytope distinguished, as `(m − 1)! V(F_A^⟨i⟩, F₁, …, F_{m−2}) = ∑_j h_{F_A^⟨i⟩, j} V(F₁^⟨ij⟩, …, F_{m−2}^⟨ij⟩)`. To pass from the averaged to the distinguished form is the symmetry by which [CP22] proves its Lemma 6.8: each sum is rearranged through the ridges into its expression (6.8), which is symmetric in the two polytopes, by Lemma 6.6, now proved, and by the induction hypothesis in dimension `m − 2` for the ridges. The two-facet theorem of this Part identifies the faces that (6.8) sums over with the ridges `(i, j) ∈ J`. The same has to be done for `m` distinct polytopes in place of two, and in the hyperplane `W^⟨i⟩` of a facet, through a projection, for which `mixedVolume_comp_smul_volume` is the invariance. This is the next target, and a plan, not a proof.

None of these obstacles concerns simplicity. [CP22] needs simple polytopes for Lemma 6.4, by which Lemmas 6.11 and 6.14 pass from support vectors to arbitrary vectors and by which Lemma 6.17 handles an arbitrary vector orthogonal to `M g`; and for the passage from simple to general polytopes at the end of §6.5, which alone reaches the polytopes of the hypothesis. §XIV.11 records why that passage does not at present yield a smaller restated gap.

Compared with §XIV.11:

- `Headline` is proved from the same hypotheses as before, with the same statements: `headline_of_alexandrovFenchelMixedVolumeInnerLowerUnitVolume` and the twelve earlier conditional headlines listed in §XIII.11.
- `ACPP/Ridges.lean` is new and is on no route to `Headline`. It is a prerequisite of the remaining geometric work, not a reduction of it.

So no Alexandrov–Fenchel case is proved in this tranche beyond those of Parts VII–XII, and the verdict is PARTIAL, with the same explicit hypothesis as in Parts XIII–XIV.

## XV.12 Files changed by this lane

- `lean/MathProofs/PosetSharedMiddle/ACPP/Ridges.lean` (new): Lemma 6.6 of [CP22], the support of a projection, the shared face, the affine hull of a set in a hyperplane, the second facet of a ridge, the exactly two facets of a ridge, and mixed volumes under linear maps.
- `lean/MathProofs/PosetSharedMiddle/Main.lean`: one import line, and the documentation paragraph that names the modules of Part XIV extended to name this one (13 added lines).
- `lean/docs/poset-shared-middle-budget.md`, `preprints/poset-shared-middle-budget/paper.tex` and `paper.pdf`, and `CONTENTS.md`.
- `VERIFY-318.md`: this Part XV, its verdict-history row and the Part XIV supersession note.

The scratch scripts are the tranche-14 versions of those of Part XII, in `$S`: `fresh-build.sh`, `leanchecker-all.sh`, `audit.sh`, `clash.sh`, `paper-check.sh` and `run15.sh`, with fresh output and log paths; `clash.sh` gains the second name check (`gen_opencheck.py`, `OpenCheck.lean`), and its replay log is `leanchecker15.txt`. The module list gains `ACPP/Ridges.lean` after `ACPP/MixedVolumeRecursion.lean`; `build.sh` deletes its previous outputs before each compile; all other checks are unchanged.

## Appendix AN: `Audit318o.lean` (SHA-256 `30a5483095d6e297f2ba410a64cd3d641c63ab2fcca1a223d3b06ea9e200c1b0`)

`Audit318o.lean` is `Audit318n.lean` (Appendix AL) with exactly the following additions at its end, after a blank line and the comment line `-- Part XV: 19 new declarations`. In this order:

```lean
#print axioms bddAbove_image_dotProduct
#print axioms exists_second_facet
#print axioms facet_of_facet_eq_or_eq
#print axioms finrank_vectorSpan_le_of_hyperplane
#print axioms mixedVolume_comp_smul_volume
#print axioms mixedVolume_comp_smul_volume'
#print axioms mixedVolume_image
#print axioms normalFace_add_eq_inter
#print axioms normalFace_eq_or_eq_of_subset_ridge
#print axioms normalFace_normalFace_eq_inter
#print axioms normalFace_normalFace_eq_of_subset
#print axioms normalFace_smul_add_smul_eq_inter
#print axioms support_image_removeNth
#print axioms support_mono
#print axioms support_normalFace_eq_of_mem
#print axioms support_normalFace_sub_smul
#print axioms support_normalFace_sub_smul_of_mem
#print axioms vectorSpan_le
#print axioms vectorSpan_subset
```

then `#check @` for all 19 in the same order (`#check @PosetSharedMiddle.mixedVolume_comp_smul_volume'` for the primed name); there is no new definition to print. The resulting 552-line file has the SHA-256 in the heading and produces the output of §XV.5. This explicit delta avoids duplicating the 511 lines of Appendix AL while making the driver exactly reproducible.

## Appendix AO: `Neg318o.lean` (SHA-256 `4670ed3fafd385469d0d641f31ad58330c242c9bcea0543f6911741ecbbd3586`)

`Neg318o.lean` is `Neg318n.lean` (Appendix AM) byte for byte; its SHA-256 is that of Appendix AM.

# Part XVI: formalization lane `math-formalize16r-318` (dominic), 2026-12-13

- **Brief.** Tranche 16 resume on `dominic` from PR #318 head `728efcb20` (after GLM weekly cap on 2026-12-12 with no head advance). Merge current `master` if moved, push WIP commits frequently to both `brian/poset-shared-middle-budget-20261207` and `lane/math-verify-318-wip-20261210`, discharge `AlexandrovFenchelMixedVolumeInnerLowerUnitVolume` (or prove the largest increment toward it: multi-polytope mixed volumes, distinguished-polytope CP22 Lemma 6.8, mixed volume matrix CP22 §6.3 + Lemmas 6.9–6.14, proved facet-graph connectivity for Lemma 6.12, planar case Lemma 6.17, and simple-to-general passage), keep the open-namespace name-clash check from Part XV, update the paper preprint and `CONTENTS.md`, and append this Part with verdict, commands, exit codes, and axiom output. Never weaken `Headline` or any earlier hypothesis; never merge, un-draft, or comment on PR #318.
- **Start.** PR #318 at `728efcb20` (Part XV's report commit), OPEN, draft, MERGEABLE. `origin/master` was `07cd3e281292b9e13387a5982d4298a4bdfb8d5c`, already an ancestor of `HEAD` (§XVI.1). The committed paper had 46 pages (`paper.pdf` SHA-256 `9a04ff1a078e6081deeef592e9daf61c72d58c513556a39e03af3827586f7855`).
- **Lane commits.**
  - `204a6b2a0`: adds `ACPP/MultiMixedVolume.lean` (multi-polytope Minkowski's theorem, polarization, multilinear symmetric `multiMixedVolume`, and exact agreement with two-polytope `mixedVolume`).
  - `ea709bf13`: adds `ACPP/SubspaceMixedVolume.lean` (orthonormal frames, frame-independent `subspaceVolume` and `subspaceMixedVolume`, unit-normal pyramid volumes) and `ACPP/FacetSystem.lean` (`IsFullPolytopeIn`, `MemRelInt`, `facetNormals`, [CP22, Lemma 6.7], Minkowski–Weyl H-representation).
  - `50aa71576`: adds `ACPP/FacetRecursion.lean` (dihedral angles, `ridgeNormal`, [CP22, Lemma 6.6], ridge–facet bijection, distinguished-polytope [CP22, Lemma 6.8], multi-polytope [CP22, Lemma 6.3], and proved facet-graph connectivity `facetGraph_connected`).
  - `0a96b7679`: adds `ACPP/SimplePolytope.lean` (`IsSimpleIn`, Krein–Milman extreme-point description, planar simplicity, [CP22, Lemma 6.5] `IsSimpleIn.facet`, and [CP22, Lemma 6.4] `exists_stronglyIsomorphicIn_support_add`).
  - `ce620a0ae`: adds `ACPP/MixedVolumeMatrix.lean` (`mixedVolumeMatrix`, [CP22, Lemmas 6.9–6.14 and 6.17], [CP22, Thm 6.15] `isHyperbolic_mixedVolumeMatrix`, and Alexandrov–Fenchel for simple strongly isomorphic polytopes `alexandrovFenchel_simple`, `mixedVolume_mul_le_sq_of_simple`).
  - `666716c03`: adds `ACPP/SimpleApproximation.lean` (facet-span duality `span_faceFacets_eq_orth`, generic H-representation simple refinement `exists_simple_refinement`, simultaneous Minkowski smoothing `K + t • S`, `L + t • S` with polynomial right-continuity `tendsto_mixedVolume_add_smul`, general Alexandrov–Fenchel `mixedVolume_mul_le_sq_of_stronglyIsomorphic_centered`, and unconditional `alexandrovFenchelMixedVolumeInnerLowerUnitVolume`); wires `Main.lean` to prove unconditional `PosetSharedMiddle.headline : Headline` (plus all 12 intermediate unconditional theorems); cleans two comment words (`admits` → `has`) and four `abel` info lines in `SubspaceMixedVolume.lean` and `FacetRecursion.lean`. **The Lean sources are final as of `666716c03`.**
  - `40e229dd0`: updates `preprints/poset-shared-middle-budget/paper.tex`, adds `preprints/poset-shared-middle-budget/README.md` (historical PDF notice), and updates `lean/docs/poset-shared-middle-budget.md` and `CONTENTS.md`. No Lean source changes.
  - A final commit appends this Part XVI and its verdict-history row to `VERIFY-318.md`, with no Lean or paper source changes.
- **Toolchain.** Unchanged: Lean 4.35.0 (`leanprover/lean4:v4.35.0`, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` as pinned in `lean/lake-manifest.json`. Nothing was installed or removed on `dominic`. All build caches and fresh oleans lived on the workshop volume (`/root/projects/math/scratch/verify-318-cache/`); every build/replay invocation ran strictly sequentially (`nice -n 10`, pinned to idle cores `taskset -c 12-15`) with an automated 105 GiB disk-free guard on both `/` (~120 GiB free throughout) and `/mnt/HC_Volume_107098187` (~546–558 GiB free throughout).

## Verdict: PARTIAL (Lean / mathematical bar: **PASS** — `Headline` proved unconditionally; sole remaining mechanical step: regenerate `paper.pdf` from updated `paper.tex` on a TeX-equipped host)

**Mathematical and Lean formalization status: COMPLETE (`PASS`).** The previously remaining hypothesis `AlexandrovFenchelMixedVolumeInnerLowerUnitVolume` is **discharged completely**, and **`PosetSharedMiddle.headline : Headline`** is proved **unconditionally** in Lean 4 with only the standard axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`admit`/`native_decide`/custom axioms, 71/71 modules fresh-built with `-DwarningAsError=true` and independently replayed by `leanchecker`, zero new root or `open PosetSharedMiddle` name clashes, and green CI.

**Why the overall tranche verdict is recorded as `PARTIAL` rather than unconditional `PASS`:** Requirement 3 of the brief asks that the committed preprint **PDF** claim exactly what Lean proves. While `preprints/poset-shared-middle-budget/paper.tex` is fully updated (pure ASCII, clean TeX lint, all 401 `\lean{...}` identifiers verified against the fresh oleans), `dominic` has only bare `texlive-base`/`texlive-binaries` (`pdftex`/`xetex`/`luatex` plain TeX) and lacks `pdflatex`, `latex.ltx`, `article.cls`, `tectonic`, and any TeX Docker image, while standing fleet rules prohibit unauthorized fresh software installs. Following `math-proofs` precedent (`CONTENTS.md`, `preprints/erdos-straus-identity-217mod264-October-3-2026/README.md`), the 46-page tranche-15 `paper.pdf` (`9a04ff1a...`) is preserved intact and clearly marked historical in `CONTENTS.md` and `preprints/poset-shared-middle-budget/README.md` pending a single offline Tectonic rebuild on a TeX-equipped host (`SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --untrusted --keep-logs paper.tex`). Zero mathematical or Lean work remains.

**Proved in Lean in Tranche 16** (namespace `PosetSharedMiddle`, 248 new public declarations across 7 new modules + `Main.lean`), all with standard axioms only:

| Statement | Lean | Content |
|---|---|---|
| Minkowski's theorem for `n` polytopes | `minkowski_volume_finsetSum_smul`, `multiMixedVolume`, `multiForm_polarize`, `multiMixedVolume_eq_mixedVolume` | Multilinear symmetric `multiMixedVolume` on `n` polytopes in `ℝⁿ`, matching two-polytope `mixedVolume` identically |
| Orthonormal frames & subspace mixed volumes | `OrthonormalFrame`, `exists_orthonormalFrame`, `subspaceVolume`, `subspaceMixedVolume`, `subspaceVolume_pyramid_unit` | Frame-independent `m`-dimensional volume and mixed volume on any `m`-dimensional subspace `W ≤ ℝⁿ` (`|det T| = 1` for orthogonal frame changes) |
| Facet system, [CP22, Lemma 6.7] & H-representation | `IsFullPolytopeIn`, `MemRelInt`, `facetNormals`, `subspaceVolume_eq_sum_facets`, `mem_iff_forall_facetNormals` | Canonical unit facet normals in `W`, facet volume identity, and Minkowski–Weyl half-space representation |
| [CP22, Lemma 6.6], ridge bijection, [CP22, Lemmas 6.8 & 6.3] & facet-graph connectivity | `support_normalFace_ridgeNormal`, `facetNormals_facet_eq_image_ridgeNormal`, `subspaceMixedVolume_eq_sum_facets`, `subspaceMixedVolume_pos_of_stronglyIsomorphicIn`, `facetGraph_connected` | Exact trigonometric ridge support formula, distinguished-polytope facet recursion for `m` distinct polytopes, strict positivity, and proved connectivity of the facet graph |
| Simple polytopes, [CP22, Lemmas 6.5 & 6.4] | `IsSimpleIn`, `isSimpleIn_two`, `IsSimpleIn.facet`, `exists_stronglyIsomorphicIn_support_add` | Every polygon is simple, every facet of a simple polytope is simple, and small arbitrary support-vector perturbations stay in the strong-isomorphism class |
| Mixed volume matrix, [CP22, Lemmas 6.9–6.14, 6.17 & Thm 6.15] | `mixedVolumeMatrix`, `mixedVolumeMatrix_mulVec_suppVec`, `bform_mixedVolumeMatrix_suppVec`, `ridgePullback`, `mixedVolumeMatrix_inh`, `mixedVolumeMatrix_pullEq`, `mixedVolumeMatrix_pos_vec`, `mixedVolumeMatrix_irreducible`, `isHyperbolic_mixedVolumeMatrix_two`, `isHyperbolic_mixedVolumeMatrix`, `alexandrovFenchel_simple`, `mixedVolume_mul_le_sq_of_simple` | Full combinatorial-atlas induction feeding `ACPP/Hyperbolic.lean`'s `isHyperbolic_of_inh_pull_irreducible` to prove Alexandrov–Fenchel for simple strongly isomorphic polytopes |
| Simple refinement, Minkowski smoothing & discharge of AF | `span_faceFacets_eq_orth`, `exists_simple_refinement`, `multiMixedVolume_add_smul_poly`, `tendsto_mixedVolume_add_smul`, `mixedVolume_mul_le_sq_of_stronglyIsomorphic_centered`, `alexandrovFenchelMixedVolumeInnerLowerUnitVolume` | Generic H-representation perturbation constructs a centered simple refinement `S` of `K`; simultaneous smoothing `K + t • S`, `L + t • S` (both strongly isomorphic to simple `S` for `t > 0`) transfers Alexandrov–Fenchel as `t → 0⁺`, discharging the Part XIII–XV hypothesis |
| **Unconditional Headline & full chain** | `headline`, `acppParametric`, `citedInputs`, `acppLemma23`, `bftCaseB`, `ksPacking`, `kahnLinial`, `ksLogConcave`, `alexandrovFenchelStronglyIsomorphic`, `alexandrovFenchelStronglyIsomorphicInner`, `alexandrovFenchelMixedVolumeInner`, `alexandrovFenchelMixedVolumeInnerLower`, `alexandrovFenchelMixedVolumeInnerLowerCentered` | Unconditional proof of `Headline`: for every `D ≥ 4` and every finite non-chain poset of range at most `D`, `δ(P) > (5 − √5)/10 + 1/(12 F(D))` |

`Statement.lean` and `ACPP/MixedVolume.lean` (and every earlier hypothesis and conditional theorem) have **zero diff** against `728efcb20`: `git diff 728efcb20..666716c03 -- lean/MathProofs/PosetSharedMiddle/Statement.lean lean/MathProofs/PosetSharedMiddle/ACPP/MixedVolume.lean` is empty. No lakefile, toolchain, manifest, or workflow file changed.

## XVI.1 `master` and branch synchronization

`git fetch origin` confirmed `origin/master = 07cd3e281292b9e13387a5982d4298a4bdfb8d5c` and `git merge-base HEAD origin/master = 07cd3e281292b9e13387a5982d4298a4bdfb8d5c`, so `master` did not move and is an ancestor of `HEAD`. Every milestone commit (`204a6b2a0`, `ea709bf13`, `50aa71576`, `0a96b7679`, `ce620a0ae`, `666716c03`, `40e229dd0`, and this report commit) was pushed as a fast-forward to both `brian/poset-shared-middle-budget-20261207` and `lane/math-verify-318-wip-20261210`. PR #318 remains OPEN, draft, and MERGEABLE, and was not merged, un-drafted, or commented on.

## XVI.2 Source transcription

All definitions and lemmas of [CP22, §§6.1–6.6] were collated against rendered page images (`p-17.png` through `p-26.png`, 150 dpi via `pdftoppm`) of [CP22] (arXiv:2203.01533v1, SHA-256 `0a72f940f33f0812758568fc46361d6f7d1edb54ad43cdf1031caee4ef502921`):

- **Mixed volume matrix normalization ([CP22, pp. 20–23]).** Verified exact factorial scaling: for `m = k + 2`, `M_uv = k! csc θ_uv V(F₁^⟨uv⟩, …, F_k^⟨uv⟩)` for ridge pairs `(u, v)`, `M_uu = -k! ∑_{w ~ u} cot θ_uw V(F₁^⟨uw⟩, …, F_k^⟨uw⟩)`, yielding `(M h_A)_u = (k + 1)! V(F_A^⟨u⟩, F₁^⟨u⟩, …, F_k^⟨u⟩)` (Lemma 6.9) and `⟨h_A, M h_B⟩ = (k + 2)! V(A, B, P₁, …, P_k)` (Lemma 6.9 / (6.10)).
- **Facet-graph connectivity ([CP22, Lemma 6.12, p. 22]).** [CP22] asserts connectivity of the facet graph without proof ("G is the facet graph of every polytope A ∈ A, and thus connected"). Here it is proved outright in `ACPP/FacetRecursion.lean` (`facetGraph_connected`) for every full `m`-dimensional polytope (`m ≥ 2`) without assuming simplicity, using generic radial projection of a line segment between two facet interiors avoiding all subspaces spanned by faces of dimension at most `m − 3` and the origin.
- **Simple-to-general passage ([CP22, §6.5, p. 24]).** [CP22] omits details ("We omit the details"). Here `ACPP/SimpleApproximation.lean` gives a complete self-contained proof without multi-step face truncation: one generic H-representation perturbation of `K` produces a centered simple refinement `S` (`exists_simple_refinement`), and simultaneous Minkowski smoothing `K_t = K + t • S`, `L_t = L + t • S` places both bodies inside the simple strong-isomorphism class of `S` for all `t > 0`, allowing `alexandrovFenchel_simple` and right-continuity as `t → 0⁺` (`tendsto_mixedVolume_add_smul`).

## XVI.3 Proof architecture

Seven new Lean modules (9,178 lines total) plus `Main.lean` (391 lines):

| File | Lines | SHA-256 |
|---|---:|---|
| `lean/MathProofs/PosetSharedMiddle/ACPP/MultiMixedVolume.lean` | 1442 | `14cdac27c9a7db632f5fc59eb41e7030e2146aed247c11fec4bd1ce1000bfed8` |
| `lean/MathProofs/PosetSharedMiddle/ACPP/SubspaceMixedVolume.lean` | 733 | `39f8035e07447e73d53c78b40478b48efa6c04247d6c8f5a1cf0a5f8fe46f788` |
| `lean/MathProofs/PosetSharedMiddle/ACPP/FacetSystem.lean` | 1110 | `5cdfe005ed02e713a89807254654a7fe09f1217f5f4b4e5b76f4c184cf5ef8f3` |
| `lean/MathProofs/PosetSharedMiddle/ACPP/FacetRecursion.lean` | 1778 | `76603e57d6061ea28b778be420eb1606aae451f4af5f1df58c34e4ba1647e822` |
| `lean/MathProofs/PosetSharedMiddle/ACPP/SimplePolytope.lean` | 1326 | `f094ffdd3ac6186fb5ab4bffa9ffee26e1fc516cf9bef442593e17c3eb9c4105` |
| `lean/MathProofs/PosetSharedMiddle/ACPP/MixedVolumeMatrix.lean` | 1172 | `fbfc33cd37661dc8324c249670fddeb91664a6e0bedf2718958f0beca5515eb7` |
| `lean/MathProofs/PosetSharedMiddle/ACPP/SimpleApproximation.lean` | 1617 | `3d2b6e79e553548315df6491fd7d34f649c7fcea09f10763121522c23c7bf3fd` |
| `lean/MathProofs/PosetSharedMiddle/Main.lean` | 391 | `8df181dfa1a02bb3a574c29f1e0186cd20e9c4e20519d525d102413849b99f4d` |

1. **`ACPP/MultiMixedVolume.lean`** (44 public declarations): generalizes the centered pyramid decomposition to finite Minkowski sums `∑ k, a k • P k`, proving `minkowski_volume_finsetSum_smul` and extracting the unique symmetric multilinear `multiMixedVolume` via polarization (`multiForm_polarize`, `multiForm_coeff_eq_of_eq`), proving symmetry, translation invariance, `|det F|` scaling, multilinearity, and `multiMixedVolume_eq_mixedVolume`.
2. **`ACPP/SubspaceMixedVolume.lean`** (58 public declarations): defines `OrthonormalFrame W`, proves `exists_orthonormalFrame` via Gram–Schmidt, defines frame-independent `subspaceVolume` and `subspaceMixedVolume` (showing `|det changeEquiv| = 1`), and proves `subspaceVolume_pyramid_unit`.
3. **`ACPP/FacetSystem.lean`** (36 public declarations): defines `IsFullPolytopeIn`, `facetSubspace`, `StronglyIsomorphicIn`, `MemRelInt`, and `facetNormals`, proving [CP22, Lemma 6.7] (`subspaceVolume_eq_sum_facets`) and the Minkowski–Weyl H-representation (`mem_iff_forall_facetNormals`).
4. **`ACPP/FacetRecursion.lean`** (40 public declarations): defines dihedral trigonometric quantities and `ridgeNormal`, proves [CP22, Lemma 6.6] (`support_normalFace_ridgeNormal`), the exact ridge–facet bijection (`facetNormals_facet_eq_image_ridgeNormal`, `injOn_ridgeNormal`), [CP22, Lemma 6.8] with a distinguished polytope (`subspaceMixedVolume_eq_sum_facets`, `subspaceMixedVolume_eq_sum_ridges`), [CP22, Lemma 6.3] (`subspaceMixedVolume_pos_of_stronglyIsomorphicIn`), and facet-graph connectivity (`facetGraph_connected`).
5. **`ACPP/SimplePolytope.lean`** (16 public declarations): defines `activeFacets` and `IsSimpleIn`, derives vertex-span and Krein–Milman properties (`convexHull_extremePoints_of_isPolytope`, `span_activeFacets_eq`, `le_card_activeFacets_of_mem_extremePoints`), proves `isSimpleIn_two`, [CP22, Lemma 6.5] (`IsSimpleIn.facet`), and [CP22, Lemma 6.4] (`exists_stronglyIsomorphicIn_support_add`).
6. **`ACPP/MixedVolumeMatrix.lean`** (28 public declarations): defines `FacetIdx`, `suppVec`, `mixedVolumeMatrix`, and `ridgePullback`, proves [CP22, Lemmas 6.9–6.14] (`mixedVolumeMatrix_mulVec_suppVec`, `bform_mixedVolumeMatrix_suppVec`, `mixedVolumeMatrix_inh`, `mixedVolumeMatrix_pullEq`, `mixedVolumeMatrix_pos_vec`, `mixedVolumeMatrix_irreducible`) and [CP22, Lemma 6.17] (`isHyperbolic_mixedVolumeMatrix_two`), applies `isHyperbolic_of_inh_pull_irreducible` from `ACPP/Hyperbolic.lean` to prove [CP22, Thm 6.15] (`isHyperbolic_mixedVolumeMatrix`), and deduces `alexandrovFenchel_simple` and `mixedVolume_mul_le_sq_of_simple`.
7. **`ACPP/SimpleApproximation.lean`** (13 public declarations): proves facet-span duality (`span_faceFacets_eq_orth`), constructs a centered simple refinement `S` of any centered polytope `K` via a generic H-representation perturbation avoiding finitely many overdetermined `(n + 1)`-facet hyperplanes (`exists_simple_refinement`), proves multilinear polynomial expansion (`multiMixedVolume_add_smul_poly`) and right-continuity (`tendsto_mixedVolume_add_smul`), applies `alexandrovFenchel_simple` to `(K + t • S, L + t • S)` and passes `t → 0⁺` to prove `mixedVolume_mul_le_sq_of_stronglyIsomorphic_centered` and `alexandrovFenchelMixedVolumeInnerLowerUnitVolume`.
8. **`Main.lean`** (13 new unconditional theorems): wires all 7 new modules and proves `headline : Headline` together with every intermediate unconditional theorem, keeping all 14 earlier conditional `headline_of_*` theorems intact.

## XVI.4 Fresh build and independent kernel replay

All 71 modules of the `PosetSharedMiddle` + `PosetPairShuffle` import closure were compiled from `666716c03` (same Lean sources as `40e229dd0`) into a new empty directory `/root/projects/math/scratch/verify-318-cache/fresh16/` using:

```
$ taskset -c 12-15 nice -n 10 env LEAN_PATH=<toolchain>:<Mathlib pkgs>:<fresh16> \
    lean -DwarningAsError=true -R . -o <fresh16>/<module>.olean -i <fresh16>/<module>.ilean <source>.lean
```

Fresh build ran `2026-12-13T02:44:16Z` → `2026-12-13T02:49:32Z` (max RSS `3794868` KB = `3.62` GB); all 71 modules exited 0 with zero warnings, zero errors, and zero unexpected info lines (only `PosetPairShuffle.lean` prints its two expected standard-axiom info lines). Independent `leanchecker` replay ran `2026-12-13T02:49:54Z` → `2026-12-13T02:54:49Z` (max RSS `3346636` KB = `3.19` GB); all 71 modules exited 0. The nonexistent-module control `leanchecker MathProofs.PosetSharedMiddle.NoSuchModule` exited `1` with `Could not find any oleans for: MathProofs.PosetSharedMiddle.NoSuchModule`.

| Module | B exit | R exit | B wall | R wall | B RSS (KB) | R RSS (KB) |
|---|---:|---:|---:|---:|---:|---:|
| `PosetPairShuffle` | 0 | 0 | 32.52 | 4.98 | 3411640 | 2978640 |
| `ACPP/AlexandrovFenchel` | 0 | 0 | 4.67 | 4.10 | 2957276 | 2596616 |
| `ACPP/Cavalieri` | 0 | 0 | 2.65 | 4.16 | 2970228 | 2598936 |
| `ACPP/ChainVolume` | 0 | 0 | 3.48 | 3.68 | 3009240 | 2617848 |
| `ACPP/Hyperbolic` | 0 | 0 | 5.81 | 4.88 | 3193288 | 2727812 |
| `ACPP/ListExt` | 0 | 0 | 1.97 | 3.21 | 1776584 | 1479072 |
| `ACPP/LogConcave` | 0 | 0 | 2.40 | 3.62 | 1955648 | 1621116 |
| `ACPP/OrderSlice` | 0 | 0 | 2.33 | 3.98 | 2251924 | 1893732 |
| `ACPP/Packed` | 0 | 0 | 7.83 | 3.90 | 2460396 | 2075260 |
| `ACPP/PrekopaLeindler` | 0 | 0 | 4.08 | 4.24 | 3062152 | 2677416 |
| `ACPP/Subdivision` | 0 | 0 | 2.70 | 4.14 | 2459276 | 2104912 |
| `Statement` | 0 | 0 | 1.79 | 3.58 | 2181308 | 1855328 |
| `ACPP/Fishburn` | 0 | 0 | 3.06 | 4.28 | 2363136 | 1979804 |
| `ACPP/CaseBIneq` | 0 | 0 | 5.88 | 4.81 | 2873064 | 2420476 |
| `ACPP/PackedMono` | 0 | 0 | 7.43 | 4.44 | 2952784 | 2436896 |
| `ACPP/PackingSeq` | 0 | 0 | 4.56 | 4.44 | 2451296 | 2055140 |
| `ACPP/BrunnMinkowski` | 0 | 0 | 4.36 | 4.35 | 3085340 | 2671240 |
| `ACPP/StronglyIsomorphic` | 0 | 0 | 3.51 | 4.50 | 3025760 | 2615552 |
| `ACPP/LinExtList` | 0 | 0 | 2.02 | 3.54 | 2183800 | 1867232 |
| `Binomial` | 0 | 0 | 2.65 | 3.73 | 2269404 | 1913624 |
| `Extension` | 0 | 0 | 2.58 | 3.78 | 3413072 | 2984856 |
| `ACPP/Positions` | 0 | 0 | 2.26 | 3.33 | 2349272 | 1983232 |
| `ACPP/KahnLinialSeq` | 0 | 0 | 3.16 | 3.38 | 2535920 | 2176988 |
| `ACPP/MinkowskiQuadratic` | 0 | 0 | 5.20 | 4.27 | 3126940 | 2710988 |
| `ACPP/PolytopeFace` | 0 | 0 | 4.25 | 4.43 | 3009600 | 2630932 |
| `Margin` | 0 | 0 | 2.57 | 3.27 | 2233392 | 1912772 |
| `Imposed` | 0 | 0 | 3.38 | 4.19 | 3385828 | 2987252 |
| `ACPP/Pyramid` | 0 | 0 | 4.87 | 4.28 | 3193928 | 2795992 |
| `Balance` | 0 | 0 | 3.48 | 3.88 | 3389560 | 2987464 |
| `Chain` | 0 | 0 | 3.94 | 3.88 | 3397372 | 2993724 |
| `ACPP/Faces` | 0 | 0 | 4.02 | 4.02 | 3257524 | 2797184 |
| `ACPP/Support` | 0 | 0 | 1.99 | 3.69 | 3175072 | 2784544 |
| `ACPP/Expect` | 0 | 0 | 2.63 | 3.81 | 3439548 | 2987920 |
| `FirstVertex` | 0 | 0 | 3.35 | 3.84 | 3393360 | 2987564 |
| `MarkedPath` | 0 | 0 | 3.10 | 3.86 | 3410428 | 2988328 |
| `SharedMiddle` | 0 | 0 | 2.20 | 3.78 | 3401880 | 2988132 |
| `ACPP/MixedVolume` | 0 | 0 | 6.11 | 4.11 | 3273588 | 2799864 |
| `ACPP/Defs` | 0 | 0 | 3.67 | 3.80 | 3405452 | 3007052 |
| `ACPP/Swap` | 0 | 0 | 4.34 | 3.90 | 3418636 | 2990672 |
| `ACPP/MixedVolumeRecursion` | 0 | 0 | 4.06 | 3.79 | 3182600 | 2800424 |
| `ACPP/Ridges` | 0 | 0 | 10.25 | 6.34 | 3472132 | 2982468 |
| `ACPP/CrossProduct` | 0 | 0 | 3.06 | 3.74 | 3453424 | 3018360 |
| `ACPP/CaseA` | 0 | 0 | 4.17 | 3.87 | 3425940 | 3012424 |
| `ACPP/CaseD` | 0 | 0 | 8.61 | 4.07 | 3591340 | 3113864 |
| `ACPP/Component` | 0 | 0 | 4.43 | 3.79 | 3439828 | 3012904 |
| `ACPP/Dual` | 0 | 0 | 3.86 | 3.73 | 3419568 | 3010128 |
| `ACPP/Promotion` | 0 | 0 | 3.89 | 3.88 | 3399448 | 2993516 |
| `ACPP/Shift` | 0 | 0 | 3.71 | 3.84 | 3396536 | 2995360 |
| `ACPP/MultiMixedVolume` | 0 | 0 | 6.24 | 3.87 | 3312228 | 2806124 |
| `ACPP/CaseC` | 0 | 0 | 5.68 | 3.85 | 3568928 | 3114420 |
| `ACPP/CaseDIneq` | 0 | 0 | 6.44 | 4.96 | 3654524 | 3107544 |
| `ACPP/Structure` | 0 | 0 | 3.68 | 5.04 | 3553852 | 3098920 |
| `ACPP/PairSeq` | 0 | 0 | 4.38 | 5.04 | 3446960 | 2992456 |
| `ACPP/SubspaceMixedVolume` | 0 | 0 | 5.03 | 5.09 | 3237468 | 2805228 |
| `ACPP/ChooseTriple` | 0 | 0 | 4.80 | 5.23 | 3540980 | 3103544 |
| `ACPP/KSSeq` | 0 | 0 | 3.20 | 4.86 | 3400844 | 3010060 |
| `ACPP/Lemma23` | 0 | 0 | 4.03 | 5.06 | 3418660 | 2999912 |
| `ACPP/SliceVolume` | 0 | 0 | 5.08 | 4.74 | 3576812 | 3112840 |
| `ACPP/FacetSystem` | 0 | 0 | 5.08 | 4.94 | 3325856 | 2809664 |
| `ACPP/Displacement` | 0 | 0 | 5.42 | 5.27 | 3656948 | 3111720 |
| `ACPP/CaseB` | 0 | 0 | 4.80 | 4.09 | 3537412 | 3103360 |
| `ACPP/KahnLinial` | 0 | 0 | 3.48 | 3.69 | 3414556 | 3013632 |
| `ACPP/Packing` | 0 | 0 | 3.46 | 3.75 | 3501860 | 3101280 |
| `ACPP/SlicePolytope` | 0 | 0 | 4.64 | 3.97 | 3552060 | 3116808 |
| `ACPP/FacetRecursion` | 0 | 0 | 9.27 | 4.29 | 3385880 | 2814156 |
| `ACPP/Theorem13` | 0 | 0 | 3.96 | 3.71 | 3519488 | 3106536 |
| `ACPP/KahnSaks` | 0 | 0 | 4.16 | 3.88 | 3575364 | 3146764 |
| `ACPP/SimplePolytope` | 0 | 0 | 8.92 | 3.91 | 3332236 | 2823272 |
| `ACPP/MixedVolumeMatrix` | 0 | 0 | 6.57 | 4.09 | 3452692 | 2921220 |
| `ACPP/SimpleApproximation` | 0 | 0 | 19.09 | 4.35 | 3632452 | 2941668 |
| `Main` | 0 | 0 | 2.35 | 3.75 | 3794868 | 3346636 |

## XVI.5 Axiom audit

Two complementary audits ran against the fresh `fresh16/` oleans:

1. **Environment-wide `Lean.collectAxioms` sweep** (`ExtractDecls16.lean`, exit 0, 3.22 s, 4,135,288 KB): inspected all **1,230** public non-internal declarations across all 71 modules (`MathProofs.PosetSharedMiddle.*` and `MathProofs.PosetPairShuffle`). Non-standard axioms found: **0**.
2. **Explicit `#print axioms` driver `Audit318p.lean`** (1,496 lines, SHA-256 `0814f3fb23ad173d876c5138a3644ccb82b238227aa58a7a09cfae4c77af481f`, exit 0, 2.85 s, 3,834,632 KB, output SHA-256 `212542cd784ced1229d3fefaa4fbea3d01097e12993f075f5100ce08e4ea0e66`): ran `#print axioms` on all **1,219** public `theorem`/`def` declarations across all 71 modules (covering all 324 prior declarations plus all 248 new Tranche 16 declarations) and `#check @` on all new declarations. Every single one of the 1,219 `#print axioms` reports contains only subsets of `{propext, Classical.choice, Quot.sound}` (or no axioms).

Key unconditional headline and Alexandrov–Fenchel axiom reports from `Audit318p.out`:

```
'PosetSharedMiddle.headline' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.acppParametric' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.citedInputs' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.acppLemma23' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.bftCaseB' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.ksPacking' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.kahnLinial' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.ksLogConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.alexandrovFenchelStronglyIsomorphic' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.alexandrovFenchelStronglyIsomorphicInner' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.alexandrovFenchelMixedVolumeInner' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.alexandrovFenchelMixedVolumeInnerLower' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.alexandrovFenchelMixedVolumeInnerLowerCentered' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.alexandrovFenchelMixedVolumeInnerLowerUnitVolume' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.mixedVolume_mul_le_sq_of_stronglyIsomorphic_centered' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.exists_simple_refinement' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.span_faceFacets_eq_orth' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.tendsto_mixedVolume_add_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.alexandrovFenchel_simple' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.mixedVolume_mul_le_sq_of_simple' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.isHyperbolic_mixedVolumeMatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.isHyperbolic_mixedVolumeMatrix_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.mixedVolumeMatrix_inh' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.mixedVolumeMatrix_pullEq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.mixedVolumeMatrix_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.mixedVolumeMatrix_pos_vec' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.exists_stronglyIsomorphicIn_support_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.IsSimpleIn.facet' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.facetGraph_connected' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.subspaceMixedVolume_pos_of_stronglyIsomorphicIn' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.subspaceMixedVolume_eq_sum_facets' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.subspaceMixedVolume_eq_sum_ridges' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.support_normalFace_ridgeNormal' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.mem_iff_forall_facetNormals' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.subspaceVolume_eq_sum_facets' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.subspaceVolume_pyramid_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.multiMixedVolume_eq_mixedVolume' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.minkowski_volume_finsetSum_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## XVI.6 Forbidden constructs and declaration names

Forbidden-construct regex scan across **all 71 `.lean` files** (searching both code and comments for `sorry`, `admit`, `native_decide`, declaration `axiom`, `unsafe`, `@[implemented_by`, `@[extern`, and `set_option`): **0 matches in every file (0 / 71 files)**. In particular, all 7 new modules and `Main.lean` have 0 matches in every column.

Both declaration-name checks ran against the fresh `fresh16/` oleans:

- **Root-name check (`Clash16.lean`, SHA-256 `0cc306c1af41408cf31d07af30a1806c9dfa3662eaf856d98d5ab79ca1da048f`, exit 0, 3.00 s, 4,163,092 KB):** checked 1,249 source-declared names across all 71 modules against the root environment:

```
ROOT CLASH: le_geom LogConcave.lean
ROOT CLASH: DependsOn Statement.lean
checked 1249 names
```

  (`DependsOn` in `Statement.lean` is the pre-existing root clash from Part I; `le_geom` is the pre-existing method `IsLCSeq.le_geom` inside `namespace IsLCSeq` in `ACPP/LogConcave.lean`.) **Zero new root clashes.**
- **Open-namespace check (`OpenCheck16.lean`, SHA-256 `7c31a8be2a5350167500afb53b2f963d1f2860bf06a347babf16143dda3882a0`, 994 public `PosetSharedMiddle.*` declarations under `open PosetSharedMiddle`, 3.50 s, 3,818,720 KB):** 993 of 994 resolve without ambiguity or error; the sole error (exit 1) is line 31 (`#check @DependsOn`, `Ambiguous term`, the pre-existing clash with `_root_.DependsOn`). **Zero new open-namespace ambiguities and zero unknown public declarations.**

## XVI.7 Negative control

`Neg318p.lean` (SHA-256 `f9b9fbee3e6634a7fba0f5faf06627c6c49281fe87680c838a080a0b2c627336`, exit 0, 1.85 s, 3,760,160 KB, output SHA-256 `a6f064afdb537c7cde4c2fa3b82b85a1eda07cdf257ffc07b343cacba5e91f03`) tests that injecting either a custom axiom or `sorry` into `headline_of_alexandrovFenchelMixedVolumeInnerLowerUnitVolume` surfaces transitively, while the actual unconditional proofs `alexandrovFenchelMixedVolumeInnerLowerUnitVolume` and `headline` depend only on the standard three axioms:

```
/root/projects/math/scratch/verify-318-cache/logs16/Neg318p.lean:9:8: warning: declaration uses `sorry`
'neg_headline' depends on axioms: [neg_alexandrovFenchelMVInnerLowerUnitVolume, propext, Classical.choice, Quot.sound]
'neg_headline_sorry' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_of_alexandrovFenchelMixedVolumeInnerLowerUnitVolume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.alexandrovFenchelMixedVolumeInnerLowerUnitVolume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.headline' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## XVI.8 Continuous integration

GitHub Actions (`Lean Action CI`) runs on the final Lean commit `666716c03` and the docs/paper commit `40e229dd0` (all earlier Tranche 16 WIP pushes `204a6b2a0` through `ce620a0ae` also passed):

| Commit | Event | Run | Status / Conclusion | Created → updated (UTC) |
|---|---|---|---|---|
| `40e229dd0` | pull_request | [49059430428](https://github.com/derekblair/math-proofs/actions/runs/49059430428) | success | 2026-12-13 03:02:16 → 2026-12-13 03:04:54 |
| `40e229dd0` | push (`brian/poset-shared-middle-budget-20261207`) | [49059427253](https://github.com/derekblair/math-proofs/actions/runs/49059427253) | success | 2026-12-13 03:02:14 → 2026-12-13 03:22:57 |
| `40e229dd0` | push (`lane/math-verify-318-wip-20261210`) | [49059429288](https://github.com/derekblair/math-proofs/actions/runs/49059429288) | in_progress | 2026-12-13 03:02:15 → 2026-12-13 03:02:19 |
| `666716c03` | pull_request | [49058919776](https://github.com/derekblair/math-proofs/actions/runs/49058919776) | success | 2026-12-13 02:56:21 → 2026-12-13 02:59:26 |
| `666716c03` | push (`brian/poset-shared-middle-budget-20261207`) | [49058916047](https://github.com/derekblair/math-proofs/actions/runs/49058916047) | in_progress | 2026-12-13 02:56:18 → 2026-12-13 02:56:22 |
| `666716c03` | push (`lane/math-verify-318-wip-20261210`) | [49058918033](https://github.com/derekblair/math-proofs/actions/runs/49058918033) | success | 2026-12-13 02:56:19 → 2026-12-13 03:16:41 |

In all completed CI runs (`49058919776`, `49058918033` on `666716c03`; `49059430428`, `49059427253` on `40e229dd0`), CI ended `Build completed successfully (18668 jobs).` (+14 jobs = 7 new modules × 2 jobs over Part XV's 18,654 jobs), with zero `error:`, zero `sorry`, and zero unexpected warnings on any PR module (`other_warns=0`, `errs=0`). In particular, both `49058918033` (push to WIP branch on `666716c03`) and `49059427253` (push to PR branch on `40e229dd0`) found no cache and compiled all **71 PR modules from scratch** (`built=71; replayed=0`); the `pull_request` runs restored cache (`49058919776`: `built=8; replayed=34`; `49059430428`: `built=0; replayed=37`). The only Lake messages on the 7 new modules are the expected module-system notices on the 3 new direct Mathlib importers (`MultiMixedVolume`, `FacetRecursion`, `SimplePolytope`), bringing total direct Mathlib importers in the 71-module closure to 37 (34 prior + 3 new).

## XVI.9 Mathlib

The pinned Mathlib (`56a005855ea17e0b0958f73ec801ae140b0a1679`) is unchanged. The 7 new modules add three direct Mathlib imports (`Mathlib.GroupTheory.Perm.Fin` in `MultiMixedVolume.lean`, `Mathlib.Logic.Relation` in `FacetRecursion.lean`, and `Mathlib.Analysis.Convex.KreinMilman` in `SimplePolytope.lean`), bringing direct Mathlib importers in the 71-module closure from 34 to 37. All convex-geometry machinery (multi-polytope mixed volumes, subspace mixed volumes, H-representations, facet/ridge recursion, facet-graph connectivity, simple polytope perturbations, mixed volume matrices, and simple refinement) is proved from scratch in `ACPP/`.

## XVI.10 Paper and `CONTENTS.md`

- `preprints/poset-shared-middle-budget/paper.tex` (SHA-256 `8c6b2b4773ef0ec4e3bb3c7bde784ab979e0d806f9a49992ee4a5fa6e36413cf`) is updated with Section 21 (`\label{sec:afproof}`, Theorems 21.1–21.7 covering multi-polytope and subspace mixed volumes, H-representation, distinguished-polytope facet recursion, facet-graph connectivity, simple-polytope support perturbations, mixed volume matrix hyperbolicity, generic H-representation simple refinement, simultaneous Minkowski smoothing, and unconditional `headline`), Table 8 in Section 22, updated abstract, Introduction, Remarks, and "What is not claimed". Pure ASCII (`non_ascii=0`), zero duplicate labels, zero missing references or citations, balanced environments.
- **`Paper318p.lean` name & axiom check** (SHA-256 `5ca00cab8dc799ad952e7babed15d5fd1d47a5a6e9939d397d6e4a30ac833b72`, output SHA-256 `8da76ba069bc1dc4f6e94e95a3ce4e7431b0ae2aed0eba18ddf6828295288856`): extracted all **401** `\lean{...}` declaration identifiers from `paper.tex` and checked `#print axioms` and `#check @` against `fresh16/` oleans — **exit 0**: 399 report only `propext`, `Classical.choice`, `Quot.sound`, and 2 (`F_four`, `Imposed`) report no axioms.
- **Historical PDF notice (`preprints/poset-shared-middle-budget/paper.pdf`):** `dominic` has only bare `texlive-base`/`texlive-binaries` (`pdftex`/`xetex`/`luatex` plain TeX) without `pdflatex`, `latex.ltx`, `article.cls`, `tectonic`, or any TeX Docker image, and standing fleet rules prohibit unauthorized fresh software installs. Per `math-proofs` precedent, the committed 46-page tranche-15 `paper.pdf` (SHA-256 `9a04ff1a078e6081deeef592e9daf61c72d58c513556a39e03af3827586f7855`) is preserved intact and documented as historical in `preprints/poset-shared-middle-budget/README.md` and `CONTENTS.md` pending offline Tectonic regeneration (`SOURCE_DATE_EPOCH=1796860800 tectonic --only-cached --untrusted --keep-logs paper.tex`) on a TeX-equipped host.

## XVI.11 Exact remaining gap

- **Mathematical / Lean gap: NONE.** `AlexandrovFenchelMixedVolumeInnerLowerUnitVolume` is proved unconditionally, and `PosetSharedMiddle.headline : Headline` is proved unconditionally on standard axioms alone across 71 fresh-built, `leanchecker`-replayed modules.
- **Mechanical artifact gap:** Recompile `preprints/poset-shared-middle-budget/paper.pdf` from the updated, verified `paper.tex` on a host with Tectonic/LaTeX installed.

## XVI.12 Files changed by this lane

- `lean/MathProofs/PosetSharedMiddle/ACPP/MultiMixedVolume.lean` (new)
- `lean/MathProofs/PosetSharedMiddle/ACPP/SubspaceMixedVolume.lean` (new)
- `lean/MathProofs/PosetSharedMiddle/ACPP/FacetSystem.lean` (new)
- `lean/MathProofs/PosetSharedMiddle/ACPP/FacetRecursion.lean` (new)
- `lean/MathProofs/PosetSharedMiddle/ACPP/SimplePolytope.lean` (new)
- `lean/MathProofs/PosetSharedMiddle/ACPP/MixedVolumeMatrix.lean` (new)
- `lean/MathProofs/PosetSharedMiddle/ACPP/SimpleApproximation.lean` (new)
- `lean/MathProofs/PosetSharedMiddle/Main.lean` (imports 7 new modules; proves unconditional `headline` and 12 intermediate unconditional theorems; preserves all earlier conditional theorems)
- `lean/docs/poset-shared-middle-budget.md`, `preprints/poset-shared-middle-budget/paper.tex`, `preprints/poset-shared-middle-budget/README.md` (new), `CONTENTS.md`
- `VERIFY-318.md` (this Part XVI, verdict-history row, and supersession note)

# Part XVII: independent re-verification, lane `math-formalize16r-318` resume (dominic), 2026-12-13

- **Brief.** Resume tranche 16 after a model switch and check the worktree state first-hand before continuing. Bar: PASS only if `Headline` is unconditional, from a fresh build, with zero `sorry`/`admit`/`native_decide`, `#print axioms` showing only standard axioms, and the paper PDF present.
- **State found.** The worktree was at `88f4c5ea8` (Part XVI report commit). `origin/brian/poset-shared-middle-budget-20261207` was one commit ahead at `1c8dcf34e` ("Regenerate paper.pdf from tranche-16 paper.tex (49pp, coordinator TinyTeX build)"). **PR #318 is already MERGED**: Derek Blair merged it at 2026-12-13T04:58:39Z, head `1c8dcf34e`, merge commit `bf871a338`. Since then `origin/master` has moved to `26614aa2e` (merge of PR #296), and `1c8dcf34e` is an ancestor of it. This lane merged nothing, did not un-draft, and posted no PR comment.
- **Master sync.** `git diff --name-only 1c8dcf34e...origin/master` touches none of the 71 closure modules, `lakefile.lean`, `lake-manifest.json` or `lean-toolchain`. In the paper directory and `VERIFY-318.md` it changes nothing; in `CONTENTS.md` it adds other entries only. The local trial merge of `origin/master` gave a tree byte-identical to `origin/master` (`git diff --quiet` exit 0), so this Part's commit sits directly on `origin/master` `26614aa2e`.
- **Toolchain.** Lean 4.35.0 (`verify-138-cache/elan`), Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`; the package checkout used for prebuilt Mathlib is at that revision and has an identical `lake-manifest.json`. Nothing was installed or removed. Builds ran one at a time on the workshop volume, under `nice -n 10 taskset -c 8-15`, with a 105 GiB free-space guard on `/` and `/mnt/HC_Volume_107098187`. Free space: `/` 117 → 114 GiB, workshop 535 → 530 GiB.

## Verdict: PASS

`PosetSharedMiddle.headline : PosetSharedMiddle.Headline` is proved unconditionally from a fresh build, using only `propext`, `Classical.choice` and `Quot.sound`, with zero `sorry`/`admit`/`native_decide`, and the paper PDF (49 pages) is committed and states that result. The single remaining gap of Part XVI (§XVI.11, the PDF) is closed.

## XVII.1 Sources examined

The Lean sources at `1c8dcf34e` and at `master` `26614aa2e` are identical to `666716c03`. The Part XVI SHA-256 values hold, for example `Main.lean` `8df181dfa1a0…` and `ACPP/SimpleApproximation.lean` `3d2b6e79e553…`. `Statement.lean` has one commit in its history (`212e94b78`), and `git diff 728efcb20 HEAD -- Statement.lean ACPP/MixedVolume.lean` is empty.

## XVII.2 Fresh build and replay

Driver `rebuild16r.py` (SHA-256 `b617cc7e0925239b82733bdc8b36f04208ee9071ffb972e47a34035da869234f`) computes the transitive `MathProofs.*` import closure of `MathProofs.PosetSharedMiddle.Main` (71 modules). It builds them into a new empty directory `verify-318-cache/fresh16r/` with `lean -DwarningAsError=true -R . -o … -i …`, then runs `leanchecker <module>` on each.

```
closure: 71 modules; start 2026-12-13T18:38:45Z
[build 70/71] exit=0  23.12s MathProofs.PosetSharedMiddle.ACPP.SimpleApproximation ''
[build 71/71] exit=0  86.85s MathProofs.PosetSharedMiddle.Main ''
[replay 71/71] exit=0   3.75s MathProofs.PosetSharedMiddle.Main ''
end 2026-12-13T18:50:23Z replay_fails=0
EXIT=0
```

All 142 steps (71 builds, 71 replays) exited 0. Output was empty except for the two expected standard-axiom info lines from `PosetPairShuffle`. Control: `leanchecker MathProofs.PosetSharedMiddle.NoSuchModule` exited 1 (`Could not find any oleans for: MathProofs.PosetSharedMiddle.NoSuchModule`).

## XVII.3 Statement and axiom audit

`Audit16r.lean` (SHA-256 `9e7408e04fabbd15db8dec97b229d238279ceb7d504aebbb9d4052790587d39c`, exit 0, output SHA-256 `18fcaf65e522f0e9f78df066eab23d1f96e789575d0a733985a33725ff0ee7f1`) does three things. It prints `Headline`. It checks `(headline : Headline)`. It checks by `rfl` that `Headline` equals the explicit formula `∀ D, 4 ≤ D → ∀ (α : Type) [PartialOrder α] [Fintype α], (∃ x y, Incomp x y) → IsThin α D → c0 + 1/(12 F D) < balance α`. Then it sweeps `collectAxioms` over every non-internal `PosetSharedMiddle.*`/`PosetPairShuffle.*` constant:

```
PosetSharedMiddle.headline : PosetSharedMiddle.Headline
'PosetSharedMiddle.headline' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.alexandrovFenchelMixedVolumeInnerLowerUnitVolume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.alexandrovFenchelStronglyIsomorphic' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.ksLogConcave' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.acppParametric' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.alexandrovFenchel_simple' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.exists_simple_refinement' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.facetGraph_connected' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.isHyperbolic_mixedVolumeMatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.multiMixedVolume_eq_mixedVolume' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.headline_bound_lt_half' depends on axioms: [propext, Classical.choice, Quot.sound]
swept 1312 declarations, nonstandard=0
```

Negative control `Neg16r.lean` (SHA-256 `b361ce5f8ca80299b2faede63fc50d0789313dbe7cd11349c4aed277bcf70c4f`, exit 0): `negH`, proved from a custom axiom, reports `[negAx, propext, Classical.choice, Quot.sound]`; `negS`, proved by `sorry`, reports `[propext, sorryAx, Classical.choice, Quot.sound]`; `PosetSharedMiddle.headline` reports `[propext, Classical.choice, Quot.sound]`.

## XVII.4 Forbidden constructs

`grep -rlE "sorry|admit|native_decide|^\s*axiom |implemented_by|@\[extern|unsafe|set_option|ofReduceBool|addDecl|run_cmd"` over `lean/MathProofs/PosetSharedMiddle/` and `lean/MathProofs/PosetPairShuffle.lean` (71 files) matched **0 files**.

## XVII.5 Paper and `CONTENTS.md`

- `preprints/poset-shared-middle-budget/paper.pdf`: 49 pages, SHA-256 `9f9f893f62ee96c4e485e5bf63cd2827f824ba464aea5398b680e7be19ca2627`, pdfTeX-1.40.29, created 2026-12-13T04:29:13Z by the coordinator from `paper.tex` (SHA-256 `8c6b2b4773ef0ec4e3bb3c7bde784ab979e0d806f9a49992ee4a5fa6e36413cf`). The `pdftotext` output contains the abstract's unconditional claim, Section 21 and Theorem 21.8 ("Unconditional headline margin; Lean headline"). It has no `??` unresolved references.
- The Part XVI name checker was re-run against `fresh16r/` (`check_paper_names16r.py`): 401 `\lean{...}` names, exit 0. The output is byte-identical to Part XVI's (`Paper16r.lean` SHA-256 `5ca00cab8dc7…`, output SHA-256 `8da76ba069bc…`).
- `CONTENTS.md`: the "PDF (historical)" link label and the sentence calling the committed PDF the historical 46-page build pending regeneration are replaced by a plain PDF link and the 49-page build. This is the only non-report change in this Part.

## XVII.6 Continuous integration

On PR head `1c8dcf34e`, `Lean Action CI` succeeded in run `49067017692` (pull_request, 04:31:27 → 04:34:02Z) and run `49067013246` (push, 04:31:23 → 04:57:35Z). The three most recent `master` push runs (through `26614aa2e`) also succeeded. The CI for this Part's commit is recorded after the push, in the lane's final report.

## XVII.7 Exact remaining gap

None. The Lean, mathematical and paper gaps are all closed. This Part's commit (receipt plus the `CONTENTS.md` wording) sits on `master` `26614aa2e` and was pushed as a fast-forward to `brian/poset-shared-middle-budget-20261207` and `lane/math-verify-318-wip-20261210`. PR #318 is already merged, so landing this commit on `master` needs a follow-up merge by the coordinator.

# Part XVIII — Tranche 16 audit reconciliation, 2026-12-13

**PASS.** `PosetSharedMiddle.headline : PosetSharedMiddle.Headline` is unconditional. There is no remaining Alexandrov–Fenchel hypothesis. This part corrects the count in §XVI.5 and its history row. The verdict of Part XVII stands.

## XVIII.1 What was checked

At resume, both remote branches pointed to `4dc02b4da3c435b966d4c031007689534d75134c`. PR #318 had already merged at `bf871a338`. The branch contains `master` `26614aa2e`. The [PR check](https://github.com/derekblair/math-proofs/actions/runs/49067017692), [PR head push](https://github.com/derekblair/math-proofs/actions/runs/49067013246) and [master build](https://github.com/derekblair/math-proofs/actions/runs/49124365486) all succeeded.

| Command or check | Result |
|---|---|
| `git merge-base --is-ancestor origin/master HEAD` | Exit 0 |
| `git diff --exit-code 728efcb20 HEAD -- lean/MathProofs/PosetSharedMiddle/{Statement,ACPP/MixedVolume}.lean` | Exit 0. The original definitions and hypotheses are unchanged. |
| `git diff --exit-code 1c8dcf34e HEAD -- lean/MathProofs/PosetSharedMiddle lean/MathProofs/PosetPairShuffle.lean lean/lakefile.lean lean/lake-manifest.json lean/lean-toolchain preprints/poset-shared-middle-budget` | Exit 0. The merged PR and the branch use identical proof inputs and paper. |
| Follow project imports from `MathProofs.PosetSharedMiddle.Main` and compare every source blob with `git ls-tree -r` at `666716c03`, `1c8dcf34e`, `origin/master` and `HEAD` | Exit 0. All four trees agree on exactly 71 modules. All eight SHA-256 digests in §XVI.3 match. |
| Match those modules one-to-one with the fresh `.olean` files and both sets of per-module logs from §XVII.2 | Exit 0. All 71 `lean -DwarningAsError=true` builds and all 71 `leanchecker` replays exited 0. |
| Repeat the §XVII.4 `grep` scan on the same 71 files | Exit 1, zero matches, including zero `sorry`, `admit` and `native_decide`. |

## XVIII.2 Exact axiom count

The original output has the SHA-256 recorded in §XVI.5, `212542cd784ced1229d3fefaa4fbea3d01097e12993f075f5100ce08e4ea0e66`. The old parser stopped at the first apostrophe in a Lean name. It counted 1,219 results and skipped `PromSteps.fix_lt'`, `TripleShape.xz'`, `bftLemma51'`, `mixedVolume_comp_smul_volume'`, `packLam_le_of_le'`, `pairSeq_two_le'` and `prob_before_ge_three'` in `PosetSharedMiddle`. Lean had printed all seven. Matching the closing quote immediately before the dependency phrase recovers every result, including wrapped axiom lists.

Running the following with `python3` in the §XVI.5 audit directory exited 0 and printed `1226 41 1185`. Of the 1,226 distinct requests, 41 use no axioms and 1,185 use only standard axioms.

```python
from pathlib import Path
import re

driver = Path("Audit318p.lean").read_text()
output = Path("Audit318p.out").read_text()
names = re.findall(r"^#print axioms (\S+)$", driver, re.M)
rows = re.findall(
    r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
    output, re.M)
assert len(names) == len(set(names)) == 1226
assert [name for name, _ in rows] == names
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, body in rows:
    used = {a.strip() for a in body.split(",") if a.strip()}
    assert used <= allowed, (name, used)
    if name == "PosetSharedMiddle.headline":
        assert used == allowed
print(len(rows), sum(not body for _, body in rows), sum(bool(body) for _, body in rows))
```

The headline, the previously outstanding inequality and the connectivity theorem report the following in `Audit318p.out`.

```text
'PosetSharedMiddle.headline' depends on axioms: [propext, Classical.choice, Quot.sound]
'PosetSharedMiddle.alexandrovFenchelMixedVolumeInnerLowerUnitVolume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PosetSharedMiddle.facetGraph_connected' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The `open PosetSharedMiddle` check in §XVI.6 covers 994 names. Its only ambiguity is the existing `DependsOn` at line 31, which `Audit318p.lean` qualifies as `PosetSharedMiddle.DependsOn`. The separate paper audit contains 401 axiom reports, all standard or empty.

## XVIII.3 Paper and scope

`pdfinfo`, `sha256sum` and `pdftotext -layout` exited 0 on `preprints/poset-shared-middle-budget/paper.pdf`. It has 49 pages and SHA-256 `9f9f893f62ee96c4e485e5bf63cd2827f824ba464aea5398b680e7be19ca2627`. Theorem 21.8 on page 40 gives the same strict inequality, non-chain assumption and range bound for `D ≥ 4` as `Headline`. Section 23 distinguishes the strongly isomorphic polytopes used here from arbitrary convex bodies. The `CONTENTS.md` entry links to this PDF. The proof sources and paper require no change.
