# Mathematics manuscript collection

**13 catalogued manuscripts covering 16 result families** *(plus [`preprints/rule129/`](preprints/rule129/), the Erdős–Gyárfás doubling-density preprint [`preprints/erdos-gyarfas-doubling-density-December-9-2026/`](preprints/erdos-gyarfas-doubling-density-December-9-2026/), the nested-threshold site-frontier preprint [`preprints/nested-threshold-site-frontier-December-10-2026/`](preprints/nested-threshold-site-frontier-December-10-2026/), the ternary Hamming burning preprint [`preprints/ternary-hamming-burning-December-9-2026/`](preprints/ternary-hamming-burning-December-9-2026/), the height-six Frankl preprint [`preprints/frankl-height-six-near-floor-December-10-2026/`](preprints/frankl-height-six-near-floor-December-10-2026/), the Erdős–Gyárfás diameter-four hub preprint [`preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/`](preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/), and 22 post-scope Seam B / Seam C preprints under [`preprints/`](preprints/)).*

[**Read the overview PDF**](overview.pdf) ([LaTeX source](overview.tex)).

Named Lean statements are checked; not every manuscript claim has an end-to-end formalization. Manuscripts are organized into families — each family groups a principal result with companion arguments, consequences, or alternative proofs.

Built with **Lean 4.34.1** + **Mathlib v4.34.1**. See [`lean/formalization.yaml`](lean/formalization.yaml) and [`lean/docs/`](lean/docs/) for per-family verification status, Comparator challenges, and axiom dependencies.

The corrected `.tex` sources govern the October 23–24, 2026 changes. The overview, ES identity, ES barrier, `r47-sat184`, sieve-inverse, and absorption-forcing PDFs are historical pre-correction artifacts pending regeneration; see each preprint's `README.md`.

## Formalization-only entry

**018. Matrix exponent, Theorem 2.2 Part 1.** [Lean network construction and sorting upper bound](lean/docs/018.md). This formalizes the known Part 1 construction only; it does not establish the full theorem or an exponent bound.

## Manuscript map

Each result description is followed by its constituent manuscripts and their abstracts. Paper titles link directly to PDFs.

<table>
<thead><tr><th>Result</th></tr></thead>
<tbody><tr>
<td>

<a name="family-001"></a>**001. Erdős–Straus identities and obstructions.** Proves positive natural covering witnesses for `n ≡ 217 (mod 264)`, the exact six covered subclasses modulo 9240 with one-out-of-eleven residue counts, and CRT escape from explicit local quadratic obstructions on square classes modulo 840. ([Lean](lean/docs/001.md))

</td>
</tr></tbody>
<tbody><tr>
<td>

&emsp;[An Erdős–Straus Covering Identity for n ≡ 217 (mod 264)](preprints/erdos-straus-identity-217mod264-October-3-2026/paper.pdf) *(historical PDF; [README](preprints/erdos-straus-identity-217mod264-October-3-2026/README.md))*

Gives a Lean formalization of the covering identity `4/n = 1/((n+3)/4) + 1/(n(n+3)) + 1/(n(n+3)/11)` for every natural `n ≡ 217 (mod 264)` with positive integral denominators, covering the prime 1009 and one-eleventh of each of the six hard square residue classes modulo 840. The former novelty claim is withdrawn in light of Lopez (2024), arXiv:2206.10319v4.

</td>
</tr></tbody>
<tbody><tr>
<td>

&emsp;[CRT Escape from Local Quadratic Obstructions on Square Classes Modulo 840](preprints/erdos-straus-finite-identity-barrier-October-4-2026/paper.pdf) *(historical PDF; [README](preprints/erdos-straus-finite-identity-barrier-October-4-2026/README.md))*

Proves a scoped Chinese Remainder Theorem escape theorem via Mathlib's general Dirichlet theorem: for finitely many progressions `Aᵢ t + Bᵢ` with `8 ∣ Aᵢ` where each `Bᵢ` has an explicit odd-prime nonsquare or mod-8 obstruction, infinitely many primes in each of `{1, 121, 169, 289, 361, 529} (mod 840)` avoid every progression. The Schinzel–Mordell implication from integer polynomial identities remains unformalized.

</td>
</tr></tbody>
<tbody><tr>
<td>

<a name="family-002"></a>**002. Collatz convergent control (gap-factor theory).** Proves general continued-fraction identities, analytic `sinh` and convexity estimates, C26 margin-duality trichotomy, C29 strict interior discrepancy positivity, the C64/C64b hump-law identity kernel, and unique odd-block minimization of the explicit analytic gap factor under C22's quantitative hypotheses. ([Lean](lean/docs/002.md))

</td>
</tr></tbody>
<tbody><tr>
<td>

&emsp;*Preprint in preparation — see [`lean/docs/002.md`](lean/docs/002.md) and [CC-001](#cc-001).*

</td>
</tr></tbody>
<tbody><tr>
<td>

<a name="family-003"></a>**003. Erdős–Straus witness-complex and QR-core theory.** Proves witness-complex vacuity and fiber-collision arithmetic, T1/T2 prime-square obstructions, actual unit/square CRT cardinality `|Q| = |S|/2^k` modulo `24 ∏ p`, positive natural covering witnesses for all three mod-7 universal families and 5/7 forcing classes, descent transfer kernels, and a pair-specific SDR endgame. ([Lean](lean/docs/003.md))

</td>
</tr></tbody>
<tbody><tr>
<td>

&emsp;*Preprint in preparation — see [`lean/docs/003.md`](lean/docs/003.md) and [ES-003](#es-003).*

</td>
</tr></tbody>
<tbody><tr>
<td>

<a name="family-004"></a>**004. Girth-5 extremal graphs.** Proves corrected local three-vertex reattachment feasibility, cycle exclusion and `emittedGraph` girth-≥5 preservation, exact unordered-edge balance `e(G') + D = e(G) + score`, and derives the score ceiling, three-vertex rigidity, and gap `−1` from global edge maximality. ([Lean](lean/docs/004.md))

</td>
</tr></tbody>
<tbody><tr>
<td>

&emsp;*Preprint in preparation — see [`lean/docs/004.md`](lean/docs/004.md) and [G5-001](#g5-001).*

</td>
</tr></tbody>
<tbody><tr>
<td>

<a name="family-005"></a>**005. q-adic classification of Erdős–Straus witnesses.** Proves the conditional branch-1 q-adic valuation bound `v_q(r) ≤ v_q(A)` under explicit QQ/M23/R74 inputs, independent bounds `α ≤ 1` and `ρ ≤ 1` without R74, and a concrete generic type-`(0,1)` witness showing R74 cannot simply be deleted. ([Lean](lean/docs/005.md))

</td>
</tr></tbody>
<tbody><tr>
<td>

&emsp;*Preprint in preparation — see [`lean/docs/005.md`](lean/docs/005.md) and [QA-001](#qa-001).*

</td>
</tr></tbody>
<tbody><tr>
<td>

<a name="family-006"></a>**006. Saturated Sidon sets.** Kernel-checks a saturated 9-element Sidon subset of `[1, 184]`, the general unique-extension saturation lemma, nine displayed one-hole 183-coverage sets with saturated 10-element extensions, and two counterexamples refuting the C28 gate conjecture. ([Lean](lean/docs/006.md))

</td>
</tr></tbody>
<tbody><tr>
<td>

&emsp;[A Saturated 9-Element Sidon Set in [1,184]: A Kernel-Checked Finite Witness](preprints/r47-sat184-October-7-2026/paper.pdf) *(historical PDF; [README](preprints/r47-sat184-October-7-2026/README.md))*

Exhibits `A⋆ = {16, 62, 66, 74, 88, 104, 117, 122, 123} ⊂ [1, 184]` and proves by Lean's kernel that all 45 pair sums are distinct and all 175 complementary positions in `[1, 184]` are blocked, alongside kernel checks of nine one-hole rows and two C28 counterexamples.

</td>
</tr></tbody>
<tbody><tr>
<td>

<a name="family-007"></a>**007. Erdős–Straus fiber compatibility and suppression.** Proves the prime-power and composite-modulus Fiber-Compatibility Theorems, fiber-`{6, 11}` thinned-tiling impossibility, composite suppression and tower-refinement operator laws, branch-2 degeneracy, the 92-identity `s ≡ 73 (mod 264)` covering family, and the formal mod-8 refutation of the naive claim. ([Lean](lean/docs/007.md))

</td>
</tr></tbody>
<tbody><tr>
<td>

&emsp;[Fiber-Compatibility and Composite Suppression in Erdős–Straus Covering Families](preprints/fiber-compatibility-composite-suppression-October-11-2026/paper.pdf) *([README](preprints/fiber-compatibility-composite-suppression-October-11-2026/README.md))*

Reports five formalized components on residue-covering families for `4/n = 1/x + 1/y + 1/z`: the forced Hensel digit involution `A_r` characterizing inverse closure for prime powers and composites `m = nD` (`D ∣ n`), thinned-tiling obstructions on fibers `{6, 11}`, composite suppression coefficients and T4–T8 R-operators, and branch-2 degeneracy with the divisor-closed family identity.

</td>
</tr></tbody>
<tbody><tr>
<td>

<a name="family-008"></a>**008. Sidon hole suppression and absorption.** Proves the hole-capability margin dichotomy, saturation-forcing lemmas, absorbed-regime exclusions for `R ∈ {1, 2, 3, 6}`, and the repaired self-bound `c ≤ 320` for absorbed quads with `13 ∣ h`, `13 ∤ R`, `R ∣ 30030`. ([Lean](lean/docs/008.md))

</td>
</tr></tbody>
<tbody><tr>
<td>

&emsp;[Hole Suppression and Absorption in Saturated Sidon Families](preprints/hole-suppression-absorption-October-11-2026/paper.pdf) *([README](preprints/hole-suppression-absorption-October-11-2026/README.md))*

Formalizes hole-suppression finite-set lemmas (`t2_iff`, `t5_saturation`, `t5_double_saturation`), the T5′ arithmetic exclusions for `R ∈ {1, 2, 3, 6}`, and the corrected T4 self-bound `c ≤ 320` in the absorbed `13 ∣ h` regime.

</td>
</tr></tbody>
<tbody><tr>
<td>

<a name="family-009"></a>**009. Translation marches and dip mechanics.** Proves blocked-set translation rigidity, deterministic forward/backward hole sweeping for saturated and unsaturated Sidon seeds, corrected chain-width bounds, hole-twin forcing at chain dips, and sliding-window dip-march mechanics with `φ`-duality. ([Lean](lean/docs/009.md))

</td>
</tr></tbody>
<tbody><tr>
<td>

&emsp;[Translation Marches, Hole-Twin Dips, and Dip-March Mechanics](preprints/translation-march-dip-October-11-2026/paper.pdf) *([README](preprints/translation-march-dip-October-11-2026/README.md))*

Develops the blocked-set theory of translating Sidon subsets of `[1, N]`: holes of `A + t` match shadow gaps of the raw blocked set `W(A)` in a sliding window, extending to unsaturated seeds with additive bounds, clean-window hole-twin forcing, and exact continuation/break/reset/perfect window classification.

</td>
</tr></tbody>
<tbody><tr>
<td>

<a name="family-010"></a>**010. Sub-family dichotomy and ladder ceilings.** Proves the R245 generalized Erdős–Straus sub-family identity, staged prime-valuation admission pinning and `A₀`-constancy extensions, repaired conditional split/layered dichotomy, and the two-sided march ladder-length ceiling. ([Lean](lean/docs/010.md))

</td>
</tr></tbody>
<tbody><tr>
<td>

&emsp;[Sub-Family Dichotomy and Ladder Ceilings: Generalized Erdős–Straus Identities, Admission Pinning, and the March Ladder Bound](preprints/subfamily-ladder-ceiling-October-11-2026/paper.pdf) *([README](preprints/subfamily-ladder-ceiling-October-11-2026/README.md))*

Establishes the explicit infinite family `4/(M't + s) = 1/x + 1/(nAC) + 1/(BC)` on `s ≡ -m + 4qeV₀ (mod 4qeA₀)`, its admission criterion and `A₀`-constancy, the repaired conditional split/layered dichotomy (documenting the refutation of the unconditional form), and the two-sided ladder ceiling for hole-twin marches.

</td>
</tr></tbody>
<tbody><tr>
<td>

<a name="family-011"></a>**011. Sigma transfer and fiber overlap.** Proves `σ`-spectrum Pareto down-set membership, T5 locality, T6 independence models, reflection-dual exclusion, the Sidon autocorrelation bound `|A ∩ (A + t)| ≤ 1`, distinct pair-sum fiber overlap `≤ 1`, and conditional top-interval sparsity. ([Lean](lean/docs/011.md))

</td>
</tr></tbody>
<tbody><tr>
<td>

&emsp;[Sigma Transfer and Fiber Overlap: Pareto Transitions of the March-Graph Spectrum and the Sidon Fiber-Overlap Bound](preprints/sigma-transfer-fiber-overlap-October-11-2026/paper.pdf) *([README](preprints/sigma-transfer-fiber-overlap-October-11-2026/README.md))*

Formalizes Pareto transition locality, abstract independence models, and reflection-dual exclusion for the march-graph `σ`-spectrum together with the single-point overlap bound for distinct pair-sum fibers of Sidon sets.

</td>
</tr></tbody>
<tbody><tr>
<td>

<a name="family-012"></a>**012. Abstract locks and transition DAGs.** Proves the repaired consecutive-firing laws for abstract lock frames (with sharpness witness `W = {0, 2}`), the axiom-free D7′ dual-ascent barrier on Pareto transition DAGs, reflection-cardinality invariance, and finite-DAG ascent-depth bounds. ([Lean](lean/docs/012.md))

</td>
</tr></tbody>
<tbody><tr>
<td>

&emsp;[Abstract Locks and Transition DAGs: Repaired Consecutive-Firing Laws, the Dual-Ascent Barrier, and Ascent-Depth Bounds](preprints/abstract-lock-transdag-October-11-2026/paper.pdf) *([README](preprints/abstract-lock-transdag-October-11-2026/README.md))*

Axiomatizes firing behavior of lock frames (repairing T3(iii) after the `W = {0, 2}` counterexample) and proves the axiom-free order-theoretic dual-ascent barrier (`no_dual_target_demote`, `no_dual_source_promote`), reflection cardinality preservation, and finite-DAG ascent-depth bounds.

</td>
</tr></tbody>
<tbody><tr>
<td>

<a name="family-013"></a>**013. Void frames and defect calculus.** Proves void-frame union-identity and zero-triple laws V1–V8, void-exclusion locks, the parameterized annotated defect monoid `N′_W`, D2(c) repair and maximal-family tiling, defect-homomorphism rigidity (H1), non-additivity of literal products (C4), and mixed-family splitting witnesses. ([Lean](lean/docs/013.md))

</td>
</tr></tbody>
<tbody><tr>
<td>

&emsp;[Void Frames, Defect Calculus, and Defect Homomorphisms](preprints/void-frames-defect-October-11-2026/paper.pdf) *([README](preprints/void-frames-defect-October-11-2026/README.md))*

Develops the algebra of void frames from union-forcing laws V1–V8 through the parameterized defect monoid `N′_W`, proving that every monoid homomorphism into a cancellative additive monoid is zero and that literal products of nontrivial families are never defect-additive.

</td>
</tr></tbody>
<tbody><tr>
<td>

<a name="family-014"></a>**014. ES absorption order and forcing spectrum.** Proves the ES absorption partial order, datum-equality characterization under `G.C.Nonempty`, redundancy-rank superadditivity and absorption collapse under `H.C.Nonempty`, singleton factorization in a finite ambient family `𝒢 ⊇ S`, the ES forcing-spectrum partition, and checked components of the forcing decomposition. ([Lean](lean/docs/014.md))

</td>
</tr></tbody>
<tbody><tr>
<td>

&emsp;[Absorption Order and Forcing Spectrum in Erdős–Straus Families](preprints/es-absorption-forcing-October-11-2026/paper.pdf) *(PDF superseded; [README](preprints/es-absorption-forcing-October-11-2026/README.md))*

Studies the absorption order and redundancy rank `ρ` on Erdős–Straus union groups (with repaired local nonemptiness and finite ambient-family hypotheses), the forcing-spectrum partition S2(a)′/S2(b–d)/S3/S4, and the checked CRT/scaling/filter/cardinality components of the forcing decomposition.

</td>
</tr></tbody>
<tbody><tr>
<td>

<a name="family-015"></a>**015. Sieve inversion and branch isolation.** Proves by pure kernel proofs the 44-CRT selectivity equivalence, exact six-class support and multiplicative inverse closure modulo 3960, exact projection equality at `q = 19`, and the H-clique u-branch isolation and u-side degree bound lemmas. ([Lean](lean/docs/015.md))

</td>
</tr></tbody>
<tbody><tr>
<td>

&emsp;[Sieve Inversion and Branch Isolation](preprints/sieve-inverse-branch-isolation-October-11-2026/paper.pdf) *(historical PDF; [README](preprints/sieve-inverse-branch-isolation-October-11-2026/README.md))*

Characterizes the refined sieve's six-class inverse-closed support modulo 3960 via the 44-CRT selectivity channel (kernel-checked with former `native_decide` calls removed) and proves the u-branch isolation and u-side degree bound lemmas for H-cliques.

</td>
</tr></tbody>
<tbody><tr>
<td>

<a name="family-017"></a>**017. Jacobi–Stirling weighted-sum obstructions.** Proves five explicit non-real-rooted nonnegative combinations beyond the five positive Ma–Wang families, with recurrence-to-coefficient equalities, degrees, and exact Laguerre certificates. The exact root counts and the global minimum `k = 13` are computational; the [Lean scope](lean/docs/017.md) records the actual kernel verification status. Prior public `(13,7)` and `(14,8)` obstructions are credited; this does not refute the stated Ma–Wang theorem or the equal-weight Gessel–Lin–Zeng assertion.

</td>
</tr></tbody>
<tbody><tr>
<td>

&emsp;[Exact weighted counterexamples beyond the Ma–Wang Jacobi–Stirling real-rootedness theorem](preprints/mw26a-weighted-sharpness/paper.tex) *(draft source; PDF pending coordinator compilation; [README](preprints/mw26a-weighted-sharpness/README.md))*

Records the weight-155 `(13,7)` example, witnesses with four, five, and six deletions and three retained bars, all five exact coefficient vectors, and exhaustive common-interlacer evidence through `k = 12`. A negative exact Laguerre evaluation provides each nonsplitting certificate. Precise Sturm counts and minimality are distinguished from the Lean theorem scope.

</td>
</tr></tbody>
</table>

---

## Labeling convention

- **`[PROVED]`** — machine-checked by Lean, no extra axioms beyond Lean's standard ones (`propext`, `Classical.choice`, `Quot.sound`).
- **`[CONDITIONAL]`** — the larger interpretation has explicit, unformalized inputs.
- **`[PROVED*]`** — staged publication status; the scope docs state the checked scope.
- **`[COMPUTED]`** — external computation not certified by the Lean kernel.
- Nothing here is claimed on the basis of a `sorry`.

## Detailed family notes (per-paper index)

### Family 001 — Erdős–Straus identities and obstructions

#### <a id="es-001"></a>ES-001 — An Erdős–Straus covering identity — [PROVED]

For `n ≡ 217 (mod 264)`:

> `4/n = 1/((n+3)/4) + 1/(n(n+3)) + 1/(n(n+3)/11)`

Covers the prime **1009**. The novelty claim is withdrawn in light of
[Lopez (2024), arXiv:2206.10319v4](https://arxiv.org/html/2206.10319v4);
see the manuscript's prior-art correction. The exact six covered subclasses modulo 9240 and the one-out-of-eleven residue count are proved in [`ESIdentityCRT.lean`](lean/Mathproofs/NumberTheory/ESIdentityCRT.lean).

- Paper: [`preprints/erdos-straus-identity-217mod264-October-3-2026/`](preprints/erdos-straus-identity-217mod264-October-3-2026/)
  ([PDF (historical)](preprints/erdos-straus-identity-217mod264-October-3-2026/paper.pdf),
  [source](preprints/erdos-straus-identity-217mod264-October-3-2026/build/main.tex),
  [README / build / citation](preprints/erdos-straus-identity-217mod264-October-3-2026/README.md))
- Lean: [`lean/Mathproofs/NumberTheory/ESIdentity.lean`](lean/Mathproofs/NumberTheory/ESIdentity.lean) (`es_covering_217mod264`, `es_identity_217mod264`), [`lean/Mathproofs/NumberTheory/ESIdentityCRT.lean`](lean/Mathproofs/NumberTheory/ESIdentityCRT.lean), scope [`lean/docs/001.md`](lean/docs/001.md), comparator [`lean/ComparatorChallenges/ESIdentity.lean`](lean/ComparatorChallenges/ESIdentity.lean).

#### <a id="es-002"></a>ES-002 — CRT escape from local quadratic obstructions modulo 840 — [PROVED]

The checked result is `es_crt_escape`: for progressions with `8 ∣ Aᵢ` and explicit odd-prime nonsquare or 2-adic residue obstructions, infinitely many primes in each listed square class modulo 840 avoid every progression. Uses Mathlib's general Dirichlet theorem with no custom axioms. The Schinzel–Mordell implication from integer polynomial identities to those local obstructions remains unformalized.

- Paper: [`preprints/erdos-straus-finite-identity-barrier-October-4-2026/`](preprints/erdos-straus-finite-identity-barrier-October-4-2026/)
  ([PDF (historical)](preprints/erdos-straus-finite-identity-barrier-October-4-2026/paper.pdf),
  [corrected source](preprints/erdos-straus-finite-identity-barrier-October-4-2026/build/main.tex),
  [README / build / citation](preprints/erdos-straus-finite-identity-barrier-October-4-2026/README.md))
- Lean: [`lean/Mathproofs/NumberTheory/ESBarrier.lean`](lean/Mathproofs/NumberTheory/ESBarrier.lean) (`es_crt_escape`), scope [`lean/docs/001.md`](lean/docs/001.md), comparator [`lean/ComparatorChallenges/ESBarrier.lean`](lean/ComparatorChallenges/ESBarrier.lean).

### Family 002 — Collatz convergent control (gap-factor theory)

#### <a id="cc-001"></a>CC-001 — Analytic/continued-fraction kernels and conditional gap selectors — [CONDITIONAL]

Twelve modules under [`lean/Mathproofs/NumberTheory/`](lean/Mathproofs/NumberTheory/) (`CollatzGapCF`, `CollatzGapC24`, `CollatzGapC24Lemma3`, `CollatzGapC23`, `CollatzGapC22C25`, `CollatzGapFactor`, `CollatzGapDelta`, `CollatzGapConvex`, `CollatzGapSinh`, `CollatzGapC29`, `CollatzGapC29Mirror`, `CollatzGapHump`) prove continued-fraction identities, analytic bounds, and conditional odd-block argmin assemblies using standard axioms only. Specialization to `log₂ 3` continued fractions and Collatz dynamics remains unformalized.

- Scope: [`lean/docs/002.md`](lean/docs/002.md).
- Paper: preprint in preparation.

### Family 003 — Erdős–Straus witness-complex and QR-core theory

#### <a id="es-003"></a>ES-003 — Witness-complex and QR arithmetic kernels — [PROVED]

Thirteen modules across [`lean/Mathproofs/Topology/`](lean/Mathproofs/Topology/) (`WitnessComplexThm2`, `WitnessComplexThm13`) and [`lean/Mathproofs/NumberTheory/`](lean/Mathproofs/NumberTheory/) (`ESPrimeSquareT2`, `EST1TwoCase`, `ESQRCore`, `ESQRCoreCount`, `ESCovering`, `ESFiveSevenForcing`, `ESMod7UniversalFamilies`, `ESX0S1S3`, `ESDescentTransfer`, `ESDescentCovering`, `ESBranchSDREndgame`).

- Scope: [`lean/docs/003.md`](lean/docs/003.md); comparators [`ESQRCoreCount.lean`](lean/ComparatorChallenges/ESQRCoreCount.lean), [`ESMod7UniversalFamilies.lean`](lean/ComparatorChallenges/ESMod7UniversalFamilies.lean).
- Paper: preprint in preparation.

### Family 004 — Girth-5 extremal graphs

#### <a id="g5-001"></a>G5-001 — The 3v floor theorem for girth-5 graphs — [PROVED]

- Lean: [`lean/Mathproofs/Combinatorics/Girth5Floor3v.lean`](lean/Mathproofs/Combinatorics/Girth5Floor3v.lean), [`lean/Mathproofs/Combinatorics/Girth5Floor3vRegression.lean`](lean/Mathproofs/Combinatorics/Girth5Floor3vRegression.lean), [`lean/Mathproofs/Combinatorics/Girth5Extremal.lean`](lean/Mathproofs/Combinatorics/Girth5Extremal.lean), scope [`lean/docs/004.md`](lean/docs/004.md), comparator [`lean/ComparatorChallenges/Girth5Extremal.lean`](lean/ComparatorChallenges/Girth5Extremal.lean).
- Paper: preprint in preparation.

### Family 005 — q-adic classification of Erdős–Straus witnesses

#### <a id="qa-001"></a>QA-001 — Conditional branch-1 q-adic type theorem — [CONDITIONAL]

- Lean: [`lean/Mathproofs/NumberTheory/ESQadicBranch1.lean`](lean/Mathproofs/NumberTheory/ESQadicBranch1.lean), [`lean/Mathproofs/NumberTheory/ESQadicBoundary.lean`](lean/Mathproofs/NumberTheory/ESQadicBoundary.lean), scope [`lean/docs/005.md`](lean/docs/005.md).
- Paper: preprint in preparation.

### Family 006 — Saturated Sidon sets

#### <a id="ss-001"></a>SS-001 — A saturated 9-element Sidon set in [1,184] — [PROVED]

- Paper: [`preprints/r47-sat184-October-7-2026/`](preprints/r47-sat184-October-7-2026/)
  ([PDF (historical)](preprints/r47-sat184-October-7-2026/paper.pdf),
  [corrected source](preprints/r47-sat184-October-7-2026/build/main.tex),
  [README / build / citation](preprints/r47-sat184-October-7-2026/README.md))
- Lean: [`lean/Mathproofs/Combinatorics/SidonSat184.lean`](lean/Mathproofs/Combinatorics/SidonSat184.lean), [`lean/Mathproofs/Combinatorics/SidonSat184Census.lean`](lean/Mathproofs/Combinatorics/SidonSat184Census.lean), scope [`lean/docs/006.md`](lean/docs/006.md), comparator [`lean/ComparatorChallenges/SidonSat184.lean`](lean/ComparatorChallenges/SidonSat184.lean).

### Family 007 — Erdős–Straus fiber compatibility and suppression

#### <a id="es-004"></a>ES-004 — Fiber-compatibility and composite suppression — [PROVED]

- Paper: [`preprints/fiber-compatibility-composite-suppression-October-11-2026/`](preprints/fiber-compatibility-composite-suppression-October-11-2026/)
  ([PDF](preprints/fiber-compatibility-composite-suppression-October-11-2026/paper.pdf),
  [source](preprints/fiber-compatibility-composite-suppression-October-11-2026/build/main.tex),
  [README / build / citation](preprints/fiber-compatibility-composite-suppression-October-11-2026/README.md))
- Lean: [`ESFiberCompat.lean`](lean/Mathproofs/NumberTheory/ESFiberCompat.lean), [`ESFiberCompatComposite.lean`](lean/Mathproofs/NumberTheory/ESFiberCompatComposite.lean), [`ESFiberTiling.lean`](lean/Mathproofs/NumberTheory/ESFiberTiling.lean), [`CompositeSuppression.lean`](lean/Mathproofs/NumberTheory/CompositeSuppression.lean), [`ESBranchTwo.lean`](lean/Mathproofs/NumberTheory/ESBranchTwo.lean); scope [`lean/docs/007.md`](lean/docs/007.md).

### Family 008 — Sidon hole suppression and absorption

#### <a id="ss-002"></a>SS-002 — Hole suppression and absorption — [PROVED]

- Paper: [`preprints/hole-suppression-absorption-October-11-2026/`](preprints/hole-suppression-absorption-October-11-2026/)
  ([PDF](preprints/hole-suppression-absorption-October-11-2026/paper.pdf),
  [source](preprints/hole-suppression-absorption-October-11-2026/build/main.tex),
  [README / build / citation](preprints/hole-suppression-absorption-October-11-2026/README.md))
- Lean: [`HoleSuppression.lean`](lean/Mathproofs/NumberTheory/HoleSuppression.lean), [`AbsorbedRegime.lean`](lean/Mathproofs/NumberTheory/AbsorbedRegime.lean), [`AbsorbedBound.lean`](lean/Mathproofs/NumberTheory/AbsorbedBound.lean); scope [`lean/docs/008.md`](lean/docs/008.md).

### Family 009 — Translation marches and dip mechanics

#### <a id="ss-003"></a>SS-003 — Translation marches and dip mechanics — [PROVED]

- Paper: [`preprints/translation-march-dip-October-11-2026/`](preprints/translation-march-dip-October-11-2026/)
  ([PDF](preprints/translation-march-dip-October-11-2026/paper.pdf),
  [source](preprints/translation-march-dip-October-11-2026/build/main.tex),
  [README / build / citation](preprints/translation-march-dip-October-11-2026/README.md))
- Lean: [`TranslationMarch.lean`](lean/Mathproofs/NumberTheory/TranslationMarch.lean), [`CorrectedMarch.lean`](lean/Mathproofs/NumberTheory/CorrectedMarch.lean), [`TranslationMarchUnsat.lean`](lean/Mathproofs/NumberTheory/TranslationMarchUnsat.lean), [`HoleTwinDip.lean`](lean/Mathproofs/NumberTheory/HoleTwinDip.lean), [`DipMarch.lean`](lean/Mathproofs/NumberTheory/DipMarch.lean); scope [`lean/docs/009.md`](lean/docs/009.md).

### Family 010 — Sub-family dichotomy and ladder ceilings

#### <a id="ss-004"></a>SS-004 — Sub-family dichotomy and ladder ceilings — [PROVED]

- Paper: [`preprints/subfamily-ladder-ceiling-October-11-2026/`](preprints/subfamily-ladder-ceiling-October-11-2026/)
  ([PDF](preprints/subfamily-ladder-ceiling-October-11-2026/paper.pdf),
  [source](preprints/subfamily-ladder-ceiling-October-11-2026/build/main.tex),
  [README / build / citation](preprints/subfamily-ladder-ceiling-October-11-2026/README.md))
- Lean: [`ESSubfamilyExtended.lean`](lean/Mathproofs/NumberTheory/ESSubfamilyExtended.lean), [`MarchLadderCeiling.lean`](lean/Mathproofs/NumberTheory/MarchLadderCeiling.lean); scope [`lean/docs/010.md`](lean/docs/010.md).

### Family 011 — Sigma transfer and fiber overlap

#### <a id="ss-005"></a>SS-005 — Sigma transfer and fiber overlap — [PROVED]

- Paper: [`preprints/sigma-transfer-fiber-overlap-October-11-2026/`](preprints/sigma-transfer-fiber-overlap-October-11-2026/)
  ([PDF](preprints/sigma-transfer-fiber-overlap-October-11-2026/paper.pdf),
  [source](preprints/sigma-transfer-fiber-overlap-October-11-2026/build/main.tex),
  [README / build / citation](preprints/sigma-transfer-fiber-overlap-October-11-2026/README.md))
- Lean: [`SigmaTrans.lean`](lean/Mathproofs/NumberTheory/SigmaTrans.lean), [`FiberOverlap.lean`](lean/Mathproofs/NumberTheory/FiberOverlap.lean); scope [`lean/docs/011.md`](lean/docs/011.md).

### Family 012 — Abstract locks and transition DAGs

#### <a id="ss-006"></a>SS-006 — Abstract locks and transition DAGs — [PROVED]

- Paper: [`preprints/abstract-lock-transdag-October-11-2026/`](preprints/abstract-lock-transdag-October-11-2026/)
  ([PDF](preprints/abstract-lock-transdag-October-11-2026/paper.pdf),
  [source](preprints/abstract-lock-transdag-October-11-2026/build/main.tex),
  [README / build / citation](preprints/abstract-lock-transdag-October-11-2026/README.md))
- Lean: [`AbstractLock.lean`](lean/Mathproofs/NumberTheory/AbstractLock.lean), [`TransDAG.lean`](lean/Mathproofs/NumberTheory/TransDAG.lean); scope [`lean/docs/012.md`](lean/docs/012.md).

### Family 013 — Void frames and defect calculus

#### <a id="ss-007"></a>SS-007 — Void frames and defect calculus — [PROVED] (`VoidMonoidParam` `[PROVED*]` staged)

- Paper: [`preprints/void-frames-defect-October-11-2026/`](preprints/void-frames-defect-October-11-2026/)
  ([PDF](preprints/void-frames-defect-October-11-2026/paper.pdf),
  [source](preprints/void-frames-defect-October-11-2026/build/main.tex),
  [README / build / citation](preprints/void-frames-defect-October-11-2026/README.md))
- Lean: [`VoidUnion.lean`](lean/Mathproofs/NumberTheory/VoidUnion.lean), [`VoidLock.lean`](lean/Mathproofs/NumberTheory/VoidLock.lean), [`VoidMonoidParam.lean`](lean/Mathproofs/NumberTheory/VoidMonoidParam.lean), [`VoidMonoid.lean`](lean/Mathproofs/NumberTheory/VoidMonoid.lean), [`VoidDefectHom.lean`](lean/Mathproofs/NumberTheory/VoidDefectHom.lean); scope [`lean/docs/013.md`](lean/docs/013.md).

### Family 014 — ES absorption order and forcing spectrum

#### <a id="es-005"></a>ES-005 — Absorption order and forcing spectrum — [PROVED]

- Paper: [`preprints/es-absorption-forcing-October-11-2026/`](preprints/es-absorption-forcing-October-11-2026/)
  ([PDF (superseded)](preprints/es-absorption-forcing-October-11-2026/paper.pdf),
  [corrected source](preprints/es-absorption-forcing-October-11-2026/build/main.tex),
  [README / supersession note / build / citation](preprints/es-absorption-forcing-October-11-2026/README.md))
- Lean: [`ESAbsorptionOrder.lean`](lean/Mathproofs/NumberTheory/ESAbsorptionOrder.lean), [`ESForcingSpectrum.lean`](lean/Mathproofs/NumberTheory/ESForcingSpectrum.lean), [`ESForcingDecomp.lean`](lean/Mathproofs/NumberTheory/ESForcingDecomp.lean); scope [`lean/docs/014.md`](lean/docs/014.md).

### Family 015 — Sieve inversion and branch isolation

#### <a id="es-006"></a>ES-006 — Sieve inversion and branch isolation — [PROVED]

- Paper: [`preprints/sieve-inverse-branch-isolation-October-11-2026/`](preprints/sieve-inverse-branch-isolation-October-11-2026/)
  ([PDF (historical)](preprints/sieve-inverse-branch-isolation-October-11-2026/paper.pdf),
  [corrected source](preprints/sieve-inverse-branch-isolation-October-11-2026/build/main.tex),
  [README / build / citation](preprints/sieve-inverse-branch-isolation-October-11-2026/README.md))
- Lean: [`ESRefinedSieveInverse.lean`](lean/Mathproofs/NumberTheory/ESRefinedSieveInverse.lean), [`ESUBranchIsolation.lean`](lean/Mathproofs/NumberTheory/ESUBranchIsolation.lean); scope [`lean/docs/015.md`](lean/docs/015.md).

### Family 016 — Carryless binary product quotient bound (C064 / OEIS A115861 & A391736)

#### <a id="c064"></a>C064 — Refutation of the $n^3$ search bound for carryless binary product quotients — [PROVED]

- Paper: [`preprints/c064-a115861/`](preprints/c064-a115861/)
  ([PDF](preprints/c064-a115861/paper.pdf),
  [source](preprints/c064-a115861/paper.tex),
  [README / Davis package](preprints/c064-a115861/README.md))
- Lean: [`MathProofs/SeamB/C064/Solution.lean`](lean/MathProofs/SeamB/C064/Solution.lean), comparator [`C064CarrylessBound.lean`](lean/ComparatorChallenges/C064CarrylessBound.lean); scope [`lean/docs/016.md`](lean/docs/016.md).

---

## Additional preprints (family numbers pending)

- [`preprints/rule129/`](preprints/rule129/) ([PDF](preprints/rule129/paper.pdf), [README](preprints/rule129/README.md)) — formalized under [`lean/Mathproofs/Dynamics/`](lean/Mathproofs/Dynamics/) (`Rule129ClosedForm`, `Rule129Lucas`, `Rule129Digits`, `Rule129MiddleColumn`; comparator [`Rule129MiddleColumn.lean`](lean/ComparatorChallenges/Rule129MiddleColumn.lean)).
- 22 post-scope Seam B / Seam C OEIS preprints under [`preprints/`](preprints/) (`a186424`, `c018-a189640`, `c037-a203568`, `c042-a191579`, `c047-a317933`, `c049-a372556`, `c050-a266222`, `c051-a266439`, `c052-a266256`, `c053-a266662`, `c054-a266258`, `c055-a266664`, `c056-a266220`, `c057-a266437`, `c085-a294912`, `s001-a392002`, `s003-a385590`, `s006-a363166`, `s010-a401714`, `s012-a401496`, `s017-a401673`, `s019-a381494`), formalized under `lean/Mathproofs/`, `lean/MathProofs/SeamB/`, and `lean/SeamC/`. *(Of the 13 `*Statement.lean` files under `lean/`, 11 are unbuilt `MathProofs/SeamB/*/Statement.lean` stubs excluded from default `lake build`, and 2 are built, sorry-free `SeamC/*/Statement.lean` modules.)*
- [`preprints/erdos-902-paley67-repair/`](preprints/erdos-902-paley67-repair/) ([PDF](preprints/erdos-902-paley67-repair/paper.pdf), [source](preprints/erdos-902-paley67-repair/paper.tex)) — Erdős #902, local repair obstruction for vertex-deleted Paley 67: **[PROVED]** for every vertex `v`, no tournament obtained from `P₆₇ − v` by at most 20 arc reversals has property `S₄` (`PaleyRepair.headline` in [`lean/MathProofs/Erdos902/PaleyRepair/Main.lean`](lean/MathProofs/Erdos902/PaleyRepair/Main.lean); scope [`lean/docs/erdos-902-paley67-repair.md`](lean/docs/erdos-902-paley67-repair.md)). The global order-66 question is open.
- [`preprints/nested-threshold-site-frontier-December-10-2026/`](preprints/nested-threshold-site-frontier-December-10-2026/) ([PDF](preprints/nested-threshold-site-frontier-December-10-2026/paper.pdf), [source](preprints/nested-threshold-site-frontier-December-10-2026/paper.tex)) — exact capsule and site frontier for four nested threshold domains (PR #137): **[PROVED]** for `c ≥ 11` disclosed sites and `f` site outages with `2f ≤ c + 1`, no valid placement fits on fewer than `c + 1 + f` sites, and on at most `U ≥ c + 1 + f` sites the least number of capsule positions is `optimum (c + 1) f U` (`NestedThreshold.frontier` in [`lean/MathProofs/NestedThreshold/Main.lean`](lean/MathProofs/NestedThreshold/Main.lean); title instance `c = 63`, `f = 6`: `frontier_63_6`; scope [`lean/docs/nested-threshold-site-frontier.md`](lean/docs/nested-threshold-site-frontier.md)). The step from perfect threshold sharing to the access conditions is a stated modelling step; the pull request's pooled-ramp documents are not covered.
- [`preprints/ternary-hamming-burning-December-9-2026/`](preprints/ternary-hamming-burning-December-9-2026/) ([PDF](preprints/ternary-hamming-burning-December-9-2026/paper.pdf), [source](preprints/ternary-hamming-burning-December-9-2026/paper.tex), [README](preprints/ternary-hamming-burning-December-9-2026/README.md)) — burning numbers of the ternary Hamming graphs and cases of Tokushige's simultaneous-band problem (PR #296, 410 Lean modules under [`lean/Mathproofs/Combinatorics/`](lean/Mathproofs/Combinatorics/), Lean 4.35.0, standard axioms `propext`, `Classical.choice`, `Quot.sound` only, zero `sorry`, zero `native_decide`): **[PROVED]** `b(H(n,3)) = 10, 12, 14, 15, 16, 16, 17, 18, 18, 20` for `n = 12, 15, 18, 20, 21, 22, 23, 24, 25, 28` (`TernaryCover.ternaryHamming12_burningNumber_ten`, `TernaryCover.ternaryHamming25_burningNumber_eighteen`, `TokushigeProblem.burningNumber_*`, `TokushigeProblem.sixBurningNumbers`, `TokushigeProblem.burningNumber_22`, and `TokushigeProblem.burningNumber_28`), plus `b(H(n,3)) = 4, 6, 8, 10, 12` for `n = 4, 7, 10, 13, 16`; Tokushige's simultaneous-band problem unconditionally for `k ≤ 5` (`TokushigeProblem.statement_le5`) and for **all three headline cases `k = 7, 8, 9`** (`TokushigeProblem.problemCases789_proved : ProblemCases789` combining unconditional `Tokushige7.statement7`, `Tokushige8.statement8` / `Tokushige8.remaining8_proved`, and `Tokushige9.statement9` / `Tokushige9.remaining9_proved`, with all prior partial/conditional equivalence theorems preserved unchanged); for every `k` when the normalized columns take at most nine values, and for the first three bands for every `k`. Mellino (`arXiv:2611.01429v1`) reports an independent computational proof for `k = 6` (`k = 7..11` not covered; no priority claimed); `k = 6` and general `k ≥ 10` remain outside Lean scope. Freshly compiled 29-page PDF (`paper.pdf`, sha256 `9c83fc8d9c11cf8a113ea17e58e969a400946a2b5b53ea115e09682e445be37a`) matching `paper.tex` (see [README](preprints/ternary-hamming-burning-December-9-2026/README.md)). Verification record: [`VERIFY-296.md`](VERIFY-296.md).
- [`preprints/poset-shared-middle-budget/`](preprints/poset-shared-middle-budget/) ([PDF (historical)](preprints/poset-shared-middle-budget/paper.pdf), [source](preprints/poset-shared-middle-budget/paper.tex), [README](preprints/poset-shared-middle-budget/README.md)) — bounded-range poset balance, shared middle-anchor budget (PR #318). **[PROVED]** Unconditional margin `δ(P) > (5 − √5)/10 + 1/(12 F(D))` for every finite non-chain poset of range at most `D ≥ 4` (`PosetSharedMiddle.headline : Headline` in [`lean/MathProofs/PosetSharedMiddle/Main.lean`](lean/MathProofs/PosetSharedMiddle/Main.lean), 71 Lean modules, standard axioms `propext`, `Classical.choice`, `Quot.sound` only, zero `sorry`). Formalizes end-to-end: the four new components of PR #318 (`P[a ≺ b ≺ c] ≥ 1/F(D)`, the marked-path bound, the first-vertex bound `d₁ ≥ 1/(D+1)`, and the margin arithmetic, bundled as `PosetSharedMiddle.components`); the parametric argument of Aires–Chan–Pak–Panova v2, §§2–4 and Appendix A (`acppParametric`, `acppLemma23`); Brightwell–Felsner–Trotter's cross product inequality (`bftCrossProduct`) with Fishburn's inequality (`fishburn`), Case A (`bftCaseA`), Case B (`bftCaseB`), Case D (`bftCaseDIneq`), the corrected height comparison of [BFT95, Lemma 2.2] (`IsPacked.seqHeight_le_of_isLCSeq`), Felsner–Trotter's Lemma 2.3 (`pairSeq_succ_le_add`), the Kahn–Saks packing lemma (`ksPacking`), the Kahn–Linial bound (`kahnLinial`), and the Kahn–Saks log-concavity inequality (`ksLogConcave`); the order-polytope slice reduction (`orderSlice_minkowski`, `volume_orderSlice`, `stronglyIsomorphic_orderSlice`), Ball's proof of Brunn–Minkowski and Prékopa–Leindler (`brunnMinkowski`, `prekopaLeindler_line`), Minkowski's quadratic inequality (`minkowskiQuadratic`), Minkowski's theorem for two and `m` polytopes (`minkowski_volume_smul_add_smul`, `minkowski_volume_finsetSum_smul`, `mixedVolume`, `multiMixedVolume`), frame-independent subspace mixed volumes (`OrthonormalFrame`, `subspaceVolume`, `subspaceMixedVolume`), canonical facet normals, [CP22, Lemma 6.7] and H-representations (`facetNormals`, `subspaceVolume_eq_sum_facets`, `mem_iff_forall_facetNormals`), ridges, [CP22, Lemmas 6.3, 6.5, 6.6, 6.8] for `m` distinct strongly isomorphic polytopes and facet-graph connectivity (`subspaceMixedVolume_eq_sum_facets`, `subspaceMixedVolume_pos_of_stronglyIsomorphicIn`, `facetGraph_connected`), simple polytopes and open support-vector perturbations [CP22, Lemma 6.4] (`IsSimpleIn`, `IsSimpleIn.facet`, `exists_stronglyIsomorphicIn_support_add`), hyperbolic matrices, Perron–Frobenius ingredients, the local–global principle [CP22, Thm 3.4], the mixed volume matrix [CP22, §6.3, Lemmas 6.9–6.14, 6.17] and [CP22, Thm 6.15] (`isHyperbolic_of_inh_pull_irreducible`, `mixedVolumeMatrix`, `isHyperbolic_mixedVolumeMatrix`, `alexandrovFenchel_simple`), and the passage from simple to general strongly isomorphic polytopes via generic H-representation simple refinement and simultaneous Minkowski smoothing (`span_faceFacets_eq_orth`, `exists_simple_refinement`, `tendsto_mixedVolume_add_smul`, `mixedVolume_mul_le_sq_of_stronglyIsomorphic_centered`, discharging `alexandrovFenchelMixedVolumeInnerLowerUnitVolume` and `alexandrovFenchelStronglyIsomorphic`). All 14 earlier conditional `headline_of_*` theorems are retained unchanged. The updated `paper.tex` governs pending PDF regeneration on a TeX-equipped host (the committed 46-page `paper.pdf` is the historical tranche-15 Tectonic build). Scope and proof map: [`lean/docs/poset-shared-middle-budget.md`](lean/docs/poset-shared-middle-budget.md).
- [`preprints/verified-combinatorics-frontiers/`](preprints/verified-combinatorics-frontiers/) ([source](preprints/verified-combinatorics-frontiers/paper.tex), [README](preprints/verified-combinatorics-frontiers/README.md); PDF pending regeneration on a TeX-equipped host) — three unconditionally formalized combinatorics frontiers (PR #142, 27 Lean modules, standard axioms `propext`, `Classical.choice`, `Quot.sound` only, zero `sorry`, zero `native_decide`):
  - **Five-cycle Ramsey upper bound** (`lean/MathProofs/FiveCycleRamsey/`, 14 modules; scope [`lean/docs/five-cycle-ramsey.md`](lean/docs/five-cycle-ramsey.md)): **[PROVED]** `C5Radius.c5free_finite_sharp_six` (`e(G) ≤ 6 α(G)²`), `C5Radius.sharp_six_tight_K4` (`K₄` tightness), `C5Radius.c5free_finite_global` (`5 e(G) ≤ 27 α(G)² + 15 α(G)`), `FiveCycleBound.multicolor_five_cycle_upper`, `FiveCycleBound.fiveCycleRamseyNum_upper_nat`, and `FiveCycleBound.fiveCycleRamseyNum_upper_real` (`R_K(C₅) ≤ 5 √((54/5)^{K-1} K!)`).
  - **Ordered $r$-full representations in arithmetic progressions (Erdős #940 dossier)** (`lean/MathProofs/Erdos940/`, 9 modules; scope [`lean/docs/erdos-940-ordered-progression.md`](lean/docs/erdos-940-ordered-progression.md)): **[PROVED]** `Erdos940.erdos940_ordered_progression_coprime` (`T_r(X; a, M) ≥ c_r X / M` for `r ≥ 4`, `gcd(a, M) = 1`, `X ≥ C_r M^r`), `Erdos940.erdos940_ordered_progression` (`r ≥ 5`, unrestricted `a`), `Erdos940.uniform_solCount_lower`, and ported `LocalObstruction` lifting/product lemmas. Ordered representations only; no distinct-sum density claim.
  - **Exact optimum of the 40-anchor $C_{19}$ wide strip repair** (`lean/MathProofs/C19StripRepair/`, 4 modules; scope [`lean/docs/c19-strip-repair.md`](lean/docs/c19-strip-repair.md)): **[PROVED]** `C19StripRepair.c19_strip_repair_exact_optimum` (local optimum `200`, total optimum `235` in `Circ(ℤ/21; ±1,±2,±3) ⊠ (Circ(ℤ/21; ±1,±2,±3) ⊠ C₁₉)` extending the 35 frozen vertices, verified via pure Lean-kernel `rfl` over the 24 active covers and 12 OBBT certificates). Local repair optimum only; no global bound on `α(G² ⊠ C₁₉)`.
- [`preprints/frankl-height-six-near-floor-December-10-2026/`](preprints/frankl-height-six-near-floor-December-10-2026/) ([historical PDF](preprints/frankl-height-six-near-floor-December-10-2026/paper.pdf), [updated source](preprints/frankl-height-six-near-floor-December-10-2026/paper.tex), [README](preprints/frankl-height-six-near-floor-December-10-2026/README.md)) — minimum height-six Frankl counterexamples near Tian's floor (PR #138). **[PROVED] Unconditional headline:** every minimum empty-set-free strict-majority counterexample `F` of height at most six on `n` points satisfies `|F| ≥ 4n + 10` (`FranklHeightSix.headline : Headline` in [`lean/MathProofs/FranklHeightSix/Main.lean`](lean/MathProofs/FranklHeightSix/Main.lean), 62 Lean files, 30,223 lines, standard axioms `propext`, `Classical.choice`, `Quot.sound` only, zero `sorry`, zero `native_decide`, zero external hypotheses):
  - **[PROVED]** `FranklHeightSix.vaughanThree` (Vaughan's three-sets theorem, 2004, via Poonen's weighting criterion, pair collapse, and kernel-`rfl` certificates in `Published/VaughanCert.lean`).
  - **[PROVED]** `FranklHeightSix.franklEleven` and `Counterexample.twelve_le_ground` (Bošnjak–Marković `n ≤ 11` theorem, 2008, via Marković's `FCFive` and kernel-`rfl` certificates in `Published/FranklElevenCert.lean`), forcing `n ≥ 12` for every counterexample.
  - **[PROVED]** `FranklHeightSix.headline_of_thirteen_uncond`: `|F| ≥ 4n + 10` unconditionally for all `n ≥ 13`, discharging all six size bands, audit gap G1, and all six C++ censuses of PR #138 (`TwoZero.nested_absurd`, `TwoZero.incomparable_one_attached_absurd`, `TwoZero.incomparable_both_atomic_absurd`, `TwoZero.absurd`, `CriticalPair.absurd`).
  - **[PROVED]** `FranklHeightSix.headline_of_twelve`: `|F| ≥ 4n + 10` unconditionally at `n = 12` (`Twelve/RegularAndBands.lean`, `Twelve/Cert.lean`, `Twelve/TwoZeroTwelve.lean`, closing case D at `k = 4` via a seven-chain and all `p ≤ 1` and `TwoZero` configurations at `n = 12`).
  - **[PROVED]** `FranklHeightSix.headline : Headline`: combines `Counterexample.twelve_le_ground`, `headline_of_twelve`, and `headline_of_thirteen_uncond` with zero external hypotheses (bypassing `HeightFive` and `FranklTwelve`; all earlier per-band and conditional reduction theorems are preserved unchanged).

  Scope and proof map: [`lean/docs/frankl-height-six-near-floor.md`](lean/docs/frankl-height-six-near-floor.md); verification receipt: [`VERIFY-138.md`](VERIFY-138.md). `paper.tex` governs the tranche-9 unconditional update; `paper.pdf` is the historical 36-page tranche-7 PDF pending regeneration on a TeX-equipped machine.
- [`preprints/urm-treewidth-kotzig/`](preprints/urm-treewidth-kotzig/) ([source](preprints/urm-treewidth-kotzig/paper.tex), [README](preprints/urm-treewidth-kotzig/README.md); PDF pending compilation on a TeX-equipped host) — uniquely restricted matching on bounded treewidth: optimization, exact signed counting, and bipartite DFVS reduction (PR #145, 14 submodules plus umbrella under [`lean/MathProofs/URMTreewidth/`](lean/MathProofs/URMTreewidth/), 15 files, 14,789 lines, Lean 4.35.0 + Mathlib `56a005855`, all 1,388 declarations checked for standard axioms `propext`, `Classical.choice`, `Quot.sound` only, zero `sorry`, zero `native_decide`):
  - **[PROVED]** Kotzig's bridge theorem (`URMTreewidth.kotzig_bridge`), rank-certificate equivalence (`URMTreewidth.exists_rankCert_iff_isUniquelyRestricted`), sparse parent-forest bound (`URMTreewidth.card_mmTable_le`), and canonical bag state bound `≤ 2^((b+1)(6 log₂(b+1) + 15))` (`URMTreewidth.card_bagState_le`).
  - **[PROVED]** Exact deterministic weighted and unweighted treewidth optimizer (`URMTreewidth.urmOptimizer_eq_maxWeightURM`, `URMTreewidth.urmOptimizer_eq_maxCardURM`) with explicit transition-work bound `dpWork td ≤ td.nodeCount * 2^((t+2)(18 log₂(t+2) + 72))` (`URMTreewidth.dpWork_le`).
  - **[PROVED]** Companion exact signed treewidth counting DP over the same canonical bag states and `2^{O(t log(t+1))} · |T|` transition structure (`URMTreewidth.signedPeel_urm_indicator`, `URMTreewidth.signed_sum_jointOrder2_pinned`, `URMTreewidth.urmCounter_eq_card_urm`, `URMTreewidth.urmSpectrum_eq_card_urm_size`, `URMTreewidth.urmMaxCount_eq_card_max_urm`; bundled as `URMTreewidth.urm_treewidth_headline`).
  - **[PROVED]** Treewidth-preserving bipartite 4-cycle gadget reduction from loopless DFVS (`URMTreewidth.gadgetGraph_bipartite`, `URMTreewidth.card_gadgetVert`, `URMTreewidth.maxCardURM_gadgetGraph_eq`, `URMTreewidth.maxCardURM_gadgetGraph_add_dfvs`, `URMTreewidth.liftedTreeDecomp`, `URMTreewidth.liftedTreeDecomp_width_le`; bundled as `URMTreewidth.urm_dfvs_bipartite_reduction_headline`).

  Scope and proof map: [`lean/docs/urm-treewidth-kotzig.md`](lean/docs/urm-treewidth-kotzig.md); verification receipt: [`VERIFY-145.md`](VERIFY-145.md); preserved original dossier: [`research/reports/2026-11-29-urm-treewidth/`](research/reports/2026-11-29-urm-treewidth/). Complexity-theoretic assumptions (ETH / Bonamy et al. DFVS lower bound), machine-model runtime models, decomposition construction/balancing, and fast arithmetic remain explicitly outside Lean scope.
- [`preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/`](preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/) ([PDF (36pp)](preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/paper.pdf), [source](preprints/erdos-gyarfas-diameter-four-hubs-December-10-2026/paper.tex)) — Erdős–Gyárfás in diameter four with one or two exceptional degrees (PR #140).
  - **[PROVED]** All three claims hold at every order. A finite connected simple graph of diameter at most four contains a cycle of power-of-two length if every vertex is cubic except for one vertex of degree greater than three, two vertices of degree four, or two vertices of degrees four and five. [SingleHub.lean](lean/MathProofs/ErdosGyarfas/DiameterFour/SingleHub.lean) and [TwoHubTheorems.lean](lean/MathProofs/ErdosGyarfas/DiameterFour/TwoHubTheorems.lean) prove `allThreeTheorems` without an external enumeration hypothesis.
  - **[PROVED]** The radius-three theorem and the diameter-four `C₄` or `C₈` thresholds hold for single hubs at `n > 38`, mixed hubs at `n > 39` and two degree-four hubs at `n > 40`, including adjacent hubs. A single hub of degree at least nine forces a dyadic cycle at every order.
  - **[PROVED]** Every nonempty finite simple graph of minimum degree at least three and order at most 38 contains a dyadic cycle. [Orders38.lean](lean/MathProofs/ErdosGyarfas/DiameterFour/DucoffeDumitru/Orders38.lean) proves this without a diameter bound. [DegreeBounds.lean](lean/MathProofs/ErdosGyarfas/DiameterFour/DucoffeDumitru/DegreeBounds.lean) also rules out maximum degree at least ten in a minimal counterexample through order 40.
  - **[REDUCED]** Only general orders 39 and 40 remain for Ducoffe–Dumitru Theorem 5.1(1). [BoundedSearch.lean](lean/MathProofs/ErdosGyarfas/DiameterFour/DucoffeDumitru/BoundedSearch.lean) closes the high-degree part of both remaining Table 1 encodings. See the [proof map](lean/docs/erdos-gyarfas-diameter-four-hubs.md), [generators](research/eg-diameter-four-hubs/lean-certificate/) and [verification receipt](VERIFY-140.md).

- [`preprints/frankl-height-six-restrictions/`](preprints/frankl-height-six-restrictions/) ([PDF](preprints/frankl-height-six-restrictions/paper.pdf), [source](preprints/frankl-height-six-restrictions/paper.tex), [README](preprints/frankl-height-six-restrictions/README.md)) — density and structural restrictions, high-mass bridge, unconditional `23,000` ground-label cutoff for height-six Frankl counterexamples beyond PR #138, and sharp three-term cubic star-moment asymptotics (PR #147, 17 submodules plus umbrella under [`lean/MathProofs/FranklHeightSixRestrictions/`](lean/MathProofs/FranklHeightSixRestrictions/), 18 files, 17,536 lines, Lean 4.35.0 + Mathlib `56a005855`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only, zero `sorry`, zero `native_decide`):
  - **[PROVED] Unconditional finite ground-label cutoff `12 ≤ n < 23,000` and high-mass bridge `|F| ≤ 38n`:** every `FranklHeightSix.IsMinimum 6 F` over `ℕ` satisfies `12 ≤ n < 23,000` and `|F| ≥ 4n + 10` (`frankl_height_six_restrictions_cutoff_headline`, `ProjectedCertificates.isMinimum_ground_lt_23000`, with corollaries `< 24,000`, `< 26,000`, `< 35,000`, `< 50,000`, `< 80,000`, `< 990,000`, `< 64,000,000`), proved from the strictly upstream unconditional high-mass bridge `|F| ≤ 38n` (`t ≤ 19n`) for `n ≥ 23,000` (`HighMassCoplanar.isMinimum_high_mass_bound`, via `MinimumPointSystem`, `HighMassLines`, `HighMassLowCover`, `HighMassCoplanar`) together with projected rank-3 quotient geometry (`ProjectedGeometry`) and pure Lean-kernel `decide` verification of all 11 adaptive quartic cells (155 checked `q`-steps, GCD-free `PFrac` arithmetic, `lowCells_verified`, `midCells_verified`, `highCells_verified`) plus analytic cubic and tiny-cubic cells across all three `(T, K)` regimes (`ProjectedCertificates`).
  - **[PROVED]** Union-closed Sauer–Shelah height bound (`counterexample_card_le_sauer_shelah`), normalized complement bridge to PR #138's `FranklHeightSix.headline` (`isMinimum_complement_params`), universal rank-3 plane cap `10 g(P) ≤ 3|F| + 22n` and six-line exterior cover (`counterexample_universal_rank_three_plane_cap`, `six_rank_two_exterior_cover`), no-cutoff three-distinct-pair-planes bound (`three_distinct_pair_planes_no_cutoff`), minimal deletion dichotomy, point-witness transfer, and two-layer upper-fiber excess (`minimal_deletion_dichotomy`, `pointSystem_of_minimal`, `card_mul_le_residual_of_two_layers`).
  - **[CONDITIONAL]** Linear `40n` family-size propagation from explicit rank-2 and rank-3 caps (`conditional_linear_family_bound` at `n ≥ 1,800,000`, `conditional_sharper_linear_family_bound` at `n ≥ 749,620`).
  - **[PROVED]** Full block-hypergraph double count and strong rank-3 plane occupancy caps `g(P) + ℓ(P) ≤ t`, `g(P) < 0.70t` (`t ≥ 45,999`), `< 0.691t` (`t ≥ 276,000`), and `< 0.69t` (`t ≥ 365,700`) with direct `IsMinimum 6 F` corollaries (`PlaneOccupancyCap.lean`).
  - **[PROVED]** Ambient third-intersection and weighted rank-4 star-moment theorems forcing large low-rank sets (`> 0.113n`, `> 0.1242n`, `> 0.12477n`) and, via point separation (`IsMinimum.separating`) and `PlaneOccupancyCap`, unconditional long rank-2 lines (`> 0.02607n`, `> 0.02925n`, `> 0.02952n`) for every `FranklHeightSix.IsMinimum 6 F` with `n ≥ 23,000` (bundled in `frankl_height_six_restrictions_isMinimum_headline`).
  - **[PROVED]** Sharp three-term cubic star-moment asymptotics (PR #147 HEAD commit `86d09bd54`): explicit finite bounds `α/4 + 2α²` (`α ≤ 1/8`) and `α/4 + (3/2)α² + 28α³` (`α ≤ 1/16`), constructive sharp third-order upper envelope `≤ -4 + ε` as `α → 0` for all literal finite nonempty intersection-closed families, and explicit `PG(2, q)` projective-plane families proving exact `-4` sharpness along primes (bundled in `frankl_height_six_restrictions_star_moment_headline`).

  Scope and proof map: [`lean/docs/frankl-height-six-restrictions.md`](lean/docs/frankl-height-six-restrictions.md); verification receipt: [`VERIFY-147.md`](VERIFY-147.md); preserved original dossier: [`research/reports/2026-11-29-frankl-height-six/`](research/reports/2026-11-29-frankl-height-six/). The remaining finite range `12 ≤ n < 23,000` has not been searched and height six remains open. Compiled 11-page `paper.pdf` matches `paper.tex`.

- [`preprints/erdos-gyarfas-linear-c3/`](preprints/erdos-gyarfas-linear-c3/) ([source](preprints/erdos-gyarfas-linear-c3/paper.tex), [README](preprints/erdos-gyarfas-linear-c3/README.md); PDF pending compilation on a TeX-equipped host) — Erdős–Gyárfás sharp dyadic cycle bound for all linear `C₃` lifts of `K₃,₃` and `Q₃` (PR #144). **[PROVED]** Unconditional upper bound `{4, 8, 16, 32}` for every regular voltage lift of `K₃,₃` or `Q₃` by `V ⋊_T C₃` over any field `K`, any `K`-vector space `V`, and any `K`-linear map `T` with `T³ = I` (`EGLinearC3.k33_linear_c3_isCycle`, `EGLinearC3.q3_linear_c3_isCycle` in [`lean/MathProofs/ErdosGyarfas/LinearC3/Main.lean`](lean/MathProofs/ErdosGyarfas/LinearC3/Main.lean)), plus the coprime-order abelian group extension for all finite abelian groups of order coprime to `2 * 3 * 5 * 7 * 13 * 19 * 31` (`k33_coprime_abelian_c3_isCycle`, `q3_coprime_abelian_c3_isCycle`), the scalar-translation corollary (`k33_scalar_translation_bound`, `q3_scalar_translation_bound`), and connected sharpness at `32` for both `K₃,₃` (`sharpK33Graph`, `2,502` vertices) and `Q₃` (`sharpQ3Graph`, `2,472` vertices) (`k33_sharpness_32`, `q3_sharpness_32`), alongside companion terminal-residue lemmas (`MathProofs.ErdosGyarfas.TerminalResidues`). 27 Lean modules, standard axioms `propext`, `Classical.choice`, `Quot.sound` only, zero `sorry`, zero `native_decide`. Scope and proof map: [`lean/docs/erdos-gyarfas-linear-c3.md`](lean/docs/erdos-gyarfas-linear-c3.md); verification receipt: [`VERIFY-144.md`](VERIFY-144.md).

- [Strict balance inside designated antichains](preprints/designated-antichain-balance/) ([PDF](preprints/designated-antichain-balance/paper.pdf), [source](preprints/designated-antichain-balance/paper.tex), PR #146). **[PROVED]** In an `n`-element poset with a prescribed antichain of at least four labels, suppose each outsider comparable with any label is incomparable with at most one label. Some pair in the antichain then has both orientation probabilities at least `1/3 + 10/(3(n+4)²)`. Four labels are necessary. Four also suffice for disjoint omissions on each side without a size cap. Further results include side-cap thresholds, sharp conflict budgets 0–2 and a sharp limiting unilateral pin probability of `1/9`. The general 1/3–2/3 conjecture remains outside these results. [Lean](lean/MathProofs/DesignatedAntichainBalance.lean) · [Proof map](lean/docs/designated-antichain-balance.md) · [Verification](VERIFY-146.md) · [Dossier](research/reports/2026-11-29-designated-antichain-balance/)

- [Short witnesses for jump numbers of chain substitutions](preprints/compressed-jump-number/) ([PDF](preprints/compressed-jump-number/paper.pdf), [source](preprints/compressed-jump-number/paper.tex), [Lean map](lean/docs/compressed-jump-number.md), [verification](VERIFY-150.md), PR #150). **[PROVED]** For every finite quotient of size `q` and positive chain lengths of total size `N`, all scores between the quotient minimum and the expanded maximum occur. Each has a witness of at most `5q² + 4q` powers with bases of length at most two and exponents at most `N` ([`CompressedJump.spectrum`](lean/MathProofs/CompressedJump/Main.lean)). [`Fast.RAM.elementary`](lean/MathProofs/CompressedJump/Elementary.lean) proves that the direct scheduler produces the unchanged index-tied GreedLex maximum and score using at most `2(4q+10)q` powers of width at most `2q` and exponents at most `N`. Its indexed schedule uses `O(q³ log(q+1))` elementary operations on `O(log(N+1))`-bit integers for nonempty inputs. `graph_elementary` includes cubic transitive closure and reduction. Universal cut tightness and the treewidth minimum algorithm remain open in this formalization.

- [Dyadic cycles in Schreier dipoles](preprints/schreier-dipoles/) ([PDF](preprints/schreier-dipoles/paper.pdf), [source](preprints/schreier-dipoles/paper.tex), [Lean map](lean/docs/schreier-dipoles.md), [verification](VERIFY-155.md), PR #155). **[PROVED]** Every proper finite-index Schreier dipole of a metabelian group generated by the two marks contains a simple cycle of length $2^k$ with $k\ge2$ (`SchreierDipole.headline`). The stabilizer can be nonnormal. Fourteen explicit exclusions on the marked abelian quotient suffice for a simple 16- or 32-cycle even at infinite index.

- [Graceful labelings of connected cubic graphs through 20 vertices](preprints/cubic-graceful/) ([PDF](preprints/cubic-graceful/paper.pdf), [source](preprints/cubic-graceful/paper.tex), PR #172). **[PROVED]** [`CubicGraceful.through20`](lean/MathProofs/CubicGraceful/Main.lean) proves that every connected simple cubic graph on at most 20 vertices has a graceful labeling. **[COMPUTED]** An [independent census](preprints/cubic-graceful/census/) checks 556,471 classes through order 20. [Lean](lean/MathProofs/CubicGraceful.lean) · [Proof map](lean/docs/cubic-graceful.md) · [Verification](VERIFY-172.md)

- [A zero-sum cyclic product for Kotzig’s tree decomposition](preprints/kotzig-product/) ([PDF](preprints/kotzig-product/paper.pdf), [source](preprints/kotzig-product/paper.tex), PR #170). **[PROVED]** Given $\rho$-labeled trees with $k$ and $n$ edges, attach $q=2k+1$ rooted copies of the second to the first at slots whose labels sum to zero modulo $q$. The resulting tree has $k+qn$ edges and its cyclic translates under the constructed labeling decompose $K_{q(2n+1)}$. Repeated slots and common factors are allowed. [Lean](lean/MathProofs/KotzigProduct.lean) · [Proof map](lean/docs/kotzig-product.md) · [Verification](VERIFY-170.md) · [Dossier](research/kotzig-cyclic-rho-product/README.md)

- [Matchings in strong cliques and even cycles](preprints/strong-clique-matching/) ([PDF](preprints/strong-clique-matching/paper.pdf), [source](preprints/strong-clique-matching/paper.tex), PR #153). **[PROVED]** A corrected proof of Cho–Choi–Kim–Park, Lemma 4.3. For `k ≥ 3`, any ordinary matching of `2k` edges inside a strong clique forces a simple cycle of length `2k`. In a host with no such cycle the sharp matching bound is `2k − 1`. The extension to `k = 2` fails. [Lean](lean/MathProofs/StrongCliqueMatching.lean) · [Proof map](lean/docs/strong-clique-matching.md) · [Verification](VERIFY-153.md) · [Dossier](research/dossiers/strong-clique-cckp-lemma43-corrected/)

- [Exact strong-clique profile of $C_8$-free graphs](preprints/c8-strong-clique/) ([PDF](preprints/c8-strong-clique/paper.pdf), [source](preprints/c8-strong-clique/paper.tex), [Lean](lean/MathProofs/C8StrongClique/Final.lean), [verification](VERIFY-157.md)). The maximum at degree caps zero through six is respectively $0,1,5,10,14,19,23$. At every cap $d \ge 7$ it is $7d-21$. The host may contain chords of a cycle and may supply joining edges outside the clique.

- [Sharp dyadic cycle bounds in regular A₅ lifts of K₃,₃ and the cube](preprints/a5-lifts/) ([PDF](preprints/a5-lifts/paper.pdf), [source](preprints/a5-lifts/paper.tex), PR #154). **[PROVED]** Every regular A₅ voltage lift of K₃,₃ has a simple cycle of length 4, 8 or 16. The cube bound is 32. Both bounds are sharp even on connected lifts. Exactly 960 cube tuples in tree gauge attain 32, forming sixteen free simultaneous A₅ conjugation orbits. All give connected lifts. The supplementary counts by first length 4, 8 and 16 are outside Lean. [Lean](lean/MathProofs/A5Lifts.lean) · [Proof map](lean/docs/a5-lifts.md) · [Verification](VERIFY-154.md) · [Dossier](research/erdos-gyarfas/a5-lifts/)

- [Exact edge counts for signed hypercubes and prescribed stars](preprints/cube-exact-parity-families/) ([PDF](preprints/cube-exact-parity-families/paper.pdf), [source](preprints/cube-exact-parity-families/paper.tex), PR #164). **[PROVED]** For `r = d·2^k`, `k ≥ 3`, `d ≥ 1`, and `1 ≤ a ≤ 3·2^(k−3)` or `a = 2^k−1`, the dimensions `n = r² + 1 ± 2da` have exact frustration index and exact largest colour class when both colours are square-free. Examples include 51, 63, 67 and 79. The prescribed-star maximum equals twice the optimal positive leaf count in every even total dimension, with additional formulas at `r² + 2` for `r ≥ 5` and `4^j + 1` for `j ≥ 1`. The unrestricted square-free problem remains open. [Lean](lean/MathProofs/CubeParity/Main.lean) · [Proof map](lean/docs/cube-parity.md) · [Verification](VERIFY-164.md) · [Dossier](research/cube-exact-parity-families/)

- [Consecutive powerful numbers and fixed coefficients](preprints/erdos366/) ([PDF](preprints/erdos366/paper.pdf), [source](preprints/erdos366/paper.tex), PR #167). **[PROVED]** Lean proves that no positive 2-full `n ≤ 10^27` has a 3-full successor. This also excludes consecutive 3-full integers in the stated range. The fixed-coefficient criterion and its census are formalized. The restricted Pell argument uses two explicit classical inputs. [Lean](lean/MathProofs/Erdos366/Main.lean) · [Proof map](lean/docs/erdos366.md) · [Verification](VERIFY-167.md) · [Dossier](research/erdos366-consecutive-three-full/)

- [Subquadratic exact rooted traces from adjacency after sparse graph edits](preprints/sparse-edit-rooted-traces/) ([PDF](preprints/sparse-edit-rooted-traces/paper.pdf), [source](preprints/sparse-edit-rooted-traces/paper.tex), PR #156). **[PROVED]** For bounded degree, fixed edit budgets and fixed short thresholds, recover every vertex's cyclically nonbacktracking counts through logarithmic length in near-linear time. The hidden base is vertex-transitive. The proof covers one-sided edits, short-cycle witnesses with or without dependencies, and a strict majority short-profile promise. [Lean](lean/MathProofs/SparseEditRootedTraces.lean) · [Proof map](lean/docs/sparse-edit-rooted-traces.md) · [Verification](VERIFY-156.md) · [Dossier](research/near-double-girth-cycle-counting/)

- [Adaptive and static bounds for ideal rotating shares](preprints/ideal-refresh/) ([PDF](preprints/ideal-refresh/paper.pdf), [source](preprints/ideal-refresh/paper.tex), PR #160). **[PROVED]** The optimal probability of guessing both target bits from four one-bit answers is `5/8` for adaptive Boolean functions and `1/2` for fixed functions. For `r` independent copies with one view of one copy per query the exact optima are `(5/8)^r` and `(1/2)^r`. Both hold for chronological order and arbitrary interleaving, including joint decoding. [Lean](lean/MathProofs/IdealRefresh.lean) · [Proof map](lean/docs/ideal-refresh.md) · [Verification](VERIFY-160.md) · [Dossier](research/reports/2026-11-29-ideal-adaptive-refresh/README.md)

- [Dyadic cycles in projective cubic maps with at most nine unmarked vertices](preprints/projective-nine/) ([PDF](preprints/projective-nine/paper.pdf), [source](preprints/projective-nine/paper.tex), PR #169). **[PROVED]** A finite connected simple cubic graph with a polyhedral cellular embedding in the real projective plane has a simple cycle of length 4, 8 or 16 if at most nine vertices lie outside all triangular faces. There is no order bound. [Lean](lean/MathProofs/ProjectiveNine/Main.lean) · [Proof map](lean/docs/projective-nine.md) · [Verification](VERIFY-169.md) · [Dossier](research/erdos-gyarfas-projective-nine-unmarked-complete/README.md)

- [Orthogonal lines in Kirkman systems of order 27](preprints/kirkman-27/) ([PDF](preprints/kirkman-27/paper.pdf), [source](preprints/kirkman-27/paper.tex), PR #166). **[PROVED]** No resolution of a cyclic triple system admits an orthogonal line. With an order-13 symmetry of the resolution, only the affine direction resolution admits one, for exactly the thirteen intrinsic projective lines. [Lean](lean/MathProofs/Kirkman27.lean) · [Proof map](lean/docs/kirkman-27.md) · [Verification](VERIFY-166.md) · [Dossier](research/tomar-cyclic-sts27-orthogonal-line/README-CYCLIC.md)

- [Excluding four subplanes in a pencil in a Tomar arc of order twelve](preprints/tomar-pencil/) ([PDF](preprints/tomar-pencil/paper.pdf), [source](preprints/tomar-pencil/paper.tex), [verification](VERIFY-165.md), PR #165). **[PROVED]** Lean excludes the pencil from the secant incidences alone. A census of 322 charts forces a full block. The resulting spread problem splits into mixed and uniform patterns. The kernel rejects both, including the sign and fifth-column tests. Pages 34–35 explain the final certificates. [Proof map](lean/docs/tomar-pencil.md) · [Lean](lean/MathProofs/TomarPencil.lean)

- [The cost of reading a graph for four-cycle detection](preprints/c4-input/) ([PDF](preprints/c4-input/paper.pdf), [source](preprints/c4-input/paper.tex), [Lean map](lean/docs/c4-input.md), [verification](VERIFY-168.md), PR #168). **[PROVED]** On an unbounded family of regular bipartite graphs, two-sided randomized detection with error at most $1/3$ requires at least $m/6$ expected explicit neighbor reads on the negative input. A scan uses $m$ reads. For contiguous $\ell=\lceil\log_2 n\rceil$ bit IDs, the lower bound is $m\ell/(18w)$ expected $w$-bit probes when $w\ge\ell$. Here $m=\Theta(n^{3/2})$. See `C4Input.headline`.

- [One chord defeats the even-cycle strong-clique bound](preprints/even-cycle-strong-clique/) ([PDF](preprints/even-cycle-strong-clique/paper.pdf), [source](preprints/even-cycle-strong-clique/paper.tex), [Lean map](lean/docs/even-cycle-strong-clique.md), [verification](VERIFY-171.md), PR #171). **[PROVED]** For every $k\ge3$ there is a $C_{2k}$-free graph with maximum degree $d=2k-2$ whose $kd-1$ edges form a strong clique. This exceeds the cap in [Conjecture 7](https://arxiv.org/html/1903.06087#S1) by exactly $k-2$ (`OneChordFamily.boundary_counterexample`).

- [Hamilton-cycle switching and Sheehan cut theorems](preprints/sheehan-hamilton-switching-cuts/) ([PDF](preprints/sheehan-hamilton-switching-cuts/paper.pdf), [source](preprints/sheehan-hamilton-switching-cuts/paper.tex), [README](preprints/sheehan-hamilton-switching-cuts/README.md)) — PR #149. Let a Hamilton cycle in a finite simple 4-regular graph have two complementary cycles. Cut edges are labelled separately even if endpoints coincide.
  - **[PROVED]** At most eight cut edges suffice for a second Hamilton cycle (`Sheehan.twoCycle_small_cut_headline`). For two or four, [local rerouting](lean/MathProofs/Sheehan/SmallBoundary.lean) keeps the crossing set and all outside edges fixed. This last result requires only one disjoint cycle on a proper vertex set.
  - **[PROVED]** With six cut edges, either a second Hamilton cycle uses all six or at least nine distinct pairs occur as exact crossing sets (`Sheehan.sixCut_twoCycle_headline`).
  - **[PROVED]** With eight cut edges, a second Hamilton cycle uses exactly two, four or eight (`Sheehan.eightCut_twoCycle_headline`), regardless of shore size or singleton support. An [exchange of pairings](lean/MathProofs/Sheehan/EightCutCert/Exchange.lean) relates split counts across completions. The kernel checks [13 refutations](lean/MathProofs/Sheehan/EightCutCert/Lines/). Independent proofs cover a [missing matching](lean/MathProofs/Sheehan/EightCutCert/Unsat.lean) and [shores through order twelve](lean/MathProofs/Sheehan/EightCutCensus/).
  - **[PROVED]** Berman and Thomason parity, marked four-cut switching, alternating rectangles and an odd-shore family, quartic packing bounds, and four-vertex connectivity of the 22-vertex fixture. For every positive `k` a single four-vertex-connected quartic graph on `40k` vertices has `7^k` distinct Hamilton cycles that fail the weak blue-domination criterion.
  - A uniquely Hamiltonian graph with two complementary cycles would require at least ten edges joining them (`Sheehan.twoCycle_cut_at_least_ten`). Sheehan's conjecture remains open. See the [Lean proof map](lean/docs/sheehan-hamilton-switching-cuts.md), [theorem statements](lean/MathProofs/Sheehan/Main.lean) and [verification receipt](VERIFY-149.md).

- [Exact motif counts near neighborhood prototypes](preprints/prototype-motifs/) ([PDF](preprints/prototype-motifs/paper.pdf), [source](preprints/prototype-motifs/paper.tex), PR #173). **[PROVED]** Count ordinary or induced unlabeled copies of any fixed simple bipartite pattern from adjacency lists in deterministic soft-linear bit time. Either shore may have the promised bounded number of prototypes, bounded error radius and bounded true residual pair width. The algorithm recovers representatives and eliminates roles without a supplied decomposition. [Lean](lean/MathProofs/PrototypeMotifs/Headline.lean) · [Proof map](lean/docs/prototype-motifs.md) · [Verification](VERIFY-173.md) · [Research statement](research/prototype-residual-fixed-motifs/PROOF.md)

- [Exact dealer entropy for pooled threshold exposure](preprints/pooled-threshold-exposure/) ([PDF](preprints/pooled-threshold-exposure/paper.pdf), [source](preprints/pooled-threshold-exposure/paper.tex), [Lean proof map](lean/docs/pooled-threshold-exposure.md), [verification](VERIFY-174.md)) — PR #174.
  - **[PROVED]** For disjoint thresholds `kⱼ + 1` with local caps `kⱼ` and pooled budget `B`, [`PooledExposure.headline`](lean/MathProofs/PooledExposure/Main.lean) gives the exact minimum dealer entropy of `min(∑ kⱼ, max(B, max kⱼ))` field words. The converse allows nonlinear dealers and nonuniform seeds. Scaled Hasse derivatives attain it under the explicit subfield and extension-degree conditions, also for charged mixed openings.
  - **[PROVED]** [Classical adaptive history probabilities](lean/MathProofs/PooledExposure/Adaptive.lean), [online simulation](lean/MathProofs/PooledExposure/Online.lean) and the [1,024-bit optimum](lean/MathProofs/PooledExposure/Example.lean) for eight threshold-five contexts of fifteen cells each over a 128-bit field at budget eight. The theorem concerns the share layer.

- [Local degree spread in a smallest directed-triangle counterexample](preprints/caccetta-haggkvist-local/) ([PDF](preprints/caccetta-haggkvist-local/paper.pdf), [source](preprints/caccetta-haggkvist-local/paper.tex), PR #175). **[PROVED]** In a minimum-order counterexample to the triangle case of Caccetta–Häggkvist, the total excess over local minimum outdegrees satisfies an explicit lower bound. Some outneighborhood has unequal internal outdegrees. For constant outdegree divisible by three, some local range is at least two. [Lean](lean/MathProofs/CHLocal/Main.lean) · [Proof map](lean/docs/caccetta-haggkvist-local.md) · [Verification](VERIFY-175.md) · [Dossier](research/caccetta-haggkvist-local/)

- [Counting linear extensions and minimizing jumps](preprints/polyspace-poset-algorithms/) ([PDF](preprints/polyspace-poset-algorithms/paper.pdf), [source](preprints/polyspace-poset-algorithms/paper.tex), PR #176). **[PROVED]** [Lean](lean/MathProofs/PolyspacePoset/BoundedChoice.lean) proves exact counting by both evaluators and an attained minimum jump number. [Histogram](lean/MathProofs/PolyspacePoset/Histogram.lean) verifies all bins. A [permutation proof](lean/MathProofs/PolyspacePoset/VolumeIdentity.lean) establishes the volume identity. [One fixed device](lean/MathProofs/PolyspacePoset/UniformDevice.lean) returns both answers in $O^*(2.4889^n)$ moves and polynomial space including all instruction generation. The [fast counter](lean/MathProofs/PolyspacePoset/FastCounter.lean) returns the count alone in $O^*(2.47144^n)$ moves and polynomial space, including selection, weighted traversal and exact division. [Verification and proof map](VERIFY-176.md)

- [Sharp strong cliques in $C_6$-free graphs](preprints/c6-sharp/) ([PDF](preprints/c6-sharp/paper.pdf), [source](preprints/c6-sharp/paper.tex), [Lean proof map](lean/docs/c6-sharp.md), [verification](VERIFY-177.md), PR #177). **[PROVED]** For every $\Delta\ge5$, the maximum size of a strong clique in a finite simple graph of maximum degree at most $\Delta$ with no six-cycle is $5\Delta-10$. A $K_5$ with $\Delta-4$ private leaves at each vertex attains the bound. See [`C6Sharp.sharp`](lean/MathProofs/C6Sharp/Main.lean).

- [Counting and finding four-cycles from finite-field adjacency rank](preprints/low-rank-exact-c4/) ([PDF](preprints/low-rank-exact-c4/paper.pdf), [source](preprints/low-rank-exact-c4/paper.tex), [Lean proof map](lean/docs/low-rank-exact-c4.md), [verification](VERIFY-178.md), PR #178). **[PROVED]** From adjacency lists alone, compute the exact count and return a witness if positive. For a fixed field of order $q$ and adjacency rank $d$, the indexed bit-cost bound is $\widetilde O(n+m+q^d)$. [The statements](lean/MathProofs/RankC4/Main.lean) cover bipartite and simple undirected graphs.

- [Exact min-plus formula complexity of directed TSP](preprints/tropical-tsp-formula/) ([PDF](preprints/tropical-tsp-formula/paper.pdf), [source](preprints/tropical-tsp-formula/paper.tex), [Lean proof map](lean/docs/tropical-tsp-formula.md), [verification](VERIFY-180.md), PR #180). **[PROVED]** Fixed binary trees for directed tours and prescribed-endpoint paths have exact variable count $H(d)=4^d 2^{(\log_2 d)^2/4+O(\log d)}$ for $d$ arcs. [Lean](lean/MathProofs/TropicalTSP.lean) also gives the exact recurrence for nonnegative prices and the same bounds on ternary and three-level directed metric inputs.

- [Balance and adjacent pairs in a strict majority order](preprints/majority-chord/) ([PDF](preprints/majority-chord/paper.pdf), [source](preprints/majority-chord/paper.tex), [Lean proof map](lean/docs/majority-chord.md), [verification](VERIFY-184.md), PR #184). **[PROVED]** A swap inequality localizes balance in uniform linear extensions. With a strict total majority order and at least two labels, width at most two guarantees an adjacent maximizer. [Lean](lean/MathProofs/MajorityChord.lean) certifies a nine-label example with global maximum $282/566$ and adjacent maximum $280/566$, and a width-three example with maxima $172/347$ and $171/347$.

- [Strong cliques in $C_{10}$-free graphs](preprints/c10-strong-clique/) ([PDF](preprints/c10-strong-clique/paper.pdf), [source](preprints/c10-strong-clique/paper.md), [Lean proof map](lean/docs/c10-strong-clique.md), [verification](VERIFY-183.md), PR #183). **[PROVED]** For maximum degree at most $d$, the exact values through $d=8$ are $0,1,5,10,18,22,28,34,39$. The maximum is $9d-36$ for every $d\ge 9$. [Lean proves the exact profile](lean/MathProofs/C10StrongClique.lean) at every cap.

- [Counting linear extensions by Hasse vertex cover](preprints/hasse-vertex-cover-fpt/) ([PDF](preprints/hasse-vertex-cover-fpt/paper.pdf), [source](preprints/hasse-vertex-cover-fpt/paper.tex), [Lean proof map](lean/docs/hasse-vertex-cover-fpt.md), PR #187). **[VERIFIED in Lean]** The [machine theorem](VERIFY-187.md#all-input-machine-checks) gives a common $C(k)(L+1)^4$ bound for two [binary-stack machines](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCommonTime.lean), with input length $L=n^2+n+1$ and primitive-recursive $C$. Physical replay remains partial. [Lean](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDecode.lean) computes the exact binary count from the encoded comparison matrix. [Algebraic stages](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCost.lean) have a quadratic input-length bound times a primitive-recursive parameter factor. [Stack routines](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseBitAddress.lean) have transition proofs, and stack flows run the core orders, the type census and the [grid filter](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridSize.lean) from the core length and the number of labels. The [adaptive binary-stack machine](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCoreDispatch.lean) includes both Cramer tables and the [sample sweep](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSweepStage.lean). It skips interpolation on empty and [full cores](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFullTime.lean). For a proper nonempty core of size $h$ with $q$ compatible orders, the [halt times](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProperClock.lean) differ by $q(3h+5)$ transitions. The [quartic exponent](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseMachineDegree.lean) in input length is sharp for both machines, already on one edge with isolated labels. The [proposed canonical replay](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSegmentUnique.lean) fixes the order, subtotal and ordinary time at every call. The [proposed reconstruction time](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseReconstructionTime.lean) depends only on $h$ and the label count. Tranche 43 [separates the grid and recursive calls](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRootClock.lean) from shared record handling. On a nonempty proper core, record production [would exceed $2^{1216}$ steps](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProductionGrowth.lean) per order even excluding recursion. Tranche 44 proposes [one grid clock](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridClock.lean) for each $h,n$ and [reuses recursive times](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCensusClock.lean) for equal type censuses. Tranche 45 [splits the grid into independent sweeps](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridVisits.lean). Tranche 47 counts nested calls and returns in a [recursive clock](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseRecursiveClock.lean). Tranche 48 proposes [arithmetic grid timing](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGridFormula.lean) and [one root duration per order when no type repeats](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseUnitClock.lean). The [Python results](research/reports/2026-11-29-hasse-vertex-cover-fpt/clock-predictions.json) give absolute grid and halt predictions for one edge with one through four isolated labels. Tranche 49 proposes [table-writer timing](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWriterClock.lean) and [arithmetic root times for repeated types](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseArithmeticClock.lean). Tranche 50 sums [all controller trials](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOrderClock.lean) and proposes [least fuel budgets for both programs](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAdaptiveClock.lean) directly from the input. Tranche 54 proposes [the exact retained points](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeNodes.lean) $2,\ldots,n+60555265$ for a two-label core. Tranche 55 proposes [a determinant sign proof](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgePivots.lean) for the order-168 system, with positive values only at retained points 2 and 4. Tranche 56 gives a proposed [first advance cost](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeAdvance.lean) at every width by counting the work on all tuples and on permutations separately. Tranche 59 proposes [the exact positive bit sum](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgePositiveTotal.lean) and [all eight one-edge cutoffs](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEdgeExact.lean) without a numerical hypothesis. Tranche 60 proposes [replay from inside interpolation](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDrainHalt.lean). [Python](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_drain.py) checked 16 controller suffixes through halt. Tranche 61 proposes the [compiled entry-to-halt trace on antichains](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEntryLiteral.lean). Six [weighted replays](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_entry.py) computed all 309 samples. Tranche 62 proposes a [single pass from the first accepted tuple](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEntryWalk.lean) with [one TM2 step per observation](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseEntryIndex.lean). [Python](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_steps.py) checked two rows of unary squaring on six inputs. Tranche 63 proposes [every step from header to halt](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedPath.lean) and a [sharp minimum time](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedMinimum.lean) above $5\cdot10^{34}$ transitions. Tranche 64 proposes an [ordered projection](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedProjection.lean) of every paired step and [direct access](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCopyCursor.lean) to every instruction in the first width copy on antichains. [Python](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_projection.py) modeled six projections and [checked](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_packed.py) 258 selected reconstruction instructions at the original widths. Tranche 65 proposes [full log recovery](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedStream.lean) from these blocks and [direct access](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWidthCursor.lean) throughout the width builder on antichains. Tranche 66 proposes [checking individual instructions and compressed calls](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWitnessExact.lean) against the paired log. [Python](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_step_witness.py) generated 24,142 caller action words and checked 30 windows. Tranche 67 proposes [executing the original paired code](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseAffineRun.lean) in groups that expand to the complete ordered instruction sequence. [Python](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_affine.py) matched 498,648 individual instructions on small examples and checked four isolated arithmetic loops at the original width. Tranche 68 reached halt on the empty input with output one in a [compressed Python model](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_paired_full.py). Tranche 69 is **PARTIAL, UNVERIFIED**. The proposed [single-step loop](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedDirect.lean) starts at the header or at an exact transition. [Python](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_paired_focus.py) recorded 982 individual instructions in 52 windows and calculated the locations of all 50 quotient-one writes. Tranche 73 proposes [checking the recorded rows on a second stack file](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedGuided.lean). Tranche 74 proposes a [reusable index](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedViews.lean) of both configurations at every paired step, including the transition to halt. Tranche 75 proposes [selecting stack operations by rank](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePairedSelect.lean). Tranche 76 proposes [checking the full transfer order](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseOrderedSurvey.lean). Tranche 77 proposes [two complementary passes through halt](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSplitObservation.lean). Tranche 78 proposes [streaming the individual checks](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseTandemRun.lean) without storing the log. Tranche 79 proposes [a standalone grouped run](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSoloRun.lean) and [agreement with the individual checker](research/reports/2026-11-29-hasse-vertex-cover-fpt/HassePacketTandem.lean) for each submitted packet sequence. Tranche 80 proposes [indexed access to each accepted step](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseIndexedHalt.lean) and [twelve packets for width construction on every antichain](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseWidthAcceptance.lean). Tranche 81 proposes [strict acceptance after regrouping](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStrictWidth.lean) and [checking individual intervals and their gaps](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseStrictObservation.lean). Tranche 82 proposes [strict acceptance of the unchanged guides](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGuideAcceptance.lean) and [ordered observation across indexed ranges and live gaps](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGuideObservation.lean). On empty input the [scalar replay](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_zero_prefix.py) raised the prior count to 582,588,583,220,780 distinct positions. Including the [bit-parallel doublings](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_double_steps.py), with shared control and height updates, gives 10,774,942,933,272,340. Tranche 83 proposes a [live check of 49 division intervals](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDivisionGap.lean). [Bit tests on both source tapes](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_gaps.py) closed four gaps, bringing the total to 12,405,842,653,844,335 distinct positions with shared control. Tranche 84 filled four more division gaps. The [audited total](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_div_receipts.py) is 14,036,742,374,419,494 distinct positions with 73,027 gaps. Separate [grouped checks](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_scan_interiors.py) matched 51,181 ordered runs in 10,098 scan interiors. The [proposed Lean reader](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseScanInterior.lean) checks each run on the live file. Tranche 85 filled four more gaps. The [combined audit](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_gap_partition.py) gives 15,667,642,094,997,529 distinct positions and 73,023 gaps. [Grouped checks](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_unit_packets.py) matched all 49 sample divisions without adding individual positions. Both named machines now have a [proposed common bound](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseCommonTime.lean). Tranche 86 closed four more division gaps, bringing the total to 17,298,541,815,578,152 distinct positions with 73,019 gaps. [Grouped replay](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_middle_cycles.py) checked the middle rows of all 4,999 arithmetic passes without adding individual positions. The [proposed Lean comparison](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseMiddleGaps.lean) restricts each gap to the accepted cycle. Tranche 87 closed four more division gaps. The [audit](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_gap_partition.py) gives 18,929,441,536,161,075 distinct positions with 73,015 gaps. [Grouped word counts](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_gap_frequencies.py) found a single word in 40,947 of these gaps. The [proposed comparison](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGapConstant.lean) relates a full-length count to agreement at every step. Grouping adds no individual observations. Tranche 88 closed four more division gaps. The [combined audit](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_gap_partition.py) gives 20,560,341,256,746,010 distinct positions and 73,011 gaps. [Grouped replay](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_gap_runs.py) found 40,943 constant gaps and 226 with one change. The [proposed Lean proof](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseTwoRuns.lean) locates that change using the frequency of the first word. Tranche 89 closed six more division gaps, bringing [individual coverage](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_gap_partition.py) to 23,006,690,837,626,555 distinct positions with 73,005 gaps. [Grouped replay](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_unit_slices.py) preserved the order in all 999 remaining sample-division gaps without adding individual observations. The [proposed Lean proof](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseUnitCrop.lean) compares each slice with the compiled path. Tranche 90 closed the last 19 first-probe gaps in the sample divisions. The [audit](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_gap_partition.py) gives 30,753,464,510,429,494 distinct positions checked with shared control. [Grouped replay](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_gap_order.py) preserved word order in all 72,986 remaining gaps without adding individual observations. The [proposed Lean reader](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseGapPackets.lean) strictly checks packets at each gap. Tranche 91 closed the three later probe interiors in sample 0. The [audit](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_probe_replay.py) gives 35,471,160,792,303,790 distinct positions checked and 72,983 gaps, including 144 later sample interiors. [Ordered replay](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_order_tables.py) matched all 51,181 original interior runs without adding individual observations. The [proposed Lean proof](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProbeCompletion.lean) reuses one packet collection for different selections. Tranche 92 added 6,115,566,390,566,447 distinct checks in sample 1 and the [final division](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_final_probes.py). The total is 41,586,727,182,870,237 positions, some from calculated states with shared control. Of 72,978 remaining gaps, 17 are in the final division and 143 are later sample interiors. The [proposed Lean argument](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseFiveInteriors.lean) combines the five selections while preserving the remaining order. Tranche 93 closed probes 6 and 7 in sample 1, adding 3,727,551,103,157,659 positions from calculated states with shared control. The [incremental audit](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_probe_resume.py) and full replay agreed on 45,314,278,286,027,896 distinct positions and 72,976 remaining gaps, including 141 sample probe interiors. The [proposed Lean proof](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseSampleRestart.lean) assumes the prior count, two whole gaps and one accepted division run. Tranche 94 closed five later sample interiors. The [reconstructed intervals](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_probe_checkpoint.py) and incremental restarts agree on 52,594,685,173,913,177 distinct positions through first halt and 72,971 gaps. A fresh 128-module Lean build verified [local transfers](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProbeReceipt.lean) given calculated tape states and [prefix counts](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseProbePrefix.lean) given a whole gap and valid prior windows. Tranche 96 proves the [paired trace](research/reports/2026-11-29-hasse-vertex-cover-fpt/HasseDispatchPaired.lean) for the empty input, with exact first halt at 54,806,021,878,359,603,266,699,481,585,837,885 steps and output one. The [compiled walk](research/reports/2026-11-29-hasse-vertex-cover-fpt/README.md#the-empty-input-from-header-to-halt) locates every configuration in the 196 probe intervals at its unique clock. The [grouped replay](research/reports/2026-11-29-hasse-vertex-cover-fpt/check_live_dispatch.py) matched 9,800 return rows. Tranche 97 closed the [first gap outside division](research/reports/2026-11-29-hasse-vertex-cover-fpt/README.md#the-first-gap-outside-division) and probes 33, 34, 35 and 37. Physical checks added 19,685,789,987,429,293 positions from calculated states with shared control, bringing the total to 93,306,245,964,719,318 with 72,953 gaps. A physical run of every transition remains open. The [audit of 488 freshly built modules](VERIFY-187.md#tranche-97-verification-totals) includes a one-edge subtotal of 6,150,368,727 set bits. For three labels, the [first sufficient power of two](VERIFY-187.md#three-label-threshold) is $2^{2472}$ for both machines. [Probes 38 and 39](VERIFY-187.md#probe-39) raise physical coverage to 97,033,797,067,880,033 positions with 72,951 gaps. The [direct numerical count](VERIFY-187.md#direct-signed-inspection-count) matched all 37,278,589,560,845 positive tail bits. [Both legs of the first point move](VERIFY-187.md#both-legs-of-the-first-moveword) and probes [47](VERIFY-187.md#probe-47-and-restart-36) and [49](VERIFY-187.md#serial-probe-49-and-restart-37) bring coverage to 112,118,696,798,954,875 positions with 72,944 gaps. [Probes 50 through 57](VERIFY-187.md#probes-50-51-53-54-55-and-57) raise coverage to 121,554,089,362,717,676 positions with 72,938 gaps. [Probes 58, 59, 61, 62, 63, 65, 66, 67, 69, 70, 71, 73, 74, 75, 77, 78, 79, 81, 82, 83, 85, 86 and 87](VERIFY-187.md#probes-58-59-61-62-63-65-66-67-69-70-71-73-74-75-77-78-79-81-82-83-85-86-and-87) raise it to 158,305,514,439,065,283 positions with 72,915 gaps. [Probe 89](VERIFY-187.md#probe-89-and-restart-67) closed the subtraction in sample 22. [Probes 90 and 91](VERIFY-187.md#probe-91-and-restart-69) closed its first rewind and comparison. [Probes 93 through 95](VERIFY-187.md#probe-95-and-restart-72) closed the other three interiors in sample 23. [Probes 97](VERIFY-187.md#probe-97-and-restart-73), [98](VERIFY-187.md#probe-98-and-restart-74) and [99](VERIFY-187.md#probe-99-and-restart-75) closed the remaining scheduled interiors in sample 24. [Probes 101 through 103](VERIFY-187.md#counting-the-interiors-in-sample-25) closed the remaining interiors in sample 25. The [first point copy](VERIFY-187.md#first-point-copy), [sample 26 interiors](VERIFY-187.md#reproducing-restarts-79-through-81) and [first product scans](VERIFY-187.md#reproducing-the-product-scans) bring coverage to 191,251,609,354,534,079 positions with 72,897 gaps. A [256-bit residue count](VERIFY-187.md#the-whole-positive-total-in-one-word) fixes all 37,278,589,560,845 positive tail bits numerically and every digit of the predicted times on three to six labels for both machines. [Tranche 105](VERIFY-187.md#tranche-105-on-nibbles) addressed the original fourteen proof failures and four more from the last scan. [Tranche 106](VERIFY-187.md#tranche-106-on-nibbles) separates the proposed bit sum from both grid reductions and schedules [audits](VERIFY-187.md#audits-before-visits-and-before-tails) at 818 and 826 modules. [Tranche 107](VERIFY-187.md#tranche-107-on-nibbles) schedules 883 modules before visits and 891 before tails, matches all 26,025 ordered minors and [recounts](VERIFY-187.md#counting-at-individual-slice-boundaries) 26,720 distinct slices in degrees two and six. [Tranche 108](VERIFY-187.md#signed-representatives-in-mask-order) checks the order of the 7,776 cancelling pairs and 10,107 single codes and matches all sixteen column totals. The [backward calculation](VERIFY-187.md#backward-counts-for-the-middle-degrees) checks all 159,520 distinct slices separately. [Tranche 109](VERIFY-187.md#tranche-109-on-nibbles) checks both field sums on every slice, recomputes [all 9,970 distinct final slices](VERIFY-187.md#exact-packing-in-the-last-slice-of-every-job) at the exact field widths and [bounds the doubling budgets](VERIFY-187.md#doubling-budgets-before-grid-reductions) before either grid reduction. [Exact-width packing](VERIFY-187.md#exact-packing-across-all-slices) matched all 159,520 distinct slices numerically. The [four doubling thresholds](VERIFY-187.md#first-audit-on-bakkie-in-tranche-113) and all but the last 22 decimal digits of the eight halt times are verified in Lean. Matching [129 selected bits](VERIFY-187.md#selecting-129-clock-bits) of four clocks is equivalent to all eight predictions. With both grid reductions, [pairing low bits](VERIFY-187.md#a-45-bit-test-from-balanced-digits) reduces the test to 45 bits of one clock. The [eight verified groups](VERIFY-187.md#eight-groups-and-the-four-grids) account for 578,533,053,370 positive set bits. Lean checked 32 batches in both tables and the combined grid arithmetic with seven previously checked spans as hypotheses. The [joint audit](VERIFY-187.md#auditing-all-824-modules-before-the-batch-checks) covers 825 modules and overlapping audits cover 832. [Samples 31 through 33](VERIFY-187.md#coverage-and-next-job-after-restart-102) bring coverage to 224,275,483,327,745,939 positions with 72,876 gaps. The [reverse audit](VERIFY-187.md#reverse-audit-through-restart-102) matched all 97 published restarts. The other 56 groups, both full grid calculations, 902-module audit, exact one-edge clocks and continuous physical replay remain open. Two [paper builds](VERIFY-187.md#tranche-115-manuscript) matched byte for byte. [Verification](VERIFY-187.md) · [Research report](research/reports/2026-11-29-hasse-vertex-cover-fpt/)

- [Strong cliques in graphs without twelve-cycles](preprints/c12-sharp/) ([PDF](preprints/c12-sharp/paper.pdf), [source](preprints/c12-sharp/paper.tex), [Lean proof map](lean/docs/c12-sharp.md), [verification](VERIFY-189.md), PR #189). **[PROVED]** For every $\Delta\ge22$, a largest strong clique in a finite $C_{12}$-free simple graph of maximum degree at most $\Delta$ has $11\Delta-55$ edges. A $K_{11}$ with $\Delta-10$ private leaves at each vertex attains equality. [Lean](lean/MathProofs/C12Sharp/Main.lean) includes the [original degree-27 statement](research/dossiers/c12-strong-clique/DEGREE27.md).

- [Strong cliques in graphs without fourteen-cycles](preprints/c14-sharp/) ([PDF](preprints/c14-sharp/paper.pdf), [source](preprints/c14-sharp/paper.tex), [Lean proof map](lean/docs/c14-sharp.md), [verification](VERIFY-190.md), PR #190). **[PROVED]** For every $\Delta\ge26$, a largest strong clique in a finite $C_{14}$-free simple graph of maximum degree at most $\Delta$ has $13\Delta-78$ edges. A $K_{13}$ with $\Delta-12$ private leaves at each vertex attains equality. [Lean](lean/MathProofs/C14Sharp/Main.lean) includes the [original degree-34 statement](research/dossiers/c14-strong-clique/README.md).

- [Strong cliques in graphs without even cycles](preprints/even-cycle-sharp/) ([PDF](preprints/even-cycle-sharp/paper.pdf), [source](preprints/even-cycle-sharp/paper.tex), [Lean proof map](lean/docs/even-cycle-sharp.md), [verification](VERIFY-192.md), PR #192). **[PROVED]** For every $k\ge4$ and $\Delta\ge7(k-1)-\max(1,\lfloor(k-1)/100\rfloor)$, a largest strong clique in a finite $C_{2k}$-free simple graph of maximum degree at most $\Delta$ has $(2k-1)(\Delta-k+1)$ edges. A $K_{2k-1}$ with $\Delta-2k+2$ private leaves at each vertex attains equality. [Lean](lean/MathProofs/EvenCycleSharp/Main.lean) proves the same formula for every $k\ge3$ from the lower general threshold $f(k)$, hence at every cutoff of the [original dossier](research/dossiers/even-cycle-strong-clique/sharp-all-large-degree/README.md).

- [Strong cliques in graphs without sixteen-cycles](preprints/c16-sharp/) ([PDF](preprints/c16-sharp/paper.pdf), [source](preprints/c16-sharp/paper.tex), [Lean proof map](lean/docs/c16-sharp.md), [verification](VERIFY-193.md), PR #193). **[PROVED]** For every $\Delta\ge42$, a largest strong clique in a finite $C_{16}$-free simple graph of maximum degree at most $\Delta$ has $15\Delta-105$ edges. A $K_{15}$ with $\Delta-14$ private leaves at each vertex attains equality. [Lean](lean/MathProofs/C16Sharp.lean) derives this from [the general even-cycle theorem](lean/MathProofs/EvenCycleSharp/Main.lean) at $k=8$ and proves the same formula for every $\Delta\ge30$, including the [original degree-42 statement](research/dossiers/c16-strong-clique/README.md).

- [Five prescribed circuits with a spanning-tree complement](preprints/prescribed-cdc/) ([PDF](preprints/prescribed-cdc/paper.pdf), [source](preprints/prescribed-cdc/paper.tex), [Lean proof map](lean/docs/prescribed-cdc.md), [verification](VERIFY-186.md), PR #186). **[PROVED]** Let five vertex-disjoint circuits of a cyclically four-edge-connected cubic graph leave a spanning tree when their edges are deleted. [Lean](lean/MathProofs/PrescribedCDC.lean) proves that the contraction has a nowhere-zero four-flow and that the graph has a five-cycle double cover with the circuits as one layer (`PrescribedCDC.main`). The kernel checks the finite register, including a certificate of 5,230 chunks for the thin products. **[COMPUTED]** The [independent replay](research/prescribed-cdc-register/) passes for 53,305 representatives.

- [Hasse-treedepth hardness for counting linear extensions](preprints/hasse-treedepth-hardness/) ([PDF](preprints/hasse-treedepth-hardness/paper.pdf), [source](preprints/hasse-treedepth-hardness/paper.tex), [Lean proof map](lean/docs/hasse-treedepth.md), [verification](VERIFY-191.md), PR #191). **[PROVED]** For a finite simple graph $G$ on $n$ vertices and $r\ge1$, [`HasseTreedepth.hasseTreedepth_reduction`](lean/MathProofs/HasseTreedepth/Main.lean) builds for every prime $p$ a poset $P_p$ with at most $(n+r+2)^4(p+1)$ elements and height at most $3r+9$. Its cover graph has treedepth at most $r\max(d,r-1)+2r+6$ when $G$ has treedepth at most $d$. $G$ has an equitable $r$-coloring if and only if some prime $p\in(D,(32(D+1))^4]$, where $D\le(n+r+1)^4$, does not divide the number of linear extensions of $P_p$. [`HasseTreedepth.Fellows.multiClique_iff_equitable`](lean/MathProofs/HasseTreedepth/FellowsReduction.lean) proves the reduction of Fellows et al.: a finite graph with a coloring by $k\ne1$ classes has a multicolored clique if and only if an explicit graph with treedepth at most $r+3$, where $r=2k^3+4k^2$, has an equitable $r$-coloring, and on that graph this agrees with the version with at most $r$ colors. **[PROVED]** [`HasseTreedepth.Param.fpt_of_w1`](lean/MathProofs/HasseTreedepth/Hardness.lean) proves, in every cost model and with no other input, that counting linear extensions in FPT time in the treedepth of the cover graph plus the height (or the treedepth alone, `fpt_of_w1_td`) makes every problem of W[1] fixed-parameter tractable. Here W[1] is defined through weighted satisfiability of circuits of weft one ([`Circuits.lean`](lean/MathProofs/HasseTreedepth/Circuits.lean)). The concrete tree machine satisfies the laws of the cost model (`fpt_of_w1_tree`). The queries are built by explicit functions whose polynomial running time is proved from the laws, and [`HasseTreedepth.Param.cliqueReduction`](lean/MathProofs/HasseTreedepth/CliqueReduction.lean) proves the FPT reduction from Clique to Multicolored Clique. Clique is W[1]-hard in every cost model (`HasseTreedepth.Param.w1Hard_clique`), by the reduction of Downey and Fellows from the circuits of weft at most one: [`WeftOne.lean`](lean/MathProofs/HasseTreedepth/WeftOne.lean) formalizes their weft-one normal form (`prof_output`), every well-formed weft-one circuit of depth at most $d$ having a bounded-size normal form computing its output, and [`WeftCliqueWide.lean`](lean/MathProofs/HasseTreedepth/WeftCliqueWide.lean) proves their second step at every depth: a graph for a normal form whose rows have at most $w$ literals, with a certificate level for each clause and each tuple of places, whose cliques of $k+m(1+(2k+1)^w)$ vertices are exactly the weight-$k$ satisfying assignments of its $m$ clauses (`wGraph_iff`). [`WeftReductionWide.lean`](lean/MathProofs/HasseTreedepth/WeftReductionWide.lean) composes it with the normal form at every budget $d$, with $w=2^d$ (`wcsMapW_correct`), and bounds the parameter and the size of the images (`wcsMapW_param_le`, `wcsMapW_size_le`). [`BuildWeftCliqueWide.lean`](lean/MathProofs/HasseTreedepth/BuildWeftCliqueWide.lean) proves that the map of that reduction is computed in polynomial time in every cost model (`pts_wcsMapW`), from the laws of the cost model, which gain no law, so it is computable in FPT time (`fptComputable_wcsMapW`) and an FPT reduction (`wcsReductionW`). For the circuits of depth at most two, whose normal form is narrow ([`WeftBounds.lean`](lean/MathProofs/HasseTreedepth/WeftBounds.lean), `prof_le_two_output`), a graph with fewer vertices is proved as well ([`WeftClique.lean`](lean/MathProofs/HasseTreedepth/WeftClique.lean), `wcGraph_iff`; [`WeftReduction.lean`](lean/MathProofs/HasseTreedepth/WeftReduction.lean), `wcsMap_correct`; [`BuildWeftClique.lean`](lean/MathProofs/HasseTreedepth/BuildWeftClique.lean), `pts_wcsMap`, from a law for folds that the cost model gains there). Hence exact counting is not FPT in the treedepth of the cover graph plus the height unless FPT = W[1].

## Versions and citations

Corrections and revisions are recorded as new versions, with previously released versions remaining accessible in git history — see [`history.md`](history.md). To cite an individual manuscript, use the BibTeX block in its `preprints/<slug>/README.md`.
