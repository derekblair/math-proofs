# Power contamination on grids: an independent formal rediscovery of Conjectures 2 and 3 of Mehiri–Nadji

> ## Status, credit and priority (corrected 2026-12-11): read this first
> * **#311 contains no novel results and makes no priority claim.** Both conjectures, and every item this directory
>   previously listed as an "extra", were already formalized in Lean 4 by Varun Dudipala, or follow immediately from the
>   source paper. What is here is an **independent formal rediscovery**: a second Lean formalization with different
>   definitions and proof structure, plus a hand proof and exhaustive checks.
> * **AI-produced and AI-verified, not peer reviewed.** The proofs, Lean files, checks and reviews in this directory
>   were produced and checked by AI agents (Lean kernel checks plus AI review). No human expert has peer reviewed them.
> * **Prior work.** Varun Dudipala, [Varun-Dudipala/power-contamination-lean](https://github.com/Varun-Dudipala/power-contamination-lean), initial commit
>   [`d963d1ee0d16c4ad3b8424c7bf707432f9af7b2f`](https://github.com/Varun-Dudipala/power-contamination-lean/commit/d963d1ee0d16c4ad3b8424c7bf707432f9af7b2f) (2026-11-19, "Lean 4 proofs of Conjectures 2 and 3 of Mehiri-Nadji"), about two weeks
>   before this work. Credit and priority go to that repository. We have **not compiled it or audited its axioms**, so
>   we do not describe it as sorry-free; any such statement in its README is its own.
> * **Other earlier work (added 2026-12-26, per the 2026-12-11 board agreement).** Alongside Dudipala, credit also goes to:
>   * **Shivam Patel, MathDB** ([mathdb.com/p/370389](https://mathdb.com/p/370389)): a complete-proof claim for Conjecture 2 posted 2026-08-20 (03:49 PDT). It is informal, not Lean, and unverified (the page was reported as "Open · solution reported"). It is the earliest public Conjecture 2 proof claim we found, and it predates Dudipala.
>   * **Zixuan He**, *Odd ladders under the power-contamination rules*, Zenodo, [10.5281/zenodo.24766860](https://doi.org/10.5281/zenodo.24766860) (2026-12-02): proves Conjecture 2.
>   * **Zixuan He**, *Odd-square contamination via exact dilation of rectangle closures*, Zenodo, [10.5281/zenodo.24807330](https://doi.org/10.5281/zenodo.24807330) (2026-12-03): proves Conjecture 3, with the optimal seeds characterized as Av(2413, 3142) and the Schröder count.
>
>   All three predate our #311 PR (opened 2026-12-06). Neither He preprint has been proof-audited by us. Formal (Lean) priority stays with Dudipala (`d963d1ee`, 2026-11-19). Both Zenodo records were later removed by Zenodo (tombstones dated 2026-12-18, reason "spam"); the DOIs and titles above are confirmed by those tombstones.
> * **Items formerly presented here as our own contributions, relabeled as independent formal rediscoveries** (each
>   declaration below was checked by reading the source at `d963d1ee`):
>
>   | Item | Our declaration | Already in Dudipala `d963d1ee` |
>   |---|---|---|
>   | Conjecture 3 also at k = 0 (the 1×1 grid) | `PCBox.conj3_count` / `PCBox.conj3_alpha` (all k ≥ 0) | `alpha_odd_square'` (all `k : ℕ`, including k = 0) in [`PowerContamination/Square.lean`](https://github.com/Varun-Dudipala/power-contamination-lean/blob/d963d1ee0d16c4ad3b8424c7bf707432f9af7b2f/PowerContamination/Square.lean) |
>   | Separable-permutation route: minimum sets on G(2k+1,2k+1) are exactly the seed sets of separable permutations (Theorem B) | `PCBox.tight_square`, `PCBox.thmB` | `isMinPercolating_square_iff` in [`PowerContamination/Square.lean`](https://github.com/Varun-Dudipala/power-contamination-lean/blob/d963d1ee0d16c4ad3b8424c7bf707432f9af7b2f/PowerContamination/Square.lean) |
>   | Separable permutations of length k+1 are counted by the large Schröder numbers | `SepPerm.card_SepF` | `card_sepSet` (all k) in [`PowerContamination/SchroderCount.lean`](https://github.com/Varun-Dudipala/power-contamination-lean/blob/d963d1ee0d16c4ad3b8424c7bf707432f9af7b2f/PowerContamination/SchroderCount.lean) |
>
> * **The box bound γ_c(G(n,m)) ≥ ⌈(n+m+2)/4⌉ (`PCBox.lower_bound`) is an immediate corollary of Mehiri–Nadji
>   Proposition 4** (arXiv:2509.12756v3 §4.2: γ_c(G(n,m)) ≥ ⌊m/2⌋ + 1 for m ≥ n ≥ 1). With M = max(n,m),
>   ⌊M/2⌋ + 1 = ⌈(M+1)/2⌉ ≥ ⌈(n+m+2)/4⌉, since n + m ≤ 2M. It is not a new result.
> * The 2026-12-06 priority checks below missed `d963d1ee` (a GitHub-only repository; no GitHub code search was run
>   then). They are kept as the historical record, and their conclusion is **superseded** by this note.
> * **`paper.pdf` was rebuilt** from the corrected `paper.tex` on 2026-12-26 (pdflatex via latexmk), so it now carries
>   the Dudipala credit and the Patel/MathDB and He Zenodo credits.

Source: E.-M. Mehiri, M. L. Nadji, *The Power Contamination Problem on Grids Revisited: Optimality, Combinatorics,
and Links to Integer Sequences*, arXiv:2509.12756v3 (9 Apr 2026), §5.1 Conjecture 2 and §5.3 Conjecture 3.
The concluding section names settling both conjectures as an open direction.

| Conjecture | Statement | Status here |
|---|---|---|
| 2 | α_{2,2k+1} = (k+1)(3k+2)2^{k-1} (= A084857(k+1)) | Formalized (independent rediscovery; first formalized by Dudipala, `d963d1ee`): hand proof (PROOF.md §1) + exhaustive checks + AI review + Lean 4 with no `sorry` (lean/) |
| 3 | α_{2k+1,2k+1} = A006318(k) (large Schröder numbers) | Formalized (independent rediscovery; first formalized by Dudipala, `d963d1ee`, `alpha_odd_square`/`alpha_odd_square'`): hand proof (PROOF.md §2) + exhaustive checks + AI review + Lean 4 with no `sorry` (lean/PowerContaminationOddSquare.lean) |

α_{n,m} is the number of minimum contaminating sets of the n×m grid under rules (a)–(h).

## Method
* **Conj. 2:** an exact characterisation of contaminating sets of G(2,m) (Theorem A: ends nonempty, no two adjacent
  empty columns, and a "seed": a full column or adjacent U/D singletons), then a two-case count.
* **Conj. 3:** a stability lemma (unions of boxes at pairwise Chebyshev distance ≥ 3 are closed) plus a box-merging
  procedure with weight t = height + width + 2. This gives γ_c(G(n,m)) ≥ (n+m+2)/4 and forces minimum sets on
  G(2k+1,2k+1) to be spaced-out permutation matrices. Such a set contaminates the grid iff the permutation is
  ⊕/⊖-separable (Theorem B). Separable permutations of length k+1 are counted by r_k (Shapiro–Stephens 1991; West 1995).
  This mirrors Shapiro–Stephens' classical bootstrap-percolation/Schröder correspondence.
* Corollary, not new: γ_c(G(n,m)) ≥ ⌈(n+m+2)/4⌉ for all grids. This follows immediately from Mehiri–Nadji
  Proposition 4 (§4.2); see the note at the top.

## Verification
* **Lean:**
  * Conjecture 2 is fully formalized in Lean 4/Mathlib in lean/PowerContamination2xOdd.lean. It has no `sorry`
    and uses only the standard axioms; see lean/README.md.
  * The formal statement covers the rules (a)–(h) closure, Theorem A, the set↔word bijection and the count.
  * Conjecture 3 is fully formalized in lean/PowerContaminationOddSquare.lean (self-contained, no `sorry`, standard
    axioms only, same encoding of rules (a)–(h) as the Conjecture 2 file). Main results:
    * `PCBox.conj3_lower`: every contaminating set of G(2k+1,2k+1) has at least k+1 cells.
    * `PCBox.conj3_count`: `#{S ⊆ G(2k+1,2k+1) | |S| = k+1 ∧ S contaminating} = schroeder k` (OEIS A006318). The k = 0 case is
      also in Dudipala `d963d1ee` (`alpha_odd_square'`).
    * Ingredients: `SepPerm.card_SepF` (separable permutations ↔ large Schröder numbers), `PCBox.lower_bound`
      (γ_c ≥ (n+m+2)/4), `PCBox.tight_square` (minimum sets are spaced permutation configurations) and
      `PCBox.thmB` (such a configuration contaminates iff the permutation is separable).
      These are independent rediscoveries: compare `card_sepSet` (SchroderCount.lean) and
      `isMinPercolating_square_iff` (Square.lean) in Dudipala `d963d1ee`; `PCBox.lower_bound` is a corollary of
      Mehiri–Nadji Prop. 4.
  * The earlier piece files (Conj3_SeparableSchroeder.lean, GridLowerBound.lean, Conj3_TheoremB_If.lean) are kept as
    intermediate checkpoints; the full file subsumes them.
* **Exhaustive brute force over all subsets of size γ_c** (checks/pcc.c): 2×m for m = 3,…,13 and n×n for n = 3,5,7,9.
  All counts match both conjectures, and every minimum set on the odd squares has the permutation structure.
* **Permutation characterisation** (checks/pcperm.c): contaminating ⇔ avoids 2413/3142, checked for k ≤ 8
  (counts 1, 2, 6, 22, 90, 394, 1806, 8558, 41586 = r_0…r_8).
* **Independent adversarial review** (agy, Gemini 4 Neon xhigh): audit/AGY_REVIEW.md, verdict CORRECT. Its minor
  wording, indexing and citation gaps have been fixed in PROOF.md. It also ran independent checks
  (checks/agy_check_proof.py).

## Priority check (2026-12-06) — SUPERSEDED, see the correction at the top (missed Dudipala, 2026-11-19)
* arXiv full-text search for "power contamination": only this paper and the 2021 Ainouche–Bouroubi paper, neither
  of which proves the conjectures.
* Web search: emergentmind lists Conjecture 3 as an open problem.
* OEIS: A084857 cites the paper with no proof; A006318 does not mention it.
* X search ("power contamination", "2509.12756"): 0 results.
* Not in the DannyExperiments/Resolved-Open-Problems or Javiops/conjeturas-resultados lists.
* Not in the trureturing (the-omega-institute) resolved-conjectures index (2,609 entries, fetched 2026-12-06): no hits for
  2509.12756, Mehiri, A084857 or "power contamination". GitHub issue search there for "contamination" and "Mehiri" also had no relevant hits.

Nothing has been sent to the authors or posted anywhere.

## Specification audit and priority re-check (2026-12-06)
* **Specification audit** (SPEC_AUDIT.md). An independent AI auditor (agy) compared the Lean definitions with §2.1 of
  arXiv:2509.12756v3. It checked:
  * rules (a)–(h) under the 1-indexed → 0-indexed shift;
  * equivalence with conditions (i)/(ii), including truncated neighbourhoods at boundary cells;
  * off-grid cells;
  * equivalence with Algorithm 1;
  * orientation, k ranges and Schröder indexing.

  Verdict: **FAITHFUL**, with no discrepancies. It suggested only optional hardening, which is now in the Lean files:
  * `contam_in_grid`: off-grid cells are never contaminated, so `Threat` reading outside the grid is harmless.
  * `Optimal`, plus the single-statement theorems `PC2F.conj2_alpha` and `PCBox.conj3_alpha`
    (#optimal sets = the conjectured formula).
  * `conj3_exists` and `schroeder_pos`.

  Still not formalized in Lean: the bridges to conditions (i)/(ii) and to Algorithm 1. They are argued in SPEC_AUDIT.md.
* **Priority re-check** (2026-12-06, 14:00 PST):
  * arXiv full-text search ("power contamination"): only the source paper (v3).
  * Semantic Scholar: no citing papers.
  * trureturing.org conjecture index and the-omega-institute/trureturing issues: no entry.
  * X: no posts.
  * emergentmind still lists Conjecture 3 as open.

  No prior or parallel settlement was found. **(Superseded 2026-12-10: Varun-Dudipala/power-contamination-lean, 2026-11-19, was missed; see the top of this file.)**
