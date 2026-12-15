# Power contamination on grids: proofs of Conjectures 2 and 3 of Mehiri–Nadji

Source: E.-M. Mehiri, M. L. Nadji, *The Power Contamination Problem on Grids Revisited: Optimality, Combinatorics,
and Links to Integer Sequences*, arXiv:2509.12756v3 (9 Apr 2026), §5.1 Conjecture 2 and §5.3 Conjecture 3.
The concluding section names settling both conjectures as an open direction.

| Conjecture | Statement | Status here |
|---|---|---|
| 2 | α_{2,2k+1} = (k+1)(3k+2)2^{k-1} (= A084857(k+1)) | **Proved**: hand proof (PROOF.md §1) + exhaustive checks + AI review + **Lean 4, sorry-free** (lean/) |
| 3 | α_{2k+1,2k+1} = A006318(k) (large Schröder numbers) | **Proved**: hand proof (PROOF.md §2) + exhaustive checks + AI review + **Lean 4, sorry-free** (lean/PowerContaminationOddSquare.lean) |

α_{n,m} is the number of minimum contaminating sets of the n×m grid under rules (a)–(h).

## Method
* **Conj. 2:** an exact characterisation of contaminating sets of G(2,m) (Theorem A: ends nonempty, no two adjacent
  empty columns, and a "seed": a full column or adjacent U/D singletons), then a two-case count.
* **Conj. 3:** a stability lemma (unions of boxes at pairwise Chebyshev distance ≥ 3 are closed) plus a box-merging
  procedure with weight t = height + width + 2. This gives γ_c(G(n,m)) ≥ (n+m+2)/4 and forces minimum sets on
  G(2k+1,2k+1) to be spaced-out permutation matrices. Such a set contaminates the grid iff the permutation is
  ⊕/⊖-separable (Theorem B). Separable permutations of length k+1 are counted by r_k (Shapiro–Stephens 1991; West 1995).
  This mirrors Shapiro–Stephens' classical bootstrap-percolation/Schröder correspondence.
* By-product: γ_c(G(n,m)) ≥ ⌈(n+m+2)/4⌉ for all grids.

## Verification
* **Lean:**
  * Conjecture 2 is fully formalized in Lean 4/Mathlib in lean/PowerContamination2xOdd.lean. It has no `sorry`
    and uses only the standard axioms; see lean/README.md.
  * The formal statement covers the rules (a)–(h) closure, Theorem A, the set↔word bijection and the count.
  * Conjecture 3 is fully formalized in lean/PowerContaminationOddSquare.lean (self-contained, no `sorry`, standard
    axioms only, same encoding of rules (a)–(h) as the Conjecture 2 file). Main results:
    * `PCBox.conj3_lower`: every contaminating set of G(2k+1,2k+1) has at least k+1 cells.
    * `PCBox.conj3_count`: `#{S ⊆ G(2k+1,2k+1) | |S| = k+1 ∧ S contaminating} = schroeder k` (OEIS A006318).
    * Ingredients: `SepPerm.card_SepF` (separable permutations ↔ large Schröder numbers), `PCBox.lower_bound`
      (γ_c ≥ (n+m+2)/4), `PCBox.tight_square` (minimum sets are spaced permutation configurations) and
      `PCBox.thmB` (such a configuration contaminates iff the permutation is separable).
  * The earlier piece files (Conj3_SeparableSchroeder.lean, GridLowerBound.lean, Conj3_TheoremB_If.lean) are kept as
    intermediate checkpoints; the full file subsumes them.
* **Exhaustive brute force over all subsets of size γ_c** (checks/pcc.c): 2×m for m = 3,…,13 and n×n for n = 3,5,7,9.
  All counts match both conjectures, and every minimum set on the odd squares has the permutation structure.
* **Permutation characterisation** (checks/pcperm.c): contaminating ⇔ avoids 2413/3142, checked for k ≤ 8
  (counts 1, 2, 6, 22, 90, 394, 1806, 8558, 41586 = r_0…r_8).
* **Independent adversarial review** (agy, Gemini 4 Neon xhigh): audit/AGY_REVIEW.md, verdict CORRECT. Its minor
  wording, indexing and citation gaps have been fixed in PROOF.md. It also ran independent checks
  (checks/agy_check_proof.py).

## Priority check (2026-12-06)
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

  No prior or parallel settlement was found.
