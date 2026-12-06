# Power contamination on grids: proofs of Conjectures 2 and 3 of Mehiri–Nadji

Source: E.-M. Mehiri, M. L. Nadji, *The Power Contamination Problem on Grids Revisited: Optimality, Combinatorics,
and Links to Integer Sequences*, arXiv:2509.12756v3 (9 Apr 2026), §5.1 Conjecture 2 and §5.3 Conjecture 3.
The concluding section names settling both conjectures as an open direction.

| Conjecture | Statement | Status here |
|---|---|---|
| 2 | α_{2,2k+1} = (k+1)(3k+2)2^{k-1} (= A084857(k+1)) | **Proved**: hand proof (PROOF.md §1) + exhaustive checks + AI review + **Lean 4, sorry-free** (lean/) |
| 3 | α_{2k+1,2k+1} = A006318(k) (large Schröder numbers) | **Proved**: hand proof (PROOF.md §2) + exhaustive checks + AI review; **Lean pending** |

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
  * Conjecture 3 is **not fully** formalized yet (Lean pending). Its status is hand proof + exhaustive checks + AI review.
  * Done for Conjecture 3: the counting ingredient (separable permutations ↔ large Schröder numbers) is in
    lean/Conj3_SeparableSchroeder.lean.
  * Also done for Conjecture 3: the general lower bound γ_c ≥ (n+m+2)/4 (stability lemma + box merging), in
    lean/GridLowerBound.lean.
  * Also done for Conjecture 3: minimum sets on odd squares are permutation configurations (`tight_square`), in
    the same file.
  * Also done for Conjecture 3: the "if" direction of Theorem B (a separable permutation configuration contaminates
    the odd square, `PCBox.thmB_if`, via the fill lemmas `fill_pl`/`fill_mi` and `sep_fill`), in
    `lean/Conj3_TheoremB_If.lean`.
  * Pending for Conjecture 3: the "only if" direction of Theorem B, and the final assembly.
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
