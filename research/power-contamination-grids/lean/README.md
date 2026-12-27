> **Credit and status (corrected 2026-12-11).** These files are an **independent formal rediscovery**, not new results,
> and carry no priority claim. Both conjectures were formalized earlier by Varun Dudipala,
> [Varun-Dudipala/power-contamination-lean](https://github.com/Varun-Dudipala/power-contamination-lean), initial commit [`d963d1ee0d16c4ad3b8424c7bf707432f9af7b2f`](https://github.com/Varun-Dudipala/power-contamination-lean/commit/d963d1ee0d16c4ad3b8424c7bf707432f9af7b2f) (2026-11-19). We have not compiled
> that repository or audited its axioms, so we do not call it sorry-free. Correspondences, from reading its source at `d963d1ee`:
> * our `PCBox.conj3_count` at k = 0 ↔ `alpha_odd_square'` (all k) in `PowerContamination/Square.lean`;
> * our `PCBox.tight_square` + `PCBox.thmB` (separable-permutation route) ↔ `isMinPercolating_square_iff` in `PowerContamination/Square.lean`;
> * our `SepPerm.card_SepF` ↔ `card_sepSet` (all k) in `PowerContamination/SchroderCount.lean`.
>
> Other earlier work (added 2026-12-26): Shivam Patel posted an informal, unverified complete-proof claim for
> Conjecture 2 on MathDB ([mathdb.com/p/370389](https://mathdb.com/p/370389)) on 2026-08-20. Zixuan He posted preprints
> proving Conjecture 2 (Zenodo [10.5281/zenodo.24766860](https://doi.org/10.5281/zenodo.24766860), 2026-12-02) and
> Conjecture 3 (Zenodo [10.5281/zenodo.24807330](https://doi.org/10.5281/zenodo.24807330), 2026-12-03). All three predate
> our #311 PR. Formal (Lean) priority stays with Dudipala (`d963d1ee`, 2026-11-19). Both Zenodo records were later removed by Zenodo (tombstones dated 2026-12-18, reason "spam"); the DOIs and titles above are confirmed by those tombstones.
>
> `PCBox.lower_bound` (γ_c ≥ ⌈(n+m+2)/4⌉) is an immediate corollary of Mehiri–Nadji Prop. 4 (arXiv:2509.12756v3 §4.2).
> All of this is AI-produced and AI-verified, not peer reviewed.

# Lean 4 formalization of Conjecture 2 (2 × (2k+1) grids)

`PowerContamination2xOdd.lean` is a single self-contained file (imports only `Mathlib`). It has no `sorry`, and it uses
only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The `#print axioms` lines at the end of the
file confirm this.

Checked with Lean `v4.33.1` and Mathlib `0df444a360`, with `lake env lean -j1 PowerContamination2xOdd.lean`.
It takes about 26 s and peaks at about 640 MiB.

## Statements proved
* `PC2F.conj2_lower k S` : `Contaminating S → k + 2 ≤ S.card` for every `S : Finset (Fin 2 × Fin (2*k+1))`.
* `PC2F.conj2_exists k (hk : 1 ≤ k)` : some contaminating `S` has `S.card = k + 2`.
* `PC2F.conj2_count k (hk : 1 ≤ k)` :
  `#{S | S.card = k + 2 ∧ Contaminating S} = (k+1)*(3*k+2)*2^(k-1)`.

Together these give γ_c(G(2,2k+1)) = k+2 and α_{2,2k+1} = (k+1)(3k+2)2^{k-1}, which is Conjecture 2.

## Definitions to audit
* `PC2G.Threat C i j`: the eight rules (a)–(h) of the paper (Fig. 2). Row `i`, column `j`, 0-indexed.
  * (a) `(i-1,j-1),(i+1,j+1)`
  * (b) `(i+1,j-1),(i-1,j+1)`
  * (c) `(i-1,j),(i+1,j)`
  * (d) `(i,j-1),(i,j+1)`
  * (e) `(i,j-1),(i-1,j)`
  * (f) `(i,j-1),(i+1,j)`
  * (g) `(i+1,j),(i,j+1)`
  * (h) `(i-1,j),(i,j+1)`
* `PC2G.Contam S i j`: `(i,j)` lies in every set that contains `S` and is closed under the rules inside the grid.
  This is the least fixed point, i.e. the final state of the paper's Algorithm 1. Off-grid cells are never
  contaminated, so the paper's boundary guards are automatic.
* `PC2G.Contaminating S`: every cell of the grid is in `Contam S`.

## Proof outline (as in PROOF.md §1)
* `PC2G.thmA`: this is Theorem A. `S` is contaminating iff all three hold:
  * both end columns are nonempty;
  * no two adjacent columns are empty;
  * there is a seed: a full column, or two adjacent singletons in different rows.
  * Necessity is proved with explicit closed supersets. Sufficiency is proved by spreading a full column left and
    right.
* `PC2F.colEquiv`: sets correspond bijectively to column words over `{0,U,D,F}`. `PC2F.card_colw` shows that
  `|S|` equals the word weight.
* `PC2.cnt_main` / `PC2.cnt_small`: word counting by a transfer recursion that prepends column pairs, with
  closed forms proved by induction.

# Conjecture 3: full formalization

`PowerContaminationOddSquare.lean` is self-contained, has no `sorry`, and uses only the standard axioms
(propext, Classical.choice, Quot.sound). It proves Conjecture 3:
* `PCBox.conj3_lower k S : Contaminating S → k + 1 ≤ S.card` on G(2k+1,2k+1).
* `PCBox.conj3_count k : #{S | S.card = k+1 ∧ Contaminating S} = SepPerm.schroeder k`.
* Theorem B (`PCBox.thmB`), "only if" direction: run box merging with the invariant that every box is the doubled
  bounding box of an interval block of the permutation whose pattern is separable, with blocks pairwise disjoint in
  rows and columns. Two close blocks must be adjacent in both rows and columns, so their union is a ⊕ or ⊖ sum. If the
  configuration contaminates, the final (closed, by the stability lemma) union must be one block covering the grid.
* The assembly is a bijection between separable permutations of length k+1 and minimum contaminating sets
  (`cfg`, using `tight_square` for surjectivity).
* Build: Lean v4.33.1, Mathlib 0df444a360; about 25 s, peak memory about 840 MiB.

The sections below describe the earlier piece files, which are kept as checkpoints.

## Pieces

`Conj3_SeparableSchroeder.lean` is self-contained, has no `sorry`, and uses only the standard axioms. It formalizes the
counting ingredient of Conjecture 3: separable permutations are counted by the large Schröder numbers.

* Separable permutations are lists over ℕ generated from `[0]` by the direct sum `⊕` (`pl`) and the skew sum `⊖`
  (`mi`). This is the inductive predicate `IsSep`.
* `SepPerm.card_SepF n` : `#{L | IsSep L ∧ L.length = n+1} = schroeder n`.
  * `schroeder` is defined by the standard recurrence of OEIS A006318.
  * `schroeder_values` checks r_1..r_4 = 2, 6, 22, 90.
* The proof uses a canonical first-block decomposition: the shortest prefix that uses exactly the smallest values. It
  also uses closure of separability under that split (`split_sep`) and the complement involution
  ⊕ ↔ ⊖ (`comp`).

`GridLowerBound.lean` is self-contained, has no `sorry`, and uses only the standard axioms. It proves the general
bound `PCBox.lower_bound` : every contaminating `S` of the `n × m` grid satisfies `n + m + 2 ≤ 4·|S|`, i.e.
γ_c(G(n,m)) ≥ ⌈(n+m+2)/4⌉ (an immediate corollary of Mehiri–Nadji Prop. 4; not new). The rules are encoded the
same way as in the Conjecture 2 file.
* The stability lemma `PCBox.stable`: a union of boxes at pairwise Chebyshev distance ≥ 3 is closed under (a)–(h).
* The box-merging argument `PCBox.exists_sep`: merging uses weight height+width+2, which never increases.
* For the odd square G(2k+1,2k+1) this gives the lower bound k+1 used in Conjecture 3.
* `PCBox.tight_square` (tightness): if `S` contaminates G(2k+1,2k+1) and `|S| = k+1`, then every point of `S` has
  even coordinates and no two points share a row or a column. So `S = {(2π(j), 2j)}` for a permutation π.
  * The proof reruns the merging with point sets attached to boxes. Equality forces every merge to be tight
    (diagonal, exactly one empty row and one empty column between the boxes).

`Conj3_TheoremB_If.lean` (self-contained; includes the separable-permutation definitions and the grid rules):
* `PCBox.fill_pl` / `PCBox.fill_mi`: if two full boxes sit diagonally (⊕ or ⊖ position) with exactly one empty row
  and one empty column between them, the closure fills their whole bounding box.
* `PCBox.sep_fill`: by induction on separability, the closure of `{(r0+2·L[t], c0+2t)}` contains the full box.
* `PCBox.thmB_if`: if `L` is a separable permutation of length k+1 and `S ⊇ {(2·L[t], 2t)}`, then `S` contaminates
  G(2k+1,2k+1). Axioms: propext, choice, Quot.sound (no sorry). Peak memory about 610 MiB.

(The "only if" direction and the final count are in `PowerContaminationOddSquare.lean`, above.)
