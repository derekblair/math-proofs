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
