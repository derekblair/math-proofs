import MathProofs.Erdos86.Barriers.OutCliques
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Arbitrary square-free affine seeds

`general_affine_noDeletions : Theorem5` proves PROOF.md's unnumbered theorem on square-free affine
seeds without deletions, against the `Statements.lean` proposition as stated there. Let
`S = S(a, b)` be any square-free affine seed, with `k₀` identically empty directions, and let
`G ⊇ S` be a square-free subgraph of `Q_n`. Then
`ρ(G) ≤ 1/2 + k₀/(2n) + (4 log₂ n + 11)/n`.

The proof follows PROOF.md. Write `m = 2^{n-1}`.

* The diagonal of `a` does not enter the seed (`SquareFreeAffine.affineSeed_zeroDiag`), so `a` is
  replaced by its zero-diagonal version.
* Seed size: non-constant directions carry `m/2` seed edges each, the empty ones none, and there is
  at most one full direction. So `2 |S| + k₀ m ≤ (n + 1) m`
  (`BlockingSquares.two_mul_card_affineSeed_add_le`).
* Additions: none in a full direction, at most `k₀ m` in the empty ones
  (`SquareFreeAffine.card_sdiff_le`), and at most `(4t + 5) m` in the non-constant ones when
  `n ≤ 2^t` (`OutCliques.card_addedIn_le`). With `t = ⌊log₂ n⌋ + 1`:
  `ρ(G) ≤ 1/2 + k₀/(2n) + (4 log₂ n + 19/2)/n`, which implies the stated bound
  (`noDeletions_arith`).
-/

namespace MathProofs.Erdos86.Barriers

open Finset

namespace GeneralAffineStability

open BlockingSquares SquareFreeAffine OutCliques

/-- `⌊log₂ n⌋ ≤ log₂ n` for a natural number `n ≥ 1`. -/
theorem natLog_le_logb {n : ℕ} (hn : 0 < n) : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by
  have h := Real.natFloor_logb_natCast 2 n
  simp only [Nat.cast_ofNat] at h
  rw [← h]
  exact Nat.floor_le (Real.logb_nonneg (by norm_num) (by exact_mod_cast hn))

/-- The real-number arithmetic of the bound without deletions. -/
theorem noDeletions_arith (N m z g s A t L : ℝ) (hN : 0 < N) (hm : 0 < m)
    (hg : g ≤ s + z * m + A) (hs : 2 * s + z * m ≤ (N + 1) * m) (hA : A ≤ (4 * t + 5) * m)
    (ht : t ≤ L + 1) : g / (N * m) ≤ 1 / 2 + z / (2 * N) + (4 * L + 11) / N := by
  rw [div_le_iff₀ (mul_pos hN hm)]
  have hexp : (1 / 2 + z / (2 * N) + (4 * L + 11) / N) * (N * m) =
      N * m / 2 + z * m / 2 + (4 * L + 11) * m := by
    field_simp
  rw [hexp]
  nlinarith [mul_le_mul_of_nonneg_right ht hm.le]

end GeneralAffineStability

open GeneralAffineStability BlockingSquares CompleteBlocks SquareFreeAffine OutCliques in
/-- **PROOF.md, the unnumbered theorem on square-free affine seeds without deletions.** For every
square-free affine seed `S = S(a, b)` with `k₀` identically empty directions and every
square-free `G` with `S ⊆ G ⊆ Q_n`, `ρ(G) ≤ 1/2 + k₀/(2n) + (4 log₂ n + 11)/n`. -/
theorem general_affine_noDeletions : Theorem5 := by
  intro n a b G hn hsfS hSG hG hsf
  rw [← affineSeed_zeroDiag a b] at hsfS hSG ⊢
  have hdiag : ∀ k, zeroDiag a k k = 0 := zeroDiag_self a
  rw [emptyDirections_affineSeed hdiag b]
  set a' := zeroDiag a with ha'
  set S := affineSeed a' b with hS
  set Z := univ.filter fun i => outNbrs a' i = ∅ ∧ b i = 0 with hZ
  set A := addedIn a' b (nonconstDirs a') G with hA
  have hseed := two_mul_card_affineSeed_add_le hdiag b (card_full_le_one hsfS)
  have hsd : (G \ S).card ≤ A.card + Z.card * 2 ^ (n - 1) := card_sdiff_le hG
  have ht : n ≤ 2 ^ (Nat.log 2 n + 1) := (Nat.lt_pow_succ_log_self (by norm_num) n).le
  have hAt := card_addedIn_le hn hdiag hsfS hSG hG hsf ht
  have hcard : G.card = S.card + (G \ S).card := by
    rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_of_subset hSG]
  have hm : (0 : ℝ) < 2 ^ (n - 1) := by positivity
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hg : (G.card : ℝ) ≤ (S.card : ℝ) + (Z.card : ℝ) * 2 ^ (n - 1) + (A.card : ℝ) := by
    exact_mod_cast (by omega : G.card ≤ S.card + Z.card * 2 ^ (n - 1) + A.card)
  have hs : 2 * (S.card : ℝ) + (Z.card : ℝ) * 2 ^ (n - 1) ≤ ((n : ℝ) + 1) * 2 ^ (n - 1) := by
    exact_mod_cast hseed
  have hA' : (A.card : ℝ) ≤ (4 * ((Nat.log 2 n : ℝ) + 1) + 5) * 2 ^ (n - 1) := by
    exact_mod_cast hAt
  have ht' : (Nat.log 2 n : ℝ) + 1 ≤ Real.logb 2 n + 1 := by
    linarith [natLog_le_logb hn]
  exact noDeletions_arith (n : ℝ) (2 ^ (n - 1)) _ _ _ _ _ _ hN hm hg hs hA' ht'

end MathProofs.Erdos86.Barriers
