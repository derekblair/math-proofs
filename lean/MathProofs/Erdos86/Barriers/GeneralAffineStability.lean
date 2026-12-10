import MathProofs.Erdos86.Barriers.OutCliques
import MathProofs.Erdos86.Barriers.AffineVariance
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Arbitrary square-free affine seeds

PROOF.md's unnumbered theorem on square-free affine seeds without deletions, and its Theorem 6 on
arbitrary square-free affine seeds, proved against the `Statements.lean` propositions as stated
there. Let `S = S(a, b)` be any square-free affine seed with `k₀` identically empty directions, let
`G ⊆ Q_n` be square-free, and write `m = 2^{n-1}`, `R = |S \ G|` and `δ = R/(n m)`.

* `general_affine_noDeletions : Theorem5`: if `S ⊆ G`, then
  `ρ(G) ≤ 1/2 + k₀/(2n) + (4 log₂ n + 11)/n`.
* `general_affine_stability : Theorem6`: for every integer `K ≥ 1`,
  `ρ(G) ≤ 1/2 + (k₀+1)/(2n) − δ + √δ + (2K+1)/n + 4(1 + δ(n−1))/K`.
* `general_affine_particular : Theorem6_particular`:
  `ρ(G) ≤ 1/2 + k₀/(2n) − δ + 7√(δ + 1/n) + 4/n`.

The proofs follow PROOF.md.

* The diagonal of `a` does not enter the seed (`SquareFreeAffine.affineSeed_zeroDiag`), so `a` is
  replaced by its zero-diagonal version.
* Seed size: non-constant directions carry `m/2` seed edges each, the empty ones none, and there is
  at most one full direction. So `2 |S| + k₀ m ≤ (n + 1) m`
  (`BlockingSquares.two_mul_card_affineSeed_add_le`).
* Additions: none in a full direction, and at most `k₀ m` in the empty ones
  (`SquareFreeAffine.card_sdiff_le`). So `|G| + R ≤ |S| + k₀ m + A`, where `A` counts the
  additions in non-constant directions.
* Without deletions, `A ≤ (4t + 5) m` when `n ≤ 2^t` (`OutCliques.card_addedIn_le`). With
  `t = ⌊log₂ n⌋ + 1`: `ρ(G) ≤ 1/2 + k₀/(2n) + (4 log₂ n + 19/2)/n`, which implies the stated bound
  (`noDeletions_arith`).
* With deletions, `A = H + L` splits at `d_i = K` (`AffineVariance.card_addedIn_nonconst`), with
  `K H ≤ 4 n m + 4 (n − 1) R` (`AffineVariance.card_high_mul_le`) and
  `L^2 ≤ m (n R + (2K + 1) L)` (`AffineVariance.card_low_sq_le`). The quadratic gives
  `L/(n m) ≤ (2K + 1)/n + √δ` (`le_add_sqrt_of_sq_le`); the rest is `stability_arith`.
* The particular bound takes `K = ⌈n σ⌉` with `σ = √(δ + 1/n)`; this is PROOF.md's
  `K = ⌈√(n + δn²)⌉`, since `n σ = √(n + δn²)` (`particular_arith`).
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

/-- If `λ² ≤ c λ + δ` with `c, δ ≥ 0`, then `λ ≤ c + √δ`. -/
theorem le_add_sqrt_of_sq_le {lam c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (h : lam ^ 2 ≤ c * lam + δ) : lam ≤ c + Real.sqrt δ := by
  have hs := Real.sq_sqrt hδ
  have hs0 := Real.sqrt_nonneg δ
  by_contra hlt
  have hlt' : c + Real.sqrt δ < lam := not_le.mp hlt
  have hlam : 0 < lam := by linarith
  nlinarith [mul_pos (sub_pos.2 hlt') (add_pos_of_pos_of_nonneg hlam hs0), mul_nonneg hc hs0]

/-- The real-number arithmetic of the bound with deletions. -/
theorem stability_arith (N m z g s r h l K : ℝ) (hN : 0 < N) (hm : 0 < m) (hK : 0 < K)
    (hr : 0 ≤ r) (hg : g + r ≤ s + z * m + h + l)
    (hs : 2 * s + z * m ≤ (N + 1) * m) (hh : K * h ≤ 4 * N * m + 4 * ((N - 1) * r))
    (hlsq : l ^ 2 ≤ m * (N * r + (2 * K + 1) * l)) :
    g / (N * m) ≤ 1 / 2 + (z + 1) / (2 * N) - r / (N * m) + Real.sqrt (r / (N * m)) +
      (2 * K + 1) / N + 4 * (1 + r / (N * m) * (N - 1)) / K := by
  have hNm : 0 < N * m := mul_pos hN hm
  have hlam : l / (N * m) ≤ (2 * K + 1) / N + Real.sqrt (r / (N * m)) := by
    refine le_add_sqrt_of_sq_le (div_nonneg (by linarith) hN.le) (div_nonneg hr hNm.le) ?_
    have e : (2 * K + 1) / N * (l / (N * m)) + r / (N * m) - (l / (N * m)) ^ 2 =
        (m * (N * r + (2 * K + 1) * l) - l ^ 2) / (N * m) ^ 2 := by
      field_simp
      ring
    have h0 : 0 ≤ (m * (N * r + (2 * K + 1) * l) - l ^ 2) / (N * m) ^ 2 :=
      div_nonneg (sub_nonneg.2 hlsq) (sq_nonneg _)
    linarith
  have hhigh : h / (N * m) ≤ 4 * (1 + r / (N * m) * (N - 1)) / K := by
    rw [div_le_div_iff₀ hNm hK]
    have e : 4 * (1 + r / (N * m) * (N - 1)) * (N * m) = 4 * N * m + 4 * ((N - 1) * r) := by
      field_simp
    rw [e]
    linarith
  have hmain : g / (N * m) ≤ (N + 1) / (2 * N) + z / (2 * N) + h / (N * m) + l / (N * m) -
      r / (N * m) := by
    rw [div_le_iff₀ hNm]
    have e : ((N + 1) / (2 * N) + z / (2 * N) + h / (N * m) + l / (N * m) - r / (N * m)) *
        (N * m) = (N + 1) * m / 2 + z * m / 2 + h + l - r := by
      field_simp
    rw [e]
    linarith
  have e2 : (N + 1) / (2 * N) + z / (2 * N) = 1 / 2 + (z + 1) / (2 * N) := by
    field_simp
    ring
  linarith

/-- The real-number arithmetic of the particular bound: for `σ = √(δ + 1/N)` and an integer `K`
with `N σ ≤ K < N σ + 1`, Theorem 6's bound is at most
`1/2 + z/(2N) − δ + 7 σ + 4/N`. -/
theorem particular_arith (N z δ : ℝ) (K : ℕ) (hN : 0 < N) (hδ : 0 ≤ δ)
    (hqK : N * Real.sqrt (δ + 1 / N) ≤ K) (hKq : (K : ℝ) < N * Real.sqrt (δ + 1 / N) + 1) :
    1 / 2 + (z + 1) / (2 * N) - δ + Real.sqrt δ + (2 * K + 1) / N + 4 * (1 + δ * (N - 1)) / K ≤
      1 / 2 + z / (2 * N) - δ + 7 * Real.sqrt (δ + 1 / N) + 4 / N := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Real.sqrt (δ + 1 / N) := ⟨_, rfl⟩
  rw [← hσ] at hqK hKq ⊢
  have ht : 0 < 1 / N := one_div_pos.2 hN
  have hpos : 0 < δ + 1 / N := by linarith
  have hσ0 : 0 ≤ σ := hσ ▸ Real.sqrt_nonneg _
  have hσsq : σ ^ 2 = δ + 1 / N := hσ ▸ Real.sq_sqrt hpos.le
  have hKpos : (0 : ℝ) < K := (mul_pos hN (hσ ▸ Real.sqrt_pos.2 hpos)).trans_le hqK
  have h1 : Real.sqrt δ ≤ σ := hσ ▸ Real.sqrt_le_sqrt (by linarith)
  have h2 : (2 * (K : ℝ) + 1) / N ≤ 2 * σ + 3 * (1 / N) := by
    rw [div_le_iff₀ hN]
    have e : (2 * σ + 3 * (1 / N)) * N = 2 * (N * σ) + 3 := by
      rw [add_mul, mul_assoc 3, one_div_mul_cancel hN.ne']
      ring
    rw [e]
    linarith
  have h3 : 4 * (1 + δ * (N - 1)) / K ≤ 4 * σ := by
    rw [div_le_iff₀ hKpos]
    have hnσ : N * σ ^ 2 = N * δ + 1 := by rw [hσsq, mul_add, mul_one_div_cancel hN.ne']
    nlinarith [mul_le_mul_of_nonneg_left hqK hσ0]
  have e1 : (z + 1) / (2 * N) = z / (2 * N) + 1 / 2 * (1 / N) := by ring
  have e2 : 4 / N = 4 * (1 / N) := by ring
  rw [e1, e2]
  linarith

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

open GeneralAffineStability BlockingSquares CompleteBlocks SquareFreeAffine AffineVariance in
/-- **PROOF.md, Theorem 6**, first bound. For every square-free affine seed `S = S(a, b)` with `k₀`
identically empty directions, every square-free `G ⊆ Q_n` and every integer `K ≥ 1`,
`ρ(G) ≤ 1/2 + (k₀+1)/(2n) − δ + √δ + (2K+1)/n + 4(1 + δ(n−1))/K`. -/
theorem general_affine_stability : Theorem6 := by
  intro n a b G hn hsfS hG hsf K hK
  rw [← affineSeed_zeroDiag a b] at hsfS ⊢
  have hdiag : ∀ k, zeroDiag a k k = 0 := zeroDiag_self a
  rw [emptyDirections_affineSeed hdiag b]
  set a' := zeroDiag a with ha'
  have hseed := two_mul_card_affineSeed_add_le hdiag b (card_full_le_one hsfS)
  have hsd := card_sdiff_le (a := a') (b := b) hG
  rw [card_addedIn_nonconst K] at hsd
  have hhigh := card_high_mul_le hn hdiag hsfS hG hsf K
  have hlow := card_low_sq_le hn hdiag hsfS hG hsf K
  set S := affineSeed a' b with hS
  set Z := univ.filter fun i => outNbrs a' i = ∅ ∧ b i = 0 with hZ
  set H := addedIn a' b (highDirs a' K) G with hH
  set L := addedIn a' b (lowDirs a' K) G with hL
  have hcard : G.card + (S \ G).card = S.card + (G \ S).card := by
    rw [add_comm, card_sdiff_add_card, union_comm, ← card_sdiff_add_card, add_comm]
  have hm : (0 : ℝ) < 2 ^ (n - 1) := by positivity
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hg : (G.card : ℝ) + ((S \ G).card : ℝ) ≤
      (S.card : ℝ) + (Z.card : ℝ) * 2 ^ (n - 1) + (H.card : ℝ) + (L.card : ℝ) := by
    exact_mod_cast (by omega :
      G.card + (S \ G).card ≤ S.card + Z.card * 2 ^ (n - 1) + H.card + L.card)
  have hs : 2 * (S.card : ℝ) + (Z.card : ℝ) * 2 ^ (n - 1) ≤ ((n : ℝ) + 1) * 2 ^ (n - 1) := by
    exact_mod_cast hseed
  have hh : (K : ℝ) * (H.card : ℝ) ≤
      4 * n * 2 ^ (n - 1) + 4 * (((n : ℝ) - 1) * ((S \ G).card : ℝ)) := by
    have h' := (Nat.cast_le (α := ℝ)).2 hhigh
    push_cast [Nat.cast_pred hn] at h'
    linarith
  have hl : (L.card : ℝ) ^ 2 ≤
      2 ^ (n - 1) * ((n : ℝ) * ((S \ G).card : ℝ) + (2 * (K : ℝ) + 1) * (L.card : ℝ)) := by
    exact_mod_cast hlow
  exact stability_arith (n : ℝ) (2 ^ (n - 1)) _ _ _ _ _ _ (K : ℝ) hN hm hKr (Nat.cast_nonneg _)
    hg hs hh hl

open GeneralAffineStability in
/-- **PROOF.md, Theorem 6**, second bound. For every square-free affine seed `S = S(a, b)` with
`k₀` identically empty directions and every square-free `G ⊆ Q_n`,
`ρ(G) ≤ 1/2 + k₀/(2n) − δ + 7√(δ + 1/n) + 4/n`: Theorem 6 with `K = ⌈√(n + δn²)⌉`. -/
theorem general_affine_particular : Theorem6_particular := by
  intro n a b G hn hsfS hG hsf
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hδ : 0 ≤ deletionFraction (affineSeed a b) G :=
    div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hq : 0 < (n : ℝ) * Real.sqrt (deletionFraction (affineSeed a b) G + 1 / n) :=
    mul_pos hN (Real.sqrt_pos.2 (by have := one_div_pos.2 hN; linarith))
  exact (general_affine_stability n a b G hn hsfS hG hsf _ (Nat.ceil_pos.2 hq)).trans
    (particular_arith _ _ _ _ hN hδ (Nat.le_ceil _) (Nat.ceil_lt_add_one hq.le))

end MathProofs.Erdos86.Barriers
