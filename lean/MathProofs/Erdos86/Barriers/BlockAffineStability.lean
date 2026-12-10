import MathProofs.Erdos86.Barriers.BlockAffine
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# PROOF.md Theorem 4: block-affine seeds

`block_affine_noDeletions : Theorem4_noDeletions`, `block_affine_explicit : Theorem4_explicit` and
`block_affine_rate : Theorem4_rate` prove the `Statements.lean` propositions as stated there. Let
`S` be a block-affine seed and `G ⊆ Q_n` square-free; write `m = 2^{n-1}`, `R = |S \ G|` and
`δ = R/(nm)`. The counting is in `BlockAffine`.

* No deletions: `|G| = |S| + |G \ S| ≤ (n + 1) m/2 + 8 m`, so `ρ(G) ≤ 1/2 + 17/(2n)`, which is at
  most `1/2 + 11/n`.
* Explicit bound, for every integer `K ≥ 1`: the additions in large blocks number at most
  `L m + U` with `L K ≤ n` and `U² ≤ n m R`; the easy additions in small blocks at most `32 K m`;
  the hard additions `H` in small blocks satisfy `|H|² ≤ 32 K m n R`. With `|G| = |S| − R + |G \ S|`
  and `2 |S| ≤ (n + 1) m` this gives
  `ρ(G) ≤ 1/2 − δ + (32 K + 1/2)/n + 1/K + √δ + √(32 K δ)` (`explicit_arith`), which implies the
  stated bound with `66 K` in place of `32 K`.
* Rate: with `p = δ^{1/3}`, `q = n^{-1/2}` and `K = ⌊1 / max(p, q)⌋ ≥ 1`, the explicit bound gives
  `ρ(G) ≤ 1/2 + 9 p + 68.5 q ≤ 1/2 + 70 (δ^{1/3} + n^{-1/2})` (`rate_arith`), so the universal
  constant `70` works.
-/

namespace MathProofs.Erdos86.Barriers

open Finset

namespace BlockAffineStability

open TournamentCounting BlockingSquares CompleteBlocks BlockAffine

/-- The real-number arithmetic of the explicit bound. -/
theorem explicit_arith (N m K g s r al l U e h : ℝ) (hN : 0 < N) (hm : 0 < m) (hK : 1 ≤ K)
    (hgs : g + r = s + al + e + h) (hs : 2 * s ≤ (N + 1) * m) (hal : al ≤ l * m + U)
    (hl : l * K ≤ N) (hU : U ^ 2 ≤ N * (m * r)) (he : e ≤ 32 * K * m)
    (hh : h ^ 2 ≤ K * m * (32 * (N * r))) :
    g / (N * m) ≤ 1 / 2 - r / (N * m) + (66 * K + 1 / 2) / N + 1 / K +
      Real.sqrt (r / (N * m)) + Real.sqrt (32 * K * (r / (N * m))) := by
  have hD : 0 < N * m := mul_pos hN hm
  have hKpos : 0 < K := by linarith
  have hUs : U / (N * m) ≤ Real.sqrt (r / (N * m)) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, div_le_iff₀ (by positivity)]
    calc U ^ 2 ≤ N * (m * r) := hU
      _ = r / (N * m) * (N * m) ^ 2 := by field_simp
  have hhs : h / (N * m) ≤ Real.sqrt (32 * K * (r / (N * m))) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, div_le_iff₀ (by positivity)]
    calc h ^ 2 ≤ K * m * (32 * (N * r)) := hh
      _ = 32 * K * (r / (N * m)) * (N * m) ^ 2 := by field_simp
  have hlK : l / N ≤ 1 / K := by
    rw [div_le_div_iff₀ hN hKpos]
    linarith
  have hKm : 0 ≤ K * m := mul_nonneg hKpos.le hm.le
  have key : g / (N * m) ≤ 1 / 2 - r / (N * m) + (66 * K + 1 / 2) / N + l / N +
      U / (N * m) + h / (N * m) := by
    rw [div_le_iff₀ hD]
    have hexp : (1 / 2 - r / (N * m) + (66 * K + 1 / 2) / N + l / N + U / (N * m) +
        h / (N * m)) * (N * m) = N * m / 2 - r + (66 * K + 1 / 2) * m + l * m + U + h := by
      field_simp
    rw [hexp]
    nlinarith
  linarith

/-- The real-number arithmetic of the rate: with `p³ = δ`, `q² n = 1` and `K = ⌊1/max(p, q)⌋`,
the explicit bound gives `ρ ≤ 1/2 + 70 (p + q)`. -/
theorem rate_arith (n K p q δ ρ : ℝ) (hn : 0 < n) (hK : 1 ≤ K) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hpδ : p ^ 3 = δ) (hq0 : 0 < q) (hq1 : q ≤ 1) (hqn : q ^ 2 * n = 1)
    (hKt : K * max p q ≤ 1) (hKt' : 1 < (K + 1) * max p q)
    (hρ : ρ ≤ 1 / 2 - δ + (66 * K + 1 / 2) / n + 1 / K + Real.sqrt δ +
      Real.sqrt (32 * K * δ)) :
    ρ ≤ 1 / 2 + 70 * (p + q) := by
  have hpt : p ≤ max p q := le_max_left p q
  have hqt : q ≤ max p q := le_max_right p q
  have ht0 : 0 < max p q := lt_of_lt_of_le hq0 hqt
  have hK0 : 0 ≤ K := by linarith
  have hKq : K * q ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hqt hK0) hKt
  have hKp : K * p ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hpt hK0) hKt
  have hninv : 1 / n = q ^ 2 := by
    rw [div_eq_iff hn.ne']
    linarith
  have h1 : (66 * K + 1 / 2) / n ≤ 66 * q + q / 2 := by
    rw [div_eq_mul_one_div, hninv]
    have hKqq : K * q * q ≤ 1 * q := mul_le_mul_of_nonneg_right hKq hq0.le
    have hqq : q * q ≤ 1 * q := mul_le_mul_of_nonneg_right hq1 hq0.le
    nlinarith
  have h2 : 1 / K ≤ 2 * p + 2 * q := by
    rw [div_le_iff₀ (by linarith)]
    have hmax : max p q ≤ p + q := max_le (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hmax hK0, mul_nonneg (sub_nonneg.2 hK) ht0.le]
  have hδ0 : 0 ≤ δ := by
    rw [← hpδ]
    positivity
  have h3 : Real.sqrt δ ≤ p := by
    rw [← hpδ]
    calc Real.sqrt (p ^ 3) ≤ Real.sqrt (p ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (sq_nonneg p) (sub_nonneg.2 hp1)])
      _ = p := Real.sqrt_sq hp0
  have h4 : Real.sqrt (32 * K * δ) ≤ 6 * p := by
    rw [← hpδ]
    calc Real.sqrt (32 * K * p ^ 3) ≤ Real.sqrt ((6 * p) ^ 2) := by
          apply Real.sqrt_le_sqrt
          nlinarith [mul_le_mul_of_nonneg_right hKp (sq_nonneg p), sq_nonneg p]
      _ = 6 * p := Real.sqrt_sq (by linarith)
  linarith

/-- `δ ≤ 1` for a seed inside the cube. -/
theorem deletionFraction_le_one {n : ℕ} (hn : 0 < n) {S G : Finset (Fin n × Finset (Fin n))}
    (hS : S ⊆ cubeEdges n) : deletionFraction S G ≤ 1 := by
  unfold deletionFraction
  have hD : (0 : ℝ) < n * 2 ^ (n - 1) := mul_pos (by exact_mod_cast hn) (by positivity)
  rw [div_le_one hD]
  have h := card_le_card (sdiff_subset.trans hS : S \ G ⊆ cubeEdges n)
  rw [card_cubeEdges] at h
  exact_mod_cast h

end BlockAffineStability

open BlockAffineStability TournamentCounting BlockingSquares CompleteBlocks BlockAffine

/-- **PROOF.md, Theorem 4, no deletions.** Every square-free supergraph of a block-affine seed
has density at most `1/2 + 11/n`. -/
theorem block_affine_noDeletions : Theorem4_noDeletions := by
  intro n S G hn hS hSG hG hsf
  obtain ⟨B, blk, T, b, hsurj, hT, rfl⟩ := hS
  have hadd := card_added_le_of_subset hn hsurj hT hSG hG hsf
  have hseed := two_mul_card_affineSeed_le (blockAffineMatrix_self (blk := blk) (T := T))
    (card_zeroRows_le_one hT) b
  have hGS := card_sdiff_add_card_eq_card hSG
  have h2n : (2 : ℕ) ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hN : 2 * G.card ≤ (n + 17) * 2 ^ (n - 1) := by
    calc 2 * G.card = 2 * (affineSeed (blockAffineMatrix blk T) b).card +
          2 * (G \ affineSeed (blockAffineMatrix blk T) b).card := by rw [← hGS]; ring
      _ ≤ (n + 1) * 2 ^ (n - 1) + 2 * (4 * 2 ^ n) :=
          Nat.add_le_add hseed (Nat.mul_le_mul_left _ hadd)
      _ = (n + 17) * 2 ^ (n - 1) := by rw [h2n]; ring
  have hm : (0 : ℝ) < 2 ^ (n - 1) := by positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hNR : 2 * (G.card : ℝ) ≤ ((n : ℝ) + 17) * 2 ^ (n - 1) := by exact_mod_cast hN
  unfold density
  rw [div_le_iff₀ (mul_pos hnR hm)]
  have hexp : (1 / 2 + 11 / (n : ℝ)) * ((n : ℝ) * 2 ^ (n - 1)) =
      (n : ℝ) * 2 ^ (n - 1) / 2 + 11 * 2 ^ (n - 1) := by
    field_simp
  rw [hexp]
  nlinarith

/-- **PROOF.md, Theorem 4, explicit bound.** For every integer `K ≥ 1`,
`ρ(G) ≤ 1/2 − δ + (66 K + 1/2)/n + 1/K + √δ + √(32 K δ)`. -/
theorem block_affine_explicit : Theorem4_explicit := by
  intro n S G hn hS hG hsf K hK
  obtain ⟨B, blk, T, b, hsurj, hT, rfl⟩ := hS
  have hrep : ∀ β, blk (Function.surjInv hsurj β) = β := Function.surjInv_eq hsurj
  have hC := isBlockerSystem_repBlockers hT hrep
  have hCcard : ∀ i, (repBlockers blk T (Function.surjInv hsurj) i).card =
      (outNbrs T (blk i)).card := card_repBlockers hrep
  obtain ⟨U, hAL, hU⟩ :=
    exists_card_large_le (blk := blk) (b := b) hn (isCompleteOn_block (T := T)) K hG hsf
  have hLK := card_largeBlocks_mul_le (blk := blk) K
  have hES := card_smallEasy_le hn hT hC (inducesTournament_repBlockers hT hrep) hCcard K b
  have hHS := card_smallHard_sq_le (b := b) hT hC hCcard K hG hsf
  have hseed := two_mul_card_affineSeed_le (blockAffineMatrix_self (blk := blk) (T := T))
    (card_zeroRows_le_one hT) b
  have h1 := card_inter_add_card_sdiff G (affineSeed (blockAffineMatrix blk T) b)
  have h2 := card_inter_add_card_sdiff (affineSeed (blockAffineMatrix blk T) b) G
  rw [inter_comm] at h1
  have hsplit1 := card_filter_add_card_filter_not
    (s := G \ affineSeed (blockAffineMatrix blk T) b) (fun e => blk e.1 ∈ largeBlocks blk K)
  have hsplit2 := card_filter_add_card_filter_not
    (s := (G \ affineSeed (blockAffineMatrix blk T) b).filter
      fun e => blk e.1 ∉ largeBlocks blk K)
    (IsEasy (blockAffineMatrix blk T) b (repBlockers blk T (Function.surjInv hsurj)))
  rw [filter_filter, filter_filter] at hsplit2
  have hES' : ((G \ affineSeed (blockAffineMatrix blk T) b).filter fun e =>
      blk e.1 ∉ largeBlocks blk K ∧
        IsEasy (blockAffineMatrix blk T) b (repBlockers blk T (Function.surjInv hsurj)) e).card ≤
      16 * K * 2 ^ n :=
    (card_le_card (filter_subset_filter _ (sdiff_subset.trans hG))).trans hES
  set a := blockAffineMatrix blk T with ha
  set C := repBlockers blk T (Function.surjInv hsurj) with hCdef
  set R := (affineSeed a b \ G).card with hR
  set L := largeBlocks blk K with hL
  set AL := ((G \ affineSeed a b).filter fun e => blk e.1 ∈ L).card with hALdef
  set ES := ((G \ affineSeed a b).filter fun e => blk e.1 ∉ L ∧ IsEasy a b C e).card
    with hESdef
  set HS := ((G \ affineSeed a b).filter fun e => blk e.1 ∉ L ∧ ¬ IsEasy a b C e).card
    with hHSdef
  have hcount : G.card + R = (affineSeed a b).card + AL + ES + HS := by omega
  have h2n : (2 : ℕ) ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hm : (0 : ℝ) < 2 ^ (n - 1) := by positivity
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hgs : (G.card : ℝ) + (R : ℝ) =
      ((affineSeed a b).card : ℝ) + (AL : ℝ) + (ES : ℝ) + (HS : ℝ) := by
    exact_mod_cast hcount
  have hs : 2 * ((affineSeed a b).card : ℝ) ≤ ((n : ℝ) + 1) * 2 ^ (n - 1) := by
    exact_mod_cast hseed
  have hal : (AL : ℝ) ≤ (L.card : ℝ) * 2 ^ (n - 1) + (U : ℝ) := by exact_mod_cast hAL
  have hl : (L.card : ℝ) * K ≤ n := by exact_mod_cast hLK
  have hUR : (U : ℝ) ^ 2 ≤ n * (2 ^ (n - 1) * (R : ℝ)) := by exact_mod_cast hU
  have heR : (ES : ℝ) ≤ 32 * K * 2 ^ (n - 1) := by
    have h3 : ES ≤ 32 * K * 2 ^ (n - 1) := by
      calc ES ≤ 16 * K * 2 ^ n := hES'
        _ = 32 * K * 2 ^ (n - 1) := by rw [h2n]; ring
    exact_mod_cast h3
  have hhR : (HS : ℝ) ^ 2 ≤ K * 2 ^ (n - 1) * (32 * (n * (R : ℝ))) := by
    have h3 : HS ^ 2 ≤ K * 2 ^ (n - 1) * (32 * (n * R)) :=
      hHS.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.sub_le n 1))))
    exact_mod_cast h3
  exact explicit_arith (n : ℝ) (2 ^ (n - 1)) K _ _ _ _ _ _ _ _ hN hm hKR hgs hs hal hl hUR heR
    hhR

/-- **PROOF.md, Theorem 4, rate.** With arbitrary additions and deletions, the density of a
square-free `G` near a block-affine seed is at most `1/2 + 70 (δ^{1/3} + n^{-1/2})`. -/
theorem block_affine_rate : Theorem4_rate := by
  refine ⟨70, fun n S G hn hS hG hsf => ?_⟩
  have hSc : S ⊆ cubeEdges n := by
    obtain ⟨B, blk, T, b, -, -, rfl⟩ := hS
    exact filter_subset _ _
  have hδ0 : 0 ≤ deletionFraction S G := by
    unfold deletionFraction
    positivity
  have hδ1 : deletionFraction S G ≤ 1 := deletionFraction_le_one hn hSc
  have hexp := block_affine_explicit n S G hn hS hG hsf
  set δ := deletionFraction S G with hδ
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set p := δ ^ (1 / 3 : ℝ) with hp
  set q := (n : ℝ) ^ (-(1 / 2 : ℝ)) with hq
  have hp0 : 0 ≤ p := Real.rpow_nonneg hδ0 _
  have hp1 : p ≤ 1 := Real.rpow_le_one hδ0 hδ1 (by norm_num)
  have hpδ : p ^ 3 = δ := by
    rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul hδ0]
    norm_num
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by linarith) _
  have hq1 : q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hnR (by norm_num)
  have hqn : q ^ 2 * n = 1 := by
    have h1 : q ^ 2 = (n : ℝ)⁻¹ := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      rw [show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rw [h1, inv_mul_cancel₀ (by linarith)]
  have ht0 : 0 < max p q := lt_max_of_lt_right hq0
  set K := ⌊1 / max p q⌋₊ with hK
  have hK1 : 1 ≤ K := by
    rw [hK, Nat.one_le_floor_iff, le_div_iff₀ ht0, one_mul]
    exact max_le hp1 hq1
  have hKt : (K : ℝ) * max p q ≤ 1 := by
    have h := Nat.floor_le (show (0 : ℝ) ≤ 1 / max p q by positivity)
    rw [← hK] at h
    calc (K : ℝ) * max p q ≤ 1 / max p q * max p q := mul_le_mul_of_nonneg_right h ht0.le
      _ = 1 := div_mul_cancel₀ 1 ht0.ne'
  have hKt' : 1 < ((K : ℝ) + 1) * max p q := by
    have h := Nat.lt_floor_add_one (1 / max p q)
    rw [← hK] at h
    calc (1 : ℝ) = 1 / max p q * max p q := (div_mul_cancel₀ 1 ht0.ne').symm
      _ < ((K : ℝ) + 1) * max p q := mul_lt_mul_of_pos_right h ht0
  have hK1R : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  exact rate_arith (n : ℝ) K p q δ (density G) (by linarith) hK1R hp0 hp1 hpδ hq0 hq1 hqn hKt
    hKt' (hexp K hK1)

end MathProofs.Erdos86.Barriers
