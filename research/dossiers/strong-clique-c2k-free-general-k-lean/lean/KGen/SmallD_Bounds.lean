module

public import KGen.UnifiedAccounting

/-!
  #24c `KGen.SmallD_Bounds`: Pure scalar arithmetic elimination of `U'.card ≤ k` and of
  `k + 1 ≤ U'.card ≤ 2 * k - 2` when `(inducedEdges G U').card > (u' - k)(u' - 1)` and
  `1 ≤ T ∨ U.card < 2 * k - 1`.
-/

namespace KGen

open SimpleGraph

@[expose] public section

/-- Upper bound on external neighbors summed over `R = U \ U'`. -/
lemma sum_extNbrs_R_le {V : Type*} [Fintype V] [DecidableEq V]
    (C : Finset (Sym2 V)) (U : Finset V) (k : ℕ) :
    ∑ x ∈ U \ U.filter (fun x => 2 * k - 1 ≤ (extNbrs C U x).card), (extNbrs C U x).card ≤
      (U \ U.filter (fun x => 2 * k - 1 ≤ (extNbrs C U x).card)).card * (2 * k - 2) := by
  calc ∑ x ∈ U \ U.filter (fun x => 2 * k - 1 ≤ (extNbrs C U x).card), (extNbrs C U x).card
      ≤ ∑ _x ∈ U \ U.filter (fun x => 2 * k - 1 ≤ (extNbrs C U x).card), (2 * k - 2) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hx_mem := (Finset.mem_sdiff.mp hx).1
        have hnot := (Finset.mem_sdiff.mp hx).2
        have : ¬ 2 * k - 1 ≤ (extNbrs C U x).card :=
          fun hge => hnot (Finset.mem_filter.mpr ⟨hx_mem, hge⟩)
        omega
    _ = (U \ U.filter (fun x => 2 * k - 1 ≤ (extNbrs C U x).card)).card * (2 * k - 2) := by simp

private lemma int_smallU'_id (k d : ℤ) :
    2 * ((2 * k - 1) * (d - k + 1)) - (2 * k * d + (k - 1) * (5 * k - 6)) =
      (k - 1) * (2 * d - (9 * k - 8)) := by
  have _hkd : d * k = k * d := Int.mul_comm d k
  have h2k : (2 * k - 1) * (d - k + 1) = 2 * (k * d) - 2 * (k * k) + 3 * k - d - 1 := by
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.one_mul, Int.mul_one]
    omega
  have h5k : (k - 1) * (5 * k - 6) = 5 * (k * k) - 11 * k + 6 := by
    simp only [Int.mul_sub, Int.sub_mul, Int.one_mul, Int.mul_left_comm k 5 k]
    omega
  have hR : (k - 1) * (2 * d - (9 * k - 8)) =
      2 * (k * d) - 2 * d - 9 * (k * k) + 17 * k - 8 := by
    simp only [Int.mul_sub, Int.sub_mul, Int.one_mul,
      Int.mul_left_comm k 2 d, Int.mul_left_comm k 9 k]
    omega
  rw [h2k, h5k, hR]
  have _ha : 2 * (k * d) = 2 * k * d := (Int.mul_assoc 2 k d).symm
  omega

private lemma gap_smallU' (k Δ : ℕ) (hk : 3 ≤ k) (hΔ : 5 * k - 2 ≤ Δ) :
    2 * k * Δ + (k - 1) * (5 * k - 6) + 2 * (Δ - (5 * k - 2)) + 14 ≤
      2 * ((2 * k - 1) * (Δ - k + 1)) := by
  refine Int.ofNat_le.mp ?_
  have htwo : ((2 : ℕ) : ℤ) = 2 := rfl
  have hone : ((1 : ℕ) : ℤ) = 1 := rfl
  have hs1 : (((2 * k - 1 : ℕ) : ℤ)) = 2 * k - 1 := by omega
  have hs2 : (((Δ - k : ℕ) : ℤ)) = Δ - k := by omega
  have hs3 : (((k - 1 : ℕ) : ℤ)) = k - 1 := by omega
  have hs4 : (((5 * k - 6 : ℕ) : ℤ)) = 5 * k - 6 := by omega
  have hs6 : (((Δ - (5 * k - 2) : ℕ) : ℤ)) = Δ - (5 * k - 2) := by omega
  simp only [Int.natCast_add, Int.natCast_mul]
  rw [hs1, hs2, hs3, hs4, hs6, htwo, hone]
  have hid := int_smallU'_id k Δ
  have hmul : 2 * (2 * (Δ : ℤ) - (9 * k - 8)) ≤ (k - 1) * (2 * Δ - (9 * k - 8)) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  omega

private lemma int_smallU'_d_diff (k d : ℤ) :
    (k - 1 + d) * (k - 2 + d) - (k - 1) * (k - 2) = d * (2 * k - 3 + d) := by
  have hdk : d * k = k * d := Int.mul_comm d k
  have h1 : (k - 1 + d) * (k - 2 + d) =
      k * k - 3 * k + 2 + 2 * (d * k) - 3 * d + d * d := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.one_mul, hdk]; omega
  have h2 : (k - 1) * (k - 2) = k * k - 3 * k + 2 := by
    simp only [Int.mul_sub, Int.sub_mul, Int.one_mul]; omega
  have h3 : d * (2 * k - 3 + d) = 2 * (d * k) - 3 * d + d * d := by
    simp only [Int.mul_add, Int.mul_sub, Int.mul_left_comm d 2 k]; omega
  omega

private lemma r_prod_bound_d (k r d : ℕ) (hk : 3 ≤ k) (h1 : r ≤ k - 1 + d) (hd : d ≤ k) :
    r * (r - 1) ≤ (k - 1) * (k - 2) + d * (3 * k - 3) := by
  have hm := Nat.mul_le_mul h1 (show r - 1 ≤ k - 2 + d by omega)
  refine hm.trans (Int.ofNat_le.mp ?_)
  have hs3 : (((k - 1 : ℕ) : ℤ)) = (k : ℤ) - 1 := by omega
  have hs4 : (((k - 2 : ℕ) : ℤ)) = (k : ℤ) - 2 := by omega
  have hs5 : (((3 * k - 3 : ℕ) : ℤ)) = 3 * (k : ℤ) - 3 := by omega
  simp only [Int.natCast_add, Int.natCast_mul]
  rw [hs3, hs4, hs5]
  have hsub := int_smallU'_d_diff k d
  have hle_dd : (d : ℤ) * (2 * k - 3 + d) ≤ d * (3 * k - 3) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg d)
  omega

private lemma rt_comb_d (k r t d : ℕ) (hk : 3 ≤ k) (hr : r ≤ k - 1 - t + d) (ht : 2 * t ≤ k - 2) :
    r * (2 * k - 2) + t * (2 * t + 1) ≤ (k - 1) * (2 * k - 2) + d * (2 * k - 2) := by
  have hT_bd : t * (2 * t + 1) ≤ t * (k - 1) := Nat.mul_le_mul_left t (by omega)
  have hleT : t * (k - 1) ≤ t * (2 * k - 2) := Nat.mul_le_mul_left t (by omega)
  have hT_ub : t ≤ k - 1 := by omega
  have hleT2 : t * (2 * k - 2) ≤ (k - 1) * (2 * k - 2) := Nat.mul_le_mul_right _ hT_ub
  have hr_bd : r * (2 * k - 2) ≤ (k - 1 - t + d) * (2 * k - 2) := Nat.mul_le_mul_right _ hr
  rw [Nat.add_mul, Nat.sub_mul] at hr_bd
  have _ := Nat.add_le_add hr_bd (hT_bd.trans hleT)
  omega

private lemma k1_k2_comb (k : ℕ) (hk : 3 ≤ k) :
    2 * ((k - 1) * (2 * k - 2)) + (k - 1) * (k - 2) = (k - 1) * (5 * k - 6) := by
  refine Int.natCast_inj.mp ?_
  have htwo : ((2 : ℕ) : ℤ) = 2 := rfl
  have hs1 : (((k - 1 : ℕ) : ℤ)) = k - 1 := by omega
  have hs2 : (((2 * k - 2 : ℕ) : ℤ)) = 2 * k - 2 := by omega
  have hs3 : (((k - 2 : ℕ) : ℤ)) = k - 2 := by omega
  have hs4 : (((5 * k - 6 : ℕ) : ℤ)) = 5 * k - 6 := by omega
  simp only [Int.natCast_add, Int.natCast_mul]
  rw [hs1, hs2, hs3, hs4, htwo]
  have hL : ((k : ℤ) - 1) * (2 * (2 * k - 2) + (k - 2)) =
      2 * ((k - 1) * (2 * k - 2)) + (k - 1) * (k - 2) := by
    simp only [Int.mul_add, Int.mul_left_comm ((k : ℤ) - 1) 2 (2 * k - 2)]
  rw [← hL, show 2 * (2 * (k : ℤ) - 2) + (k - 2) = 5 * k - 6 by omega]

private lemma close_smallU' (C K M S : ℕ) (h1 : 2 * C ≤ K) (h2 : K + 2 * S + 14 ≤ 2 * M)
    (h3 : M ≤ C + S) : False := by omega

private lemma smallU'_nat_bound (k Δ u' r t Ccard : ℕ)
    (hk : 3 ≤ k) (hΔ : 5 * k - 2 ≤ Δ) (hu' : u' ≤ k)
    (hUT : u' + r + t ≤ 2 * k - 1) (hsmallT : 2 * t ≤ k - 2)
    (hacc : Ccard ≤ u' * Δ + r * (2 * k - 2) + r * (r - 1) / 2 + t * (2 * t + 1))
    (hslack : (2 * k - 1) * (Δ - k + 1) ≤ Ccard + (Δ - (5 * k - 2))) :
    False := by
  let d : ℕ := k - u'
  have h2C : 2 * Ccard ≤ 2 * (u' * Δ) + 2 * (r * (2 * k - 2) + t * (2 * t + 1)) +
      r * (r - 1) := by
    have hr_div : 2 * (r * (r - 1) / 2) ≤ r * (r - 1) := Nat.mul_div_le _ 2
    have hmul := Nat.mul_le_mul_left 2 hacc
    calc 2 * Ccard ≤ 2 * (u' * Δ + r * (2 * k - 2) + r * (r - 1) / 2 + t * (2 * t + 1)) := hmul
      _ = 2 * (u' * Δ) + 2 * (r * (2 * k - 2) + t * (2 * t + 1)) +
            2 * (r * (r - 1) / 2) := by simp only [Nat.mul_add]; omega
      _ ≤ 2 * (u' * Δ) + 2 * (r * (2 * k - 2) + t * (2 * t + 1)) + r * (r - 1) :=
          Nat.add_le_add_left hr_div _
  have hr_le2 := r_prod_bound_d k r d hk (by dsimp [d]; omega) (Nat.sub_le k u')
  have hRT_le := rt_comb_d k r t d hk (by dsimp [d]; omega) hsmallT
  have h2 : 2 * (d * (2 * k - 2)) + d * (3 * k - 3) = d * (7 * k - 7) := by
    have : 2 * (2 * k - 2) + (3 * k - 3) = 7 * k - 7 := by omega
    rw [← this, Nat.mul_add, Nat.mul_left_comm d 2 (2 * k - 2)]
  have hU'Δ : 2 * (u' * Δ) + 2 * d * Δ = 2 * k * Δ := by
    calc 2 * (u' * Δ) + 2 * d * Δ = 2 * (u' * Δ + d * Δ) := by rw [Nat.mul_add, Nat.mul_assoc 2 d Δ]
      _ = 2 * ((u' + d) * Δ) := by rw [← Nat.add_mul]
      _ = 2 * (k * Δ) := by rw [show u' + d = k by dsimp [d]; omega]
      _ = 2 * k * Δ := (Nat.mul_assoc 2 k Δ).symm
  have hd_mono : d * (7 * k - 7) ≤ 2 * d * Δ := by
    calc d * (7 * k - 7) ≤ d * (2 * Δ) := Nat.mul_le_mul_left d (by omega)
      _ = 2 * d * Δ := by rw [Nat.mul_left_comm d 2 Δ, ← Nat.mul_assoc]
  have hstep1 : 2 * Ccard + 2 * d * Δ ≤
      2 * k * Δ + (k - 1) * (5 * k - 6) + d * (7 * k - 7) := by
    calc 2 * Ccard + 2 * d * Δ
        ≤ 2 * (u' * Δ) + 2 * (r * (2 * k - 2) + t * (2 * t + 1)) +
            r * (r - 1) + 2 * d * Δ := Nat.add_le_add_right h2C _
      _ ≤ 2 * (u' * Δ) + 2 * ((k - 1) * (2 * k - 2) + d * (2 * k - 2)) +
            ((k - 1) * (k - 2) + d * (3 * k - 3)) + 2 * d * Δ :=
          Nat.add_le_add_right (Nat.add_le_add
            (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hRT_le) _) hr_le2) _
      _ = (2 * (u' * Δ) + 2 * d * Δ) +
            (2 * ((k - 1) * (2 * k - 2)) + (k - 1) * (k - 2)) +
            (2 * (d * (2 * k - 2)) + d * (3 * k - 3)) := by simp only [Nat.mul_add]; omega
      _ = 2 * k * Δ + (k - 1) * (5 * k - 6) + d * (7 * k - 7) := by
          rw [hU'Δ, k1_k2_comb k hk, h2]
  have hfin : 2 * Ccard ≤ 2 * k * Δ + (k - 1) * (5 * k - 6) :=
    Nat.le_of_add_le_add_right (hstep1.trans (Nat.add_le_add_left hd_mono _))
  exact close_smallU' Ccard _ ((2 * k - 1) * (Δ - k + 1)) (Δ - (5 * k - 2))
    hfin (gap_smallU' k Δ hk hΔ) hslack

/-- If `U' = {x ∈ U | 2k - 1 ≤ |extNbrs C U x|}` has `U'.card ≤ k`, then `C.card` is strictly
    below the extremal bound by more than `Δ - (5k - 2)`. -/
theorem smallD_U'_ge_k_succ_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U : Finset V) {k Δ : ℕ}
    (hk : 3 ≤ k) (hΔ : 5 * k - 2 ≤ Δ)
    (hUT : U.card + compHalfSum (edgeInducedGraph G C hC) U ≤ 2 * k - 1)
    (hsmallT : 2 * compHalfSum (edgeInducedGraph G C hC) U ≤ k - 2)
    (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    (hslack : (2 * k - 1) * (Δ - k + 1) ≤ C.card + (Δ - (5 * k - 2))) :
    k + 1 ≤ (U.filter (fun x => 2 * k - 1 ≤ (extNbrs C U x).card)).card := by
  by_contra hlt
  push Not at hlt
  let U' := U.filter (fun x => 2 * k - 1 ≤ (extNbrs C U x).card)
  let R := U \ U'
  let T := compHalfSum (edgeInducedGraph G C hC) U
  have hU'_sub : U' ⊆ U := Finset.filter_subset _ U
  have hU'_le : U'.card ≤ k := by dsimp [U']; omega
  have hU_split : R.card + U'.card = U.card := by
    simpa [R, Finset.inter_eq_right.mpr hU'_sub] using Finset.card_sdiff_add_card_inter U U'
  have hacc := card_edgeFinset_le_of_filter_decomp G C hC U U' hU'_sub Δ
    (fun x hx => hdeg x (hU'_sub hx))
  have hacc' := hacc.trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (sum_extNbrs_R_le C U k) _) _) _)
  exact smallU'_nat_bound k Δ U'.card R.card T C.card hk hΔ hU'_le
    (by omega) hsmallT ((Nat.le_add_right C.card _).trans hacc') hslack

private lemma int_dense_Tpos_id (k d s : ℤ) :
    (2 * k - 1) * (d - k + 1) + (k - 1 - s) * (2 * k - 2 - s) -
      ((2 * k - 1 - s) * d + s * (2 * k - 2) - (k - 1) + s * s) =
      s * (d - (5 * k - 5)) := by
  have hkd : d * k = k * d := Int.mul_comm d k
  have hks : k * s = s * k := Int.mul_comm k s
  have h1 : (2 * k - 1) * (d - k + 1) = 2 * (k * d) - 2 * (k * k) + 3 * k - d - 1 := by
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.one_mul, Int.mul_one]
    omega
  have h2 : (k - 1 - s) * (2 * k - 2 - s) =
      2 * (k * k) - 4 * k + 2 - 3 * (s * k) + 3 * s + s * s := by
    simp only [Int.mul_sub, Int.sub_mul, Int.one_mul,
      Int.mul_left_comm k 2 k, Int.mul_left_comm s 2 k]
    rw [hks]; omega
  have h3 : (2 * k - 1 - s) * d = 2 * (k * d) - d - s * d := by
    simp only [Int.sub_mul, Int.mul_assoc, Int.one_mul]
  have h4 : s * (2 * k - 2) = 2 * (s * k) - 2 * s := by
    simp only [Int.mul_sub, Int.mul_left_comm s 2 k, Int.mul_comm s 2]
  have h5 : s * (d - (5 * k - 5)) = s * d - 5 * (s * k) + 5 * s := by
    simp only [Int.mul_sub, Int.mul_left_comm s 5 k]; omega
  omega

private lemma gap_dense_Tpos (k Δ s : ℕ) (hk : 3 ≤ k) (hΔ : 5 * k - 2 ≤ Δ)
    (hs1 : 1 ≤ s) (hs2 : s ≤ k - 2) :
    (2 * k - 1 - s) * Δ + (s * (2 * k - 2) - (k - 1)) + s * s + s * (Δ - (5 * k - 5)) ≤
      (2 * k - 1) * (Δ - k + 1) + (k - 1 - s) * (2 * k - 2 - s) := by
  refine Int.ofNat_le.mp ?_
  have hs_prod : k - 1 ≤ s * (2 * k - 2) :=
    Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ hs1)
  have hone : ((1 : ℕ) : ℤ) = 1 := rfl
  have ha1 : (((2 * k - 1 : ℕ) : ℤ)) = 2 * k - 1 := by omega
  have ha2 : (((Δ - k : ℕ) : ℤ)) = Δ - k := by omega
  have ha3 : (((k - 1 - s : ℕ) : ℤ)) = k - 1 - s := by omega
  have ha4 : (((2 * k - 2 - s : ℕ) : ℤ)) = 2 * k - 2 - s := by omega
  have ha5 : (((2 * k - 1 - s : ℕ) : ℤ)) = 2 * k - 1 - s := by omega
  have ha6 : (((2 * k - 2 : ℕ) : ℤ)) = 2 * k - 2 := by omega
  have ha7 : (((k - 1 : ℕ) : ℤ)) = k - 1 := by omega
  have ha8 : (((Δ - (5 * k - 5) : ℕ) : ℤ)) = Δ - (5 * k - 5) := by omega
  simp only [Int.natCast_add, Int.ofNat_sub hs_prod, Int.natCast_mul]
  rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, hone]
  have hid := int_dense_Tpos_id k Δ s
  omega

private lemma rt_le_tpos (k r t s : ℕ) (hk : 3 ≤ k) (_hs1 : 1 ≤ s) (ht : 2 * t ≤ k - 2)
    (hrt : r + t ≤ s) (hT1 : 1 ≤ t) :
    r * (2 * k - 2) + t * (2 * t + 1) + (k - 1) ≤ s * (2 * k - 2) := by
  have hT0 : t * (2 * t + 1) ≤ t * (k - 1) := Nat.mul_le_mul_left t (by omega)
  have h1 : r * (2 * k - 2) ≤ (s - t) * (2 * k - 2) := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.sub_mul] at h1
  have hT2 : t * (2 * k - 2) = t * (k - 1) + t * (k - 1) := by
    rw [← Nat.mul_add, show k - 1 + (k - 1) = 2 * k - 2 by omega]
  have hle1 : k - 1 ≤ t * (k - 1) := Nat.le_mul_of_pos_left _ hT1
  have hle_Ts : t * (2 * k - 2) ≤ s * (2 * k - 2) := Nat.mul_le_mul_right _ (by omega)
  omega

private lemma rt_le_t0 (k r s : ℕ) (hs1 : 1 ≤ s) (hr : r ≤ s - 1) :
    r * (2 * k - 2) + (k - 1) ≤ s * (2 * k - 2) := by
  have h1 : r * (2 * k - 2) ≤ (s - 1) * (2 * k - 2) := Nat.mul_le_mul_right _ hr
  have h3 : (s - 1) * (2 * k - 2) = s * (2 * k - 2) - (2 * k - 2) := by
    simpa using Nat.sub_mul s 1 (2 * k - 2)
  have hle_1s : 2 * k - 2 ≤ s * (2 * k - 2) := Nat.le_mul_of_pos_left _ hs1
  omega

private lemma close_dense_Tpos (Ccard D A M marg S : ℕ)
    (h1 : Ccard + D + 1 ≤ A) (h2 : A + marg ≤ M + D)
    (h3 : S + 3 ≤ marg) (h4 : M ≤ Ccard + S) : False := by omega

private lemma dense_Tpos_nat_bound (k Δ u' r t Ccard eU' : ℕ)
    (hk : 3 ≤ k) (hΔ : 5 * k - 2 ≤ Δ) (hu'1 : k + 1 ≤ u') (_hu'2 : u' ≤ 2 * k - 2)
    (hUT : u' + r + t ≤ 2 * k - 1) (hsmallT : 2 * t ≤ k - 2)
    (hcase : 1 ≤ t ∨ u' + r < 2 * k - 1)
    (hdense : (u' - k) * (u' - 1) + 1 ≤ eU')
    (hacc : Ccard + eU' ≤ u' * Δ + r * (2 * k - 2) + r * (r - 1) / 2 + t * (2 * t + 1))
    (hslack : (2 * k - 1) * (Δ - k + 1) ≤ Ccard + (Δ - (5 * k - 2))) :
    False := by
  let s : ℕ := 2 * k - 1 - u'
  have hs_pos : 1 ≤ s := by dsimp [s]; omega
  have hs_ub : s ≤ k - 2 := by dsimp [s]; omega
  have hRT_le : r * (2 * k - 2) + t * (2 * t + 1) + (k - 1) ≤ s * (2 * k - 2) := by
    by_cases hT1 : 1 ≤ t
    · exact rt_le_tpos k r t s hk hs_pos hsmallT (by omega) hT1
    · have ht0 : t = 0 := by omega
      have hUshort : u' + r < 2 * k - 1 := hcase.resolve_left hT1
      rw [ht0]
      simpa using rt_le_t0 k r s hs_pos (by omega)
  have hr_s : r * (r - 1) / 2 ≤ s * s :=
    (Nat.div_le_self _ 2).trans (Nat.mul_le_mul (by omega : r ≤ s) (by omega))
  have hdense_s : (k - 1 - s) * (2 * k - 2 - s) + 1 ≤ eU' := by
    have ha : u' - k = k - 1 - s := by dsimp [s]; omega
    have hb : u' - 1 = 2 * k - 2 - s := by dsimp [s]; omega
    simpa [ha, hb] using hdense
  have hsum_step : Ccard + (k - 1 - s) * (2 * k - 2 - s) + 1 ≤
      (2 * k - 1 - s) * Δ + (s * (2 * k - 2) - (k - 1)) + s * s := by
    have hu'_s : u' = 2 * k - 1 - s := by dsimp [s]; omega
    rw [hu'_s] at hacc
    calc Ccard + (k - 1 - s) * (2 * k - 2 - s) + 1
        = Ccard + ((k - 1 - s) * (2 * k - 2 - s) + 1) := by omega
      _ ≤ Ccard + eU' := Nat.add_le_add_left hdense_s _
      _ ≤ (2 * k - 1 - s) * Δ + r * (2 * k - 2) + r * (r - 1) / 2 + t * (2 * t + 1) := hacc
      _ = (2 * k - 1 - s) * Δ + (r * (2 * k - 2) + t * (2 * t + 1)) + r * (r - 1) / 2 := by omega
      _ ≤ (2 * k - 1 - s) * Δ + (s * (2 * k - 2) - (k - 1)) + s * s :=
          Nat.add_le_add (Nat.add_le_add_left (by omega) _) hr_s
  have hs_marg : (Δ - (5 * k - 2)) + 3 ≤ s * (Δ - (5 * k - 5)) := by
    have h1 : Δ - (5 * k - 5) ≤ s * (Δ - (5 * k - 5)) := Nat.le_mul_of_pos_left _ hs_pos
    omega
  exact close_dense_Tpos Ccard ((k - 1 - s) * (2 * k - 2 - s))
    ((2 * k - 1 - s) * Δ + (s * (2 * k - 2) - (k - 1)) + s * s)
    ((2 * k - 1) * (Δ - k + 1)) (s * (Δ - (5 * k - 5))) (Δ - (5 * k - 2))
    hsum_step (gap_dense_Tpos k Δ s hk hΔ hs_pos hs_ub) hs_marg hslack

/-- Eliminates `k + 1 ≤ U'.card ≤ 2 * k - 2` when `(inducedEdges G U').card > (u' - k)(u' - 1)`
    and `1 ≤ T ∨ U.card < 2 * k - 1`. -/
theorem smallD_dense_T_pos_or_short_U {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset (Sym2 V)) (hC : ∀ e ∈ C, e ∈ G.edgeSet)
    (U : Finset V) {k Δ : ℕ}
    (hk : 3 ≤ k) (hΔ : 5 * k - 2 ≤ Δ)
    (hUT : U.card + compHalfSum (edgeInducedGraph G C hC) U ≤ 2 * k - 1)
    (hsmallT : 2 * compHalfSum (edgeInducedGraph G C hC) U ≤ k - 2)
    (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    (hslack : (2 * k - 1) * (Δ - k + 1) ≤ C.card + (Δ - (5 * k - 2)))
    (hk1 : k + 1 ≤ (U.filter (fun x => 2 * k - 1 ≤ (extNbrs C U x).card)).card)
    (hu'ub : (U.filter (fun x => 2 * k - 1 ≤ (extNbrs C U x).card)).card ≤ 2 * k - 2)
    (hdense : ((U.filter (fun x => 2 * k - 1 ≤ (extNbrs C U x).card)).card - k) *
        ((U.filter (fun x => 2 * k - 1 ≤ (extNbrs C U x).card)).card - 1) + 1 ≤
        (inducedEdges G (U.filter (fun x => 2 * k - 1 ≤ (extNbrs C U x).card))).card)
    (hcase : 1 ≤ compHalfSum (edgeInducedGraph G C hC) U ∨ U.card < 2 * k - 1) :
    False := by
  let U' := U.filter (fun x => 2 * k - 1 ≤ (extNbrs C U x).card)
  let R := U \ U'
  let T := compHalfSum (edgeInducedGraph G C hC) U
  have hU'_sub : U' ⊆ U := Finset.filter_subset _ U
  have hU_split : R.card + U'.card = U.card := by
    simpa [R, Finset.inter_eq_right.mpr hU'_sub] using Finset.card_sdiff_add_card_inter U U'
  have hacc := card_edgeFinset_le_of_filter_decomp G C hC U U' hU'_sub Δ
    (fun x hx => hdeg x (hU'_sub hx))
  have hacc' := hacc.trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (sum_extNbrs_R_le C U k) _) _) _)
  have huR_le : U'.card + R.card + T ≤ 2 * k - 1 := by omega
  have hcase' : 1 ≤ T ∨ U'.card + R.card < 2 * k - 1 := by
    rcases hcase with h | h <;> [exact Or.inl h; exact Or.inr (by omega)]
  exact dense_Tpos_nat_bound k Δ U'.card R.card T C.card (inducedEdges G U').card
    hk hΔ hk1 hu'ub huR_le hsmallT hcase' hdense hacc' hslack

end

end KGen
