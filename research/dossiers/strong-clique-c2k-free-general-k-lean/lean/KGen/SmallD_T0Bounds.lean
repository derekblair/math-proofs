module

public import KGen.UnifiedAccounting

/-!
  #24d `KGen.SmallD_T0Bounds`: Arithmetic margin and complement-edge lower bounds
  for the `T = 0, U.card = 2k - 1, k + 1 ≤ U'.card ≤ 2k - 2` dense-complement case.
-/

namespace KGen

open SimpleGraph

@[expose] public section

private lemma int_T0_margin_id (k d r : ℤ) :
    2 * ((2 * k - 1) * (d - k + 1)) + 2 * ((k - 1 - r) * (2 * k - 2 - r)) -
      2 * ((2 * k - 1 - r) * d) - 2 * (r * (2 * k - 2)) - r * (r - 1) =
      2 * r * (d - (5 * k - 5)) + r * (r + 1) - 2 * (k - 1) := by
  have hkd : d * k = k * d := Int.mul_comm d k
  have hkr : k * r = r * k := Int.mul_comm k r
  have h1 : (2 * k - 1) * (d - k + 1) = 2 * (k * d) - 2 * (k * k) + 3 * k - d - 1 := by
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.one_mul, Int.mul_one]
    omega
  have h2 : (k - 1 - r) * (2 * k - 2 - r) =
      2 * (k * k) - 4 * k + 2 - 3 * (r * k) + 3 * r + r * r := by
    simp only [Int.mul_sub, Int.sub_mul, Int.one_mul,
      Int.mul_left_comm k 2 k, Int.mul_left_comm r 2 k]
    rw [hkr]; omega
  have h3 : (2 * k - 1 - r) * d = 2 * (k * d) - d - r * d := by
    simp only [Int.sub_mul, Int.mul_assoc, Int.one_mul]
  have h4 : r * (2 * k - 2) = 2 * (r * k) - 2 * r := by
    simp only [Int.mul_sub, Int.mul_left_comm r 2 k, Int.mul_comm r 2]
  have h5 : r * (r - 1) = r * r - r := by simp only [Int.mul_sub, Int.mul_one]
  have h6 : 2 * r * (d - (5 * k - 5)) = 2 * (r * d) - 10 * (r * k) + 10 * r := by
    simp only [Int.mul_sub, Int.mul_assoc, Int.mul_left_comm r 5 k]; omega
  have h7 : r * (r + 1) = r * r + r := by simp only [Int.mul_add, Int.mul_one]
  omega

private lemma int_T0_compl_id (k d r : ℤ) :
    (2 * k - 1 - r) * (2 * k - 2 - r) + 2 * ((2 * k - 1) * (d - k + 1)) -
      2 * ((2 * k - 1 - r) * d) - 2 * (r * (2 * k - 2)) - r * (r - 1) =
      2 * r * (d - (4 * k - 4)) := by
  have hkd : d * k = k * d := Int.mul_comm d k
  have hkr : k * r = r * k := Int.mul_comm k r
  have h1a : 2 * k * (2 * k) = 4 * (k * k) := by
    rw [Int.mul_assoc, Int.mul_left_comm k 2 k]; omega
  have h1b : 2 * k * r = 2 * (r * k) := by rw [Int.mul_assoc, Int.mul_comm k r]
  have h1c : 2 * k * 2 = 4 * k := by omega
  have h1 : (2 * k - 1 - r) * (2 * k - 2 - r) =
      4 * (k * k) - 6 * k + 2 - 4 * (r * k) + 3 * r + r * r := by
    simp only [Int.mul_sub, Int.sub_mul, Int.one_mul, Int.mul_comm r (2 * k), h1a, h1b, h1c]
    omega
  have h2 : (2 * k - 1) * (d - k + 1) = 2 * (k * d) - 2 * (k * k) + 3 * k - d - 1 := by
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.one_mul, Int.mul_one]
    omega
  have h3 : (2 * k - 1 - r) * d = 2 * (k * d) - d - r * d := by
    simp only [Int.sub_mul, Int.mul_assoc, Int.one_mul]
  have h4 : r * (2 * k - 2) = 2 * (r * k) - 2 * r := by
    simp only [Int.mul_sub, Int.mul_left_comm r 2 k, Int.mul_comm r 2]
  have h5 : r * (r - 1) = r * r - r := by simp only [Int.mul_sub, Int.mul_one]
  have h6 : 2 * r * (d - (4 * k - 4)) = 2 * (r * d) - 8 * (r * k) + 8 * r := by
    simp only [Int.mul_sub, Int.mul_assoc, Int.mul_left_comm r 4 k]; omega
  omega

private lemma nat_eight_mul_le_sq (r : ℕ) : 8 * r ≤ r * (r + 1) + 16 := by
  refine Int.ofNat_le.mp ?_
  have hsq : 0 ≤ (2 * (r : ℤ) - 7) * (2 * (r : ℤ) - 7) := mul_self_nonneg _
  have h2r : (2 * (r : ℤ)) * (2 * (r : ℤ)) = 4 * ((r : ℤ) * r) := by
    rw [Int.mul_assoc, Int.mul_left_comm (r : ℤ) 2 (r : ℤ)]; omega
  have h14 : (2 * (r : ℤ)) * 7 = 14 * r := by omega
  have h14' : (7 : ℤ) * (2 * (r : ℤ)) = 14 * r := by omega
  have hexp : (2 * (r : ℤ) - 7) * (2 * (r : ℤ) - 7) = 4 * ((r : ℤ) * r) - 28 * r + 49 := by
    simp only [Int.mul_sub, Int.sub_mul, h2r, h14, h14']; omega
  have hone : ((1 : ℕ) : ℤ) = 1 := rfl
  have hr1 : ((r * (r + 1) : ℕ) : ℤ) = (r : ℤ) * r + r := by
    simp only [Int.natCast_mul, Int.natCast_add, hone, Int.mul_add, Int.mul_one]
  simp only [Int.natCast_add]
  rw [hr1]
  have he8 : ((8 * r : ℕ) : ℤ) = 8 * (r : ℤ) := rfl
  have h16 : ((16 : ℕ) : ℤ) = 16 := rfl
  rw [he8, h16]
  omega

private lemma t0_margin_gap (k Δ r S2 : ℕ) (hk : 3 ≤ k) (hΔ : 5 * k - 2 ≤ Δ)
    (hr1 : 1 ≤ r) (hr : r ≤ k - 2)
    (hlo : 2 * ((2 * k - 1) * (Δ - k + 1)) + 2 * ((k - 1 - r) * (2 * k - 2 - r)) + 2 ≤
      2 * ((2 * k - 1 - r) * Δ) + 2 * (r * (2 * k - 2)) + r * (r - 1) + 2 * S2) :
    2 * r * (Δ - (5 * k - 5)) + r * (r + 1) + 2 ≤ 2 * S2 + 2 * (k - 1) := by
  refine Int.ofNat_le.mp ?_
  have htwo : ((2 : ℕ) : ℤ) = 2 := rfl
  have hone : ((1 : ℕ) : ℤ) = 1 := rfl
  have ha1 : (((2 * k - 1 : ℕ) : ℤ)) = 2 * k - 1 := by omega
  have ha2 : (((Δ - k : ℕ) : ℤ)) = Δ - k := by omega
  have ha3 : (((k - 1 - r : ℕ) : ℤ)) = k - 1 - r := by omega
  have ha4 : (((2 * k - 2 - r : ℕ) : ℤ)) = 2 * k - 2 - r := by omega
  have ha5 : (((2 * k - 1 - r : ℕ) : ℤ)) = 2 * k - 1 - r := by omega
  have ha6 : (((2 * k - 2 : ℕ) : ℤ)) = 2 * k - 2 := by omega
  have ha7 : (((r - 1 : ℕ) : ℤ)) = r - 1 := by omega
  have ha8 : (((Δ - (5 * k - 5) : ℕ) : ℤ)) = Δ - (5 * k - 5) := by omega
  have ha10 : (((k - 1 : ℕ) : ℤ)) = k - 1 := by omega
  have hZ := Int.ofNat_le.mpr hlo
  simp only [Int.natCast_add, Int.natCast_mul] at hZ ⊢
  rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7, htwo, hone] at hZ
  rw [ha8, ha10, htwo, hone]
  have hid := int_T0_margin_id k Δ r
  omega

private lemma t0_compl_gap (k Δ r F2 S2 : ℕ) (hk : 3 ≤ k) (hΔ : 5 * k - 2 ≤ Δ)
    (hr1 : 1 ≤ r) (hr : r ≤ k - 2)
    (hlo : (2 * k - 1 - r) * (2 * k - 2 - r) + 2 * ((2 * k - 1) * (Δ - k + 1)) ≤
      F2 + 2 * S2 + 2 * ((2 * k - 1 - r) * Δ) + 2 * (r * (2 * k - 2)) + r * (r - 1)) :
    2 * r * (Δ - (4 * k - 4)) ≤ F2 + 2 * S2 := by
  refine Int.ofNat_le.mp ?_
  have htwo : ((2 : ℕ) : ℤ) = 2 := rfl
  have hone : ((1 : ℕ) : ℤ) = 1 := rfl
  have hZ := Int.ofNat_le.mpr hlo
  have ha1 : (((2 * k - 1 - r : ℕ) : ℤ)) = 2 * k - 1 - r := by omega
  have ha2 : (((2 * k - 2 - r : ℕ) : ℤ)) = 2 * k - 2 - r := by omega
  have ha3 : (((2 * k - 1 : ℕ) : ℤ)) = 2 * k - 1 := by omega
  have ha4 : (((Δ - k : ℕ) : ℤ)) = Δ - k := by omega
  have ha6 : (((2 * k - 2 : ℕ) : ℤ)) = 2 * k - 2 := by omega
  have ha7 : (((r - 1 : ℕ) : ℤ)) = r - 1 := by omega
  have ha8 : (((Δ - (4 * k - 4) : ℕ) : ℤ)) = Δ - (4 * k - 4) := by omega
  simp only [Int.natCast_add, Int.natCast_mul] at hZ ⊢
  rw [ha1, ha2, ha3, ha4, ha6, ha7, htwo, hone] at hZ
  rw [ha8, htwo]
  have hid := int_T0_compl_id k Δ r
  omega

/-- Derives `4 * r ≤ k + 3` and `r * (k + 2) ≤ fEdges` for the `T = 0` dense-complement case. -/
theorem nat_T0_bounds (k Δ u' r Ccard eU' fEdges : ℕ)
    (hk : 3 ≤ k) (hΔ : 5 * k - 2 ≤ Δ) (hu'1 : k + 1 ≤ u') (hu'2 : u' ≤ 2 * k - 2)
    (hur : u' + r = 2 * k - 1)
    (hacc : Ccard + eU' ≤ u' * Δ + r * (2 * k - 2) + r * (r - 1) / 2)
    (hslack : (2 * k - 1) * (Δ - k + 1) ≤ Ccard + (Δ - (5 * k - 2)))
    (hdense : (u' - k) * (u' - 1) + 1 ≤ eU')
    (hcompl : u' * (u' - 1) ≤ 2 * eU' + 2 * fEdges) :
    4 * r ≤ k + 3 ∧ r * (k + 2) ≤ fEdges := by
  have hr_pos : 1 ≤ r := by omega
  have hr_ub : r ≤ k - 2 := by omega
  have hr_div : 2 * (r * (r - 1) / 2) ≤ r * (r - 1) := Nat.mul_div_le _ 2
  have h2acc : 2 * Ccard + 2 * eU' ≤
      2 * ((2 * k - 1 - r) * Δ) + 2 * (r * (2 * k - 2)) + r * (r - 1) := by
    have : u' = 2 * k - 1 - r := by omega
    rw [this] at hacc
    calc 2 * Ccard + 2 * eU' = 2 * (Ccard + eU') := (Nat.mul_add 2 _ _).symm
      _ ≤ 2 * ((2 * k - 1 - r) * Δ + r * (2 * k - 2) + r * (r - 1) / 2) :=
          Nat.mul_le_mul_left 2 hacc
      _ = 2 * ((2 * k - 1 - r) * Δ) + 2 * (r * (2 * k - 2)) + 2 * (r * (r - 1) / 2) := by
          simp only [Nat.mul_add]
      _ ≤ 2 * ((2 * k - 1 - r) * Δ) + 2 * (r * (2 * k - 2)) + r * (r - 1) :=
          Nat.add_le_add_left hr_div _
  have hdense_r : (k - 1 - r) * (2 * k - 2 - r) + 1 ≤ eU' := by
    have ha : u' - k = k - 1 - r := by omega
    have hb : u' - 1 = 2 * k - 2 - r := by omega
    simpa [ha, hb] using hdense
  have hm_lo : 2 * ((2 * k - 1) * (Δ - k + 1)) + 2 * ((k - 1 - r) * (2 * k - 2 - r)) + 2 ≤
      2 * ((2 * k - 1 - r) * Δ) + 2 * (r * (2 * k - 2)) + r * (r - 1) +
        2 * (Δ - (5 * k - 2)) := by
    have hs1 : 2 * ((2 * k - 1) * (Δ - k + 1)) ≤ 2 * Ccard + 2 * (Δ - (5 * k - 2)) := by omega
    have hs2 : 2 * ((k - 1 - r) * (2 * k - 2 - r)) + 2 ≤ 2 * eU' := by omega
    calc 2 * ((2 * k - 1) * (Δ - k + 1)) + 2 * ((k - 1 - r) * (2 * k - 2 - r)) + 2
        ≤ (2 * Ccard + 2 * (Δ - (5 * k - 2))) + 2 * eU' := by omega
      _ = (2 * Ccard + 2 * eU') + 2 * (Δ - (5 * k - 2)) := by omega
      _ ≤ _ := Nat.add_le_add_right h2acc _
  have hm_id1 := t0_margin_gap k Δ r (Δ - (5 * k - 2)) hk hΔ hr_pos hr_ub hm_lo
  have hm_Δ : 2 * (Δ - (5 * k - 2)) + 6 ≤ 2 * r * (Δ - (5 * k - 5)) := by
    have h1 : 2 * (Δ - (5 * k - 5)) ≤ 2 * r * (Δ - (5 * k - 5)) := by
      calc 2 * (Δ - (5 * k - 5)) = (1 * 2) * (Δ - (5 * k - 5)) := by omega
        _ ≤ (r * 2) * (Δ - (5 * k - 5)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 2 hr_pos)
        _ = 2 * r * (Δ - (5 * k - 5)) := by rw [Nat.mul_comm r 2]
    omega
  have hr_kt : 4 * r ≤ k + 3 := by
    have h8 := nat_eight_mul_le_sq r
    omega
  have h2F_lo : (2 * k - 1 - r) * (2 * k - 2 - r) + 2 * ((2 * k - 1) * (Δ - k + 1)) ≤
      2 * fEdges + 2 * (Δ - (5 * k - 2)) + 2 * ((2 * k - 1 - r) * Δ) +
        2 * (r * (2 * k - 2)) + r * (r - 1) := by
    have hUr : u' * (u' - 1) = (2 * k - 1 - r) * (2 * k - 2 - r) := by congr 1 <;> omega
    have hs1 : (2 * k - 1 - r) * (2 * k - 2 - r) ≤ 2 * eU' + 2 * fEdges := hUr ▸ hcompl
    have hs2 : 2 * ((2 * k - 1) * (Δ - k + 1)) ≤ 2 * Ccard + 2 * (Δ - (5 * k - 2)) := by omega
    calc (2 * k - 1 - r) * (2 * k - 2 - r) + 2 * ((2 * k - 1) * (Δ - k + 1))
        ≤ (2 * eU' + 2 * fEdges) + (2 * Ccard + 2 * (Δ - (5 * k - 2))) :=
          Nat.add_le_add hs1 hs2
      _ = (2 * Ccard + 2 * eU') + (2 * fEdges + 2 * (Δ - (5 * k - 2))) := by omega
      _ ≤ (2 * ((2 * k - 1 - r) * Δ) + 2 * (r * (2 * k - 2)) + r * (r - 1)) +
            (2 * fEdges + 2 * (Δ - (5 * k - 2))) := Nat.add_le_add_right h2acc _
      _ = _ := by omega
  have h2F := t0_compl_gap k Δ r (2 * fEdges) (Δ - (5 * k - 2)) hk hΔ hr_pos hr_ub (by omega)
  have hmul_id : 2 * r * (Δ - (4 * k - 4)) =
      2 * (r * (k + 2)) + 2 * r * (Δ - (5 * k - 2)) := by
    have h1 : Δ - (4 * k - 4) = (k + 2) + (Δ - (5 * k - 2)) := by omega
    rw [h1, Nat.mul_add]
    have : 2 * r * (k + 2) = 2 * (r * (k + 2)) := Nat.mul_assoc 2 r (k + 2)
    omega
  have hsub_Δ : 2 * (Δ - (5 * k - 2)) ≤ 2 * r * (Δ - (5 * k - 2)) := by
    calc 2 * (Δ - (5 * k - 2)) = (1 * 2) * (Δ - (5 * k - 2)) := by omega
      _ ≤ (r * 2) * (Δ - (5 * k - 2)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 2 hr_pos)
      _ = 2 * r * (Δ - (5 * k - 2)) := by rw [Nat.mul_comm r 2]
  exact ⟨hr_kt, by omega⟩

end

end KGen
