module

public import KGLow.Staircase_Ham

/-!
  #9b `KGLow.Staircase_Case2Lower`: Prefix partition and Case 2 (`b ≥ 1`) lower bound
  via `no3T_subset_compl_bound` and `stability_shift_ge` (`PROOF_R1.md` §7.2).
-/

namespace KGLow

open SimpleGraph KGen

@[expose] public section

private lemma case2_mmax_int (k Δ j : ℕ) (hk : 3 ≤ k) (hΔ : 4 * k - 2 ≤ Δ) :
    ((max (Δ - 2 * k + 2) (Δ - k - 2 * j) : ℕ) : ℤ) =
      max ((Δ : ℤ) - 2 * k + 2) ((Δ : ℤ) - k - 2 * j) := by
  omega

private lemma case2_beta_eq (k Δ d j U_card : ℕ) (hk : 3 ≤ k) (hd : d ≤ k - 1)
    (hU : U_card = 2 * k - 1 - d) :
    max ((Δ : ℤ) - 2 * k + 3) ((Δ : ℤ) - k + 1 - 2 * j) - ((U_card : ℤ) - 1) =
      betaStarZ (k : ℤ) (Δ : ℤ) (d : ℤ) (j : ℤ) := by
  unfold betaStarZ betaIZ betaIIZ; omega

private lemma case2_mstar_le_of_lt {Δ k j fval : ℕ} (hk : 3 ≤ k) (hΔ : 4 * k - 2 ≤ Δ)
    (hbad : max (Δ - 2 * k + 2) (Δ - k - 2 * j) < fval) :
    max ((Δ : ℤ) - 2 * k + 3) ((Δ : ℤ) - k + 1 - 2 * j) ≤ (fval : ℤ) := by
  have hm := case2_mmax_int k Δ j hk hΔ
  have hlt : max ((Δ : ℤ) - 2 * k + 2) ((Δ : ℤ) - k - 2 * j) < (fval : ℤ) := by
    rw [← hm, Int.ofNat_lt]; exact hbad
  omega

private lemma case2_shift_zero {k Δ d U_card m j : ℕ}
    (hΔ : threshR1 k ≤ Δ) (hm_lt : m < U_card) (δ : ℕ) (hδ : δ = 0 ∨ δ = Δ - threshR1 k) :
    lowerZ (k : ℤ) (threshR1 k : ℤ) 0 (d : ℤ) ((U_card - m : ℕ) : ℤ) (j : ℤ) ≤
      lowerZ (k : ℤ) (Δ : ℤ) (δ : ℤ) (d : ℤ) ((U_card - m : ℕ) : ℤ) (j : ℤ) := by
  have hshift := stability_shift_ge (k := (k : ℤ)) (Δ₀ := (threshR1 k : ℤ))
    (s := ((Δ - threshR1 k : ℕ) : ℤ)) (δ := (δ : ℤ)) (d := (d : ℤ))
    (b := ((U_card - m : ℕ) : ℤ)) (j := (j : ℤ))
    (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by rcases hδ with h | h <;> simp [h])
  have hΔ_rw : (threshR1 k : ℤ) + ((Δ - threshR1 k : ℕ) : ℤ) = (Δ : ℤ) := by omega
  rwa [hΔ_rw] at hshift

/-- Prefix partition `(L_U.take p).toFinset ⊔ (L_U.drop p).toFinset = U`. -/
lemma prefix_partition {V : Type*} [DecidableEq V] (U : Finset V) (L_U : List V)
    (hL_nd : L_U.Nodup) (hL_len : L_U.length = U.card) (hL_mem : ∀ x, x ∈ L_U ↔ x ∈ U)
    {p : ℕ} (hp : p ≤ U.card) :
    let S := (L_U.take p).toFinset
    let B := (L_U.drop p).toFinset
    Disjoint S B ∧ S ∪ B = U ∧ S.card = p ∧ B.card = U.card - p := by
  intro S B
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxS hxB
    obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hxS)
    obtain ⟨i₂, hi₂, heq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hxB)
    rw [List.length_take_of_le (by omega)] at hi₁
    rw [List.length_drop, hL_len] at hi₂
    simp only [List.getElem_take, List.getElem_drop] at heq
    have hidx := (List.Nodup.getElem_inj_iff hL_nd).mp heq
    omega
  · ext x
    simp only [S, B, Finset.mem_union, List.mem_toFinset, ← hL_mem x]
    constructor
    · rintro (h | h) <;> [exact List.mem_of_mem_take h; exact List.mem_of_mem_drop h]
    · intro hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      by_cases hlt : i < p
      · left; rw [List.mem_iff_getElem]; exact ⟨i, by rw [List.length_take_of_le (by omega)]; exact hlt, by simp⟩
      · right; rw [List.mem_iff_getElem]
        refine ⟨i - p, by rw [List.length_drop, hL_len]; omega, ?_⟩
        simp only [List.getElem_drop]; congr 1; omega
  · rw [List.toFinset_card_of_nodup hL_nd.take, List.length_take_of_le (by omega)]
  · rw [List.toFinset_card_of_nodup hL_nd.drop, List.length_drop, hL_len]

/-- Case 2 (`b ≥ 1`) lower bound on `2 * |E(F[S*])|` at `Δ₀ = threshR1 k`, `δ = 0`. -/
lemma case2_lowerZ_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : threshR1 k ≤ Δ)
    (C : Finset (Sym2 V)) (hC : KGen.CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    {d : ℕ} (hdk : d ≤ k - 1) (hU : U.card = 2 * k - 1 - d)
    (hT : KGen.compHalfSum (KGen.edgeInducedGraph G C hC.1) U ≤ d)
    (δ : ℕ) (hδ : δ = 0 ∨ δ = Δ - threshR1 k)
    (hC_low : (2 * k - 1) * (Δ - k + 1) + 1 ≤ C.card + δ)
    (L_U : List V) (hL_nd : L_U.Nodup) (hL_len : L_U.length = U.card)
    (hL_mem : ∀ x, x ∈ L_U ↔ x ∈ U)
    (hL_pair : L_U.Pairwise (fun x y => scoreF G C U Δ x ≤ scoreF G C U Δ y))
    {m : ℕ} (hm_lt : m < U.card) (j : ℕ) (hj : j ≤ m)
    (hbad : max (Δ - 2 * k + 2) (Δ - k - 2 * j) < scoreF G C U Δ (L_U[m - j]'(by omega))) :
    lowerZ (k : ℤ) (threshR1 k : ℤ) 0 (d : ℤ) ((U.card - m : ℕ) : ℤ) (j : ℤ) ≤
      2 * ((complEdges G (L_U.take (m - j)).toFinset).card : ℤ) := by
  have hΔ4 : 4 * k - 2 ≤ Δ := Nat.le_trans (four_mul_sub_two_le_threshR1 hk) hΔ
  have hkΔ : k ≤ Δ := by omega
  obtain ⟨hdisj, hun, _, hB_card⟩ := prefix_partition U L_U hL_nd hL_len hL_mem (p := m - j) (by omega)
  let S_star := (L_U.take (m - j)).toFinset
  let B_star := (L_U.drop (m - j)).toFinset
  let Mstar : ℤ := max ((Δ : ℤ) - 2 * k + 3) ((Δ : ℤ) - k + 1 - 2 * j)
  have hB_M : ∀ x ∈ B_star, Mstar ≤ (scoreF G C U Δ x : ℤ) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
    rw [List.length_drop, hL_len] at ht
    simp only [List.getElem_drop]
    have hle_f : scoreF G C U Δ (L_U[m - j]'(by omega)) ≤
        scoreF G C U Δ (L_U[m - j + t]'(by omega)) := by
      by_cases ht0 : t = 0
      · subst ht0; simp
      · exact (List.pairwise_iff_getElem.mp hL_pair) (m - j) (m - j + t)
          (by omega) (by omega) (by omega)
    exact le_trans (case2_mstar_le_of_lt hk hΔ4 hbad) (Int.ofNat_le.mpr hle_f)
  have hno3t := no3T_subset_compl_bound G hk hkΔ C hC U hdeg hdk hU hT δ hC_low
    S_star B_star hdisj hun Mstar hB_M
  have hβ_eq := case2_beta_eq k Δ d j U.card hk hdk hU
  have hBC : (B_star.card : ℤ) = ((U.card - m : ℕ) : ℤ) + (j : ℤ) := by
    change ((L_U.drop (m - j)).toFinset.card : ℤ) = _
    rw [hB_card]
    have hN : U.card - (m - j) = (U.card - m) + j := by omega
    rw [hN, Nat.cast_add]
  rw [show Mstar - ((U.card : ℤ) - 1) = betaStarZ (k : ℤ) (Δ : ℤ) (d : ℤ) (j : ℤ) from hβ_eq, hBC] at hno3t
  have hpos : 0 ≤ 2 * ((complEdges G B_star).card : ℤ) +
      2 * ∑ x ∈ S_star, (slackE G C U Δ x : ℤ) :=
    add_nonneg (Int.mul_nonneg (by decide) (Int.natCast_nonneg _))
      (Int.mul_nonneg (by decide) (Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _))
  have hlow_le : lowerZ (k : ℤ) (Δ : ℤ) (δ : ℤ) (d : ℤ) ((U.card - m : ℕ) : ℤ) (j : ℤ) ≤
      2 * ((complEdges G S_star).card : ℤ) := by
    unfold lowerZ
    rw [add_assoc (2 * betaStarZ (k : ℤ) (Δ : ℤ) (d : ℤ) (j : ℤ) * (((U.card - m : ℕ) : ℤ) + (j : ℤ)) +
      baseZ (k : ℤ) (Δ : ℤ) (δ : ℤ) (d : ℤ))] at hno3t
    exact le_trans (Int.le_add_of_nonneg_right hpos) hno3t
  exact le_trans (case2_shift_zero hΔ hm_lt δ hδ) hlow_le

end
end KGLow
