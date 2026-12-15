module

public import K4D13.Arith_D13
public import K4D13.Staircase_Realize_Low
public import KGLow.Staircase_Ham
public import KGLow.Staircase_Case2Lower

/-!
  #7a `K4D13.Wall2_Case2_D13`: Case 2 (`b ≥ 1`) lower bound and `Case 2a` (`m ≤ 2`) / `Case 2b`
  (`m ≥ 3`) staircase refutations for `k = 4, Δ ≥ 13` (**E3** baseline split of `Wall2_D13`).
-/

namespace K4D13

open SimpleGraph KGen KGLow

@[expose] public section

lemma staircase_compl_contradiction_d13 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ m : ℕ} (hΔ : 13 ≤ Δ) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    (hm : 3 ≤ m) (hm_hi : m ≤ 7)
    (S : Finset V) (hS_sub : S ⊆ U) (hS_card : S.card = m) (u : Fin m → V)
    (hu_mem : ∀ a : Fin m, u a ∈ S) (hu_inj : Function.Injective u)
    (hstair : IsStaircaseValid 4 Δ (scoreF G C U Δ) u)
    (havg : (7 - m) * (m - 1) < 2 * (complEdges G S).card) : False := by
  obtain ⟨L, c, _, hc_wt⟩ := exists_simpleCycle_2k_of_strict_avg G (k := 4) (by decide)
    hm (by omega) S hS_card u hu_mem hu_inj (by simpa using havg)
  exact c2k_of_staircase_simpleCycle_2k_low G (k := 4) (by decide) (by omega : 2 * 4 ≤ Δ)
    hC8 C hC U hdeg hm u (fun a => hS_sub (hu_mem a)) hu_inj hstair c hc_wt

private lemma case2_mstar_le_d13 {Δ j fval : ℕ} (hΔ : 13 ≤ Δ)
    (hbad : max (Δ - 2 * 4 + 2) (Δ - 4 - 2 * j) < fval) :
    max ((Δ : ℤ) - 5) ((Δ : ℤ) - 3 - 2 * j) ≤ (fval : ℤ) := by
  have hm : ((max (Δ - 2 * 4 + 2) (Δ - 4 - 2 * j) : ℕ) : ℤ) =
      max ((Δ : ℤ) - 6) ((Δ : ℤ) - 4 - 2 * j) := by omega
  have hlt : max ((Δ : ℤ) - 6) ((Δ : ℤ) - 4 - 2 * j) < (fval : ℤ) := by
    rw [← hm, Int.ofNat_lt]; exact hbad
  omega

private lemma case2_beta_eq_d13 (Δ d j U_card : ℕ) (hd : d ≤ 2) (hU : U_card = 7 - d) :
    max ((Δ : ℤ) - 5) ((Δ : ℤ) - 3 - 2 * j) - ((U_card : ℤ) - 1) =
      betaStarZ 4 (Δ : ℤ) (d : ℤ) (j : ℤ) := by
  unfold betaStarZ betaIZ betaIIZ; omega

lemma case2_lowerZ_bound_d13 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 13 ≤ Δ)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    {d : ℕ} (hd2 : d ≤ 2) (hU : U.card = 7 - d)
    (hT : compHalfSum (edgeInducedGraph G C hC.1) U ≤ d)
    (δ δ₀ : ℕ) (hmode : (δ = 0 ∧ δ₀ = 0) ∨ (Δ = 13 ∧ δ = 1 ∧ δ₀ = 1) ∨ (14 ≤ Δ ∧ δ = Δ - 13 ∧ δ₀ = 0))
    (hC_low : 7 * (Δ - 3) + 1 ≤ C.card + δ)
    (L_U : List V) (hL_nd : L_U.Nodup) (hL_len : L_U.length = U.card)
    (hL_mem : ∀ x, x ∈ L_U ↔ x ∈ U)
    (hL_pair : L_U.Pairwise (fun x y => scoreF G C U Δ x ≤ scoreF G C U Δ y))
    {m : ℕ} (hm_lt : m < U.card) (j : ℕ) (hj : j ≤ m)
    (hbad : max (Δ - 2 * 4 + 2) (Δ - 4 - 2 * j) < scoreF G C U Δ (L_U[m - j]'(by omega))) :
    lowerZ 4 13 (δ₀ : ℤ) (d : ℤ) ((U.card - m : ℕ) : ℤ) (j : ℤ) ≤
      2 * ((complEdges G (L_U.take (m - j)).toFinset).card : ℤ) := by
  obtain ⟨hdisj, hun, _, hB_card⟩ := prefix_partition U L_U hL_nd hL_len hL_mem (p := m - j) (by omega)
  let S_star := (L_U.take (m - j)).toFinset
  let B_star := (L_U.drop (m - j)).toFinset
  let Mstar : ℤ := max ((Δ : ℤ) - 5) ((Δ : ℤ) - 3 - 2 * j)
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
    exact le_trans (case2_mstar_le_d13 hΔ hbad) (Int.ofNat_le.mpr hle_f)
  have hC_low' : (2 * 4 - 1) * (Δ - 4 + 1) + 1 ≤ C.card + δ := by
    have h7 : (2 * 4 - 1) * (Δ - 4 + 1) = 7 * (Δ - 3) := by congr 1; omega
    omega
  have hno3t := no3T_subset_compl_bound G (k := 4) (Δ := Δ) (by decide) (by omega)
    C hC U hdeg (d := d) (by omega) (by omega) hT δ hC_low' S_star B_star hdisj hun Mstar hB_M
  have hβ_eq := case2_beta_eq_d13 Δ d j U.card hd2 hU
  have hBC : (B_star.card : ℤ) = ((U.card - m : ℕ) : ℤ) + (j : ℤ) := by
    change ((L_U.drop (m - j)).toFinset.card : ℤ) = _
    rw [hB_card]
    have hN : U.card - (m - j) = (U.card - m) + j := by omega
    rw [hN, Nat.cast_add]
  rw [show Mstar - ((U.card : ℤ) - 1) = betaStarZ 4 (Δ : ℤ) (d : ℤ) (j : ℤ) from hβ_eq, hBC] at hno3t
  have hpos : 0 ≤ 2 * ((complEdges G B_star).card : ℤ) +
      2 * ∑ x ∈ S_star, (slackE G C U Δ x : ℤ) :=
    add_nonneg (Int.mul_nonneg (by decide) (Int.natCast_nonneg _))
      (Int.mul_nonneg (by decide) (Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _))
  have hlow_le : lowerZ 4 (Δ : ℤ) (δ : ℤ) (d : ℤ) ((U.card - m : ℕ) : ℤ) (j : ℤ) ≤
      2 * ((complEdges G S_star).card : ℤ) := by
    unfold lowerZ
    simp only [Nat.cast_ofNat] at hno3t
    omega
  have hmodeZ : ((δ : ℤ) = 0 ∧ (δ₀ : ℤ) = 0) ∨ ((Δ : ℤ) = 13 ∧ (δ : ℤ) = 1 ∧ (δ₀ : ℤ) = 1) ∨
      (14 ≤ (Δ : ℤ) ∧ (δ : ℤ) = (Δ : ℤ) - 13 ∧ (δ₀ : ℤ) = 0) := by
    rcases hmode with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨h14, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega, rfl⟩)
  have hsh := shift_d13_ge (Δ := (Δ : ℤ)) (δ := (δ : ℤ)) (δ₀ := (δ₀ : ℤ))
    (d := (d : ℤ)) (b := ((U.card - m : ℕ) : ℤ)) (j := (j : ℤ))
    (by omega) hmodeZ (by omega) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  exact le_trans hsh hlow_le

private lemma case2a_refute_d13 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {m d b j δ₀ : ℕ} (hδ₀ : δ₀ = 0 ∨ δ₀ = 1) (hd2 : d ≤ 2)
    (hb1 : 1 ≤ b) (hm2 : m ≤ 2) (hj : j ≤ m) (hm_eq : m = 7 - d - b) (hdb : d + b ≤ 7)
    (S_star : Finset V) (hS_card : S_star.card = m - j)
    (hlow0 : lowerZ 4 13 (δ₀ : ℤ) (d : ℤ) (b : ℤ) (j : ℤ) ≤
      2 * ((complEdges G S_star).card : ℤ)) : False := by
  have h20 := (lemma_case2a_d13 (δ₀ := (δ₀ : ℤ)) (d := (d : ℤ)) (b := (b : ℤ)) (j := (j : ℤ))
    (by rcases hδ₀ with rfl | rfl <;> simp) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)).2
  have h20N : 20 ≤ 2 * (complEdges G S_star).card := by
    have hZ : (20 : ℤ) ≤ 2 * ((complEdges G S_star).card : ℤ) := le_trans h20 hlow0
    rw [← Int.ofNat_le, Nat.cast_mul]; exact hZ
  have hS_cap := two_mul_inducedEdges_add_complEdges G S_star
  have hS2 : S_star.card ≤ 2 := by rw [hS_card]; omega
  have hS_prod : S_star.card * (S_star.card - 1) ≤ 2 :=
    le_trans (Nat.mul_le_mul hS2 (by omega : S_star.card - 1 ≤ 1)) (by decide)
  omega

private lemma case2b_refute_d13 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 13 ≤ Δ) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    {d b m j δ₀ : ℕ} (hδ₀ : δ₀ = 0 ∨ δ₀ = 1) (hd2 : d ≤ 2) (hU : U.card = 7 - d)
    (hb_eq : b = U.card - m) (hb1 : 1 ≤ b) (hm3 : 3 ≤ m) (hm_le : m ≤ U.card) (hj : j ≤ m)
    (L_U : List V) (hL_nd : L_U.Nodup) (hL_len : L_U.length = U.card) (hL_mem : ∀ x, x ∈ L_U ↔ x ∈ U)
    (hm_valid : IsStaircaseValid 4 Δ (scoreF G C U Δ) (fun i : Fin m => L_U[i.1]'(Nat.lt_of_lt_of_le i.isLt (hL_len ▸ hm_le))))
    (hlow0 : lowerZ 4 13 (δ₀ : ℤ) (d : ℤ) (b : ℤ) (j : ℤ) ≤
      2 * ((complEdges G (L_U.take (m - j)).toFinset).card : ℤ)) : False := by
  have hmL : m ≤ L_U.length := hL_len ▸ hm_le
  have hmj_m : m - j ≤ m := Nat.sub_le m j
  have hmj_L : m - j ≤ L_U.length := Nat.le_trans hmj_m hmL
  have hlen_m : (L_U.take m).length = m := List.length_take_of_le hmL
  have hlen_mj : (L_U.take (m - j)).length = m - j := List.length_take_of_le hmj_L
  let S_star := (L_U.take (m - j)).toFinset
  let S := (L_U.take m).toFinset
  have hS_sub_U : S ⊆ U := fun x hx => (hL_mem x).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  have hS_card : S.card = m := (List.toFinset_card_of_nodup hL_nd.take).trans hlen_m
  have hS_star_sub : S_star ⊆ S := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
    have him : i < m := Nat.lt_of_lt_of_le (hlen_mj ▸ hi) hmj_m
    rw [List.mem_toFinset, List.mem_iff_getElem]
    exact ⟨i, hlen_m.symm ▸ him, List.getElem_take.trans List.getElem_take.symm⟩
  have hmono : 2 * ((complEdges G S_star).card : ℤ) ≤ 2 * ((complEdges G S).card : ℤ) := by
    have h0 := Nat.mul_le_mul_left 2 (Finset.card_le_card (complEdges_subset_of_subset G hS_star_sub))
    rw [← Int.ofNat_le, Nat.cast_mul] at h0; exact h0
  have hm7 : m ≤ 7 := by omega
  have h74 := lemma_case2b_d13 (δ₀ := (δ₀ : ℤ)) (d := (d : ℤ)) (b := (b : ℤ)) (j := (j : ℤ))
    (by rcases hδ₀ with rfl | rfl <;> simp) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have hc0 : (((7 - m) * (m - 1) : ℕ) : ℤ) = ((d : ℤ) + (b : ℤ)) * (6 - (d : ℤ) - (b : ℤ)) := by
    rw [Nat.cast_mul]; congr 1 <;> omega
  have havg : (7 - m) * (m - 1) < 2 * (complEdges G S).card := by
    rw [← Int.ofNat_lt, hc0, Nat.cast_mul 2 _]
    have hlt : ((d : ℤ) + (b : ℤ)) * (6 - (d : ℤ) - (b : ℤ)) <
        lowerZ 4 13 (δ₀ : ℤ) (d : ℤ) (b : ℤ) (j : ℤ) := by omega
    exact lt_of_lt_of_le hlt (le_trans hlow0 hmono)
  let u : Fin m → V := fun i => L_U[i.1]'(Nat.lt_of_lt_of_le i.isLt hmL)
  have hu_mem : ∀ a : Fin m, u a ∈ S := fun a => List.mem_toFinset.mpr (by
    rw [List.mem_iff_getElem]; exact ⟨a.1, hlen_m.symm ▸ a.isLt, List.getElem_take⟩)
  have hu_inj : Function.Injective u := fun a b h =>
    Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp h)
  exact staircase_compl_contradiction_d13 G hΔ hC8 C hC U hdeg hm3 hm7
    S hS_sub_U hS_card u hu_mem hu_inj hm_valid havg

/-- **Case 2 (`b ≥ 1`) Maximal-Prefix Refutation (`k = 4, Δ ≥ 13`):** dispatches `m ≤ 2` vs `m ≥ 3`. -/
lemma smallT_case_b_pos_d13 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 13 ≤ Δ) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    {d : ℕ} (hd2 : d ≤ 2) (hU : U.card = 7 - d)
    (hT : compHalfSum (edgeInducedGraph G C hC.1) U ≤ d)
    (δ δ₀ : ℕ) (hmode : (δ = 0 ∧ δ₀ = 0) ∨ (Δ = 13 ∧ δ = 1 ∧ δ₀ = 1) ∨ (14 ≤ Δ ∧ δ = Δ - 13 ∧ δ₀ = 0))
    (hC_low : 7 * (Δ - 3) + 1 ≤ C.card + δ)
    (L_U : List V) (hL_nd : L_U.Nodup) (hL_len : L_U.length = U.card)
    (hL_mem : ∀ x, x ∈ L_U ↔ x ∈ U)
    (hL_pair : L_U.Pairwise (fun x y => scoreF G C U Δ x ≤ scoreF G C U Δ y))
    {m : ℕ} (hm_lt : m < U.card)
    (hm_valid : IsStaircaseValid 4 Δ (scoreF G C U Δ) (fun i : Fin m => L_U[i.1]'(Nat.lt_of_lt_of_le i.isLt (hL_len ▸ hm_lt.le))))
    (a₀ : Fin (m + 1))
    (ha₀_bad : max (Δ - 2 * 4 + 2) (Δ - 4 - 2 * (m - a₀.1)) <
      scoreF G C U Δ (L_U[a₀.1]'(Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le a₀.isLt (Nat.succ_le_of_lt hm_lt)) hL_len.symm.le))) :
    False := by
  let j := m - a₀.1
  have hj_le : j ≤ m := Nat.sub_le m a₀.1
  have hmj : m - j = a₀.1 := Nat.sub_sub_self (Nat.le_of_lt_succ a₀.isLt)
  have ha_len : a₀.1 < L_U.length :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le a₀.isLt (Nat.succ_le_of_lt hm_lt)) hL_len.symm.le
  have hmj_len : m - j < L_U.length := hmj.symm ▸ ha_len
  have hget : ∀ (i₁ i₂ : ℕ) (h₁ : i₁ < L_U.length) (h₂ : i₂ < L_U.length),
      i₁ = i₂ → L_U[i₁]'h₁ = L_U[i₂]'h₂ := fun _ _ _ _ h => by subst h; rfl
  have hbad' : max (Δ - 2 * 4 + 2) (Δ - 4 - 2 * j) < scoreF G C U Δ (L_U[m - j]'hmj_len) := by
    rw [hget (m - j) a₀.1 hmj_len ha_len hmj]; exact ha₀_bad
  have hlow0 := case2_lowerZ_bound_d13 G hΔ C hC U hdeg hd2 hU hT δ δ₀ hmode hC_low
    L_U hL_nd hL_len hL_mem hL_pair hm_lt j hj_le hbad'
  have hδ₀ : δ₀ = 0 ∨ δ₀ = 1 := by rcases hmode with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
  have hb1 : 1 ≤ U.card - m := Nat.sub_pos_of_lt hm_lt
  by_cases hm2 : m ≤ 2
  · have hSc := (prefix_partition U L_U hL_nd hL_len hL_mem (p := m - j)
      (Nat.le_trans (Nat.sub_le m j) hm_lt.le)).2.2.1
    have hm_eq : m = 7 - d - (U.card - m) := by
      have hm_leU : m ≤ U.card := hm_lt.le
      rw [hU] at hm_leU ⊢; exact (Nat.sub_sub_self hm_leU).symm
    exact case2a_refute_d13 G hδ₀ hd2 (b := U.card - m) hb1 hm2 hj_le hm_eq (by omega)
      (L_U.take (m - j)).toFinset hSc hlow0
  · exact case2b_refute_d13 G hΔ hC8 C hC U hdeg hδ₀ hd2 hU rfl hb1
      (Nat.lt_of_not_le hm2) hm_lt.le hj_le L_U hL_nd hL_len hL_mem hm_valid hlow0

end
end K4D13
