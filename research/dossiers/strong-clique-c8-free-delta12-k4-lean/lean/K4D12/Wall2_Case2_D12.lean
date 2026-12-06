module

public import K4D12.Wall2_Case2L_D12

/-!
  `K4D12.Wall2_Case2_D12`: Case 2 (`b ≥ 1`) of **Wall 2** at `Δ = 12`; adaptation of `K4D13.Wall2_D13` /
  `K4D13.Wall2_Case2_D13` with the `Δ = 12` arithmetic of `Arith_D12` (no shift from `13`) and
  the two equality cases W2-a (`w2a_refute`) and W2-b (`w2b_refute`). Native, Neon review pending.
-/

namespace K4D12

open SimpleGraph KGen KGLow

@[expose] public section

private lemma case2a_refute_d12 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {m d b j : ℕ} (hd2 : d ≤ 2)
    (hb1 : 1 ≤ b) (hm2 : m ≤ 2) (hj : j ≤ m) (hm_eq : m = 7 - d - b) (hdb : d + b ≤ 7)
    (S_star : Finset V) (hS_card : S_star.card = m - j)
    (hlow0 : lowerZ 4 12 0 (d : ℤ) (b : ℤ) (j : ℤ) ≤
      2 * ((complEdges G S_star).card : ℤ)) : False := by
  have h3 := arith2a_d12 d b j hd2 hb1 hdb (by omega) (by omega)
  have h3N : 3 ≤ 2 * (complEdges G S_star).card := by
    have hZ : (3 : ℤ) ≤ 2 * ((complEdges G S_star).card : ℤ) := le_trans h3 hlow0
    rw [← Int.ofNat_le, Nat.cast_mul]; exact hZ
  have hS_cap := two_mul_inducedEdges_add_complEdges G S_star
  have hS2 : S_star.card ≤ 2 := by rw [hS_card]; omega
  have hS_prod : S_star.card * (S_star.card - 1) ≤ 2 :=
    le_trans (Nat.mul_le_mul hS2 (by omega : S_star.card - 1 ≤ 1)) (by decide)
  omega

private lemma case2b_refute_d12 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : Δ = 12) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    {d b m j : ℕ} (hd2 : d ≤ 2) (hU : U.card = 7 - d)
    (hb_eq : b = U.card - m) (hb1 : 1 ≤ b) (hm3 : 3 ≤ m) (hm_le : m ≤ U.card) (hj : j ≤ m)
    (L_U : List V) (hL_nd : L_U.Nodup) (hL_len : L_U.length = U.card) (hL_mem : ∀ x, x ∈ L_U ↔ x ∈ U)
    (hm_valid : IsStaircaseValid 4 Δ (scoreF G C U Δ) (fun i : Fin m => L_U[i.1]'(Nat.lt_of_lt_of_le i.isLt (hL_len ▸ hm_le))))
    (hlow0 : lowerZ 4 12 0 (d : ℤ) (b : ℤ) (j : ℤ) ≤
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
  let u : Fin m → V := fun i => L_U[i.1]'(Nat.lt_of_lt_of_le i.isLt hmL)
  have hu_mem : ∀ a : Fin m, u a ∈ S := fun a => List.mem_toFinset.mpr (by
    rw [List.mem_iff_getElem]; exact ⟨a.1, hlen_m.symm ▸ a.isLt, List.getElem_take⟩)
  have hu_inj : Function.Injective u := fun a b h =>
    Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp h)
  by_cases hexc : d = 0 ∧ b = 2 ∧ j = 1
  · -- **W2-b**
    obtain ⟨rfl, rfl, rfl⟩ := hexc
    have hm5 : m = 5 := by omega
    subst hm5
    have h8 : (8 : ℤ) ≤ 2 * ((complEdges G S_star).card : ℤ) := by
      rw [← lowerZ_w2b]; exact hlow0
    have h4 : 4 ≤ (complEdges G S_star).card := by omega
    have hS4 : u 4 ∉ S_star := by
      intro h
      obtain ⟨i, hi, hieq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp h)
      rw [List.getElem_take] at hieq
      have := (List.Nodup.getElem_inj_iff hL_nd).mp hieq
      rw [hlen_mj] at hi
      simp at this; omega
    exact w2b_refute G (by omega) hC8 C hC U hdeg u S S_star hS_sub_U hS_card hu_mem hu_inj
      hm_valid hS_star_sub hS4 h4
  · have h74 := arith2b_d12 d b j hd2 hb1 (by omega) (by omega) hexc
    have hc0 : (((7 - m) * (m - 1) : ℕ) : ℤ) = ((d : ℤ) + (b : ℤ)) * (6 - (d : ℤ) - (b : ℤ)) := by
      rw [Nat.cast_mul]; congr 1 <;> omega
    have havg : (7 - m) * (m - 1) < 2 * (complEdges G S).card := by
      rw [← Int.ofNat_lt, hc0, Nat.cast_mul 2 _]
      exact lt_of_lt_of_le h74 (le_trans hlow0 hmono)
    exact stair_contra G (by omega) hC8 C hC U hdeg hm3 hm7
      S hS_sub_U hS_card u hu_mem hu_inj hm_valid havg

lemma smallT_case_b_pos_d12 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : Δ = 12) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    {d : ℕ} (hd2 : d ≤ 2) (hU : U.card = 7 - d)
    (hT : compHalfSum (edgeInducedGraph G C hC.1) U ≤ d)
    (hC_low : 7 * (Δ - 3) + 1 ≤ C.card)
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
  have hlow0 := case2_lowerZ_bound_d12 G hΔ C hC U hdeg hd2 hU hT hC_low
    L_U hL_nd hL_len hL_mem hL_pair hm_lt j hj_le hbad'
  rw [show (Δ : ℤ) = 12 by omega] at hlow0
  have hb1 : 1 ≤ U.card - m := Nat.sub_pos_of_lt hm_lt
  by_cases hm2 : m ≤ 2
  · have hSc := (prefix_partition U L_U hL_nd hL_len hL_mem (p := m - j)
      (Nat.le_trans (Nat.sub_le m j) hm_lt.le)).2.2.1
    have hm_eq : m = 7 - d - (U.card - m) := by
      have hm_leU : m ≤ U.card := hm_lt.le
      rw [hU] at hm_leU ⊢; exact (Nat.sub_sub_self hm_leU).symm
    exact case2a_refute_d12 G hd2 (b := U.card - m) hb1 hm2 hj_le hm_eq (by omega)
      (L_U.take (m - j)).toFinset hSc hlow0
  · exact case2b_refute_d12 G hΔ hC8 C hC U hdeg hd2 hU rfl hb1
      (Nat.lt_of_not_le hm2) hm_lt.le hj_le L_U hL_nd hL_len hL_mem hm_valid hlow0

end
end K4D12
