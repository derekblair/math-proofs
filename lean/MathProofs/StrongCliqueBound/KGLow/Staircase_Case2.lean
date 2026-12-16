import MathProofs.StrongCliqueBound.KGLow.Staircase_Case2b
import MathProofs.StrongCliqueBound.KGLow.Staircase_Case2Lower

/-!
  #9c3 `KGLow.Staircase_Case2`: Case 2 (`b ≥ 1`) dispatch connecting `case2_lowerZ_bound`
  with `case2a_refute` (`m ≤ 2`) and `case2b_refute` (`m ≥ 3`) (`E8` split).
-/

namespace KGLow

open SimpleGraph KGen

section

/-- **Case 2 (`b ≥ 1`) Maximal-Prefix Refutation:** dispatches `m ≤ 2` vs `m ≥ 3`. -/
lemma smallT_case_b_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : threshR1 k ≤ Δ) (hC2k : KGen.IsC2kFree G k)
    (C : Finset (Sym2 V)) (hC : CCKP43.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    {d : ℕ} (hdk : d ≤ k - 1) (hU : U.card = 2 * k - 1 - d)
    (hT : KGen.compHalfSum (KGen.edgeInducedGraph G C hC.1) U ≤ d)
    (δ : ℕ) (hδ : δ = 0 ∨ δ = Δ - threshR1 k)
    (hC_low : (2 * k - 1) * (Δ - k + 1) + 1 ≤ C.card + δ)
    (L_U : List V) (hL_nd : L_U.Nodup) (hL_len : L_U.length = U.card)
    (hL_mem : ∀ x, x ∈ L_U ↔ x ∈ U)
    (hL_pair : L_U.Pairwise (fun x y => scoreF G C U Δ x ≤ scoreF G C U Δ y))
    {m : ℕ} (hm_lt : m < U.card)
    (hm_valid : IsStaircaseValid k Δ (scoreF G C U Δ) (fun i : Fin m => L_U[i.1]'(Nat.lt_of_lt_of_le i.isLt (hL_len ▸ hm_lt.le))))
    (a₀ : Fin (m + 1))
    (ha₀_bad : max (Δ - 2 * k + 2) (Δ - k - 2 * (m - a₀.1)) <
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
  have hbad' : max (Δ - 2 * k + 2) (Δ - k - 2 * j) < scoreF G C U Δ (L_U[m - j]'hmj_len) := by
    rw [hget (m - j) a₀.1 hmj_len ha_len hmj]
    exact ha₀_bad
  have hlow0 := case2_lowerZ_bound G hk hΔ C hC U hdeg hdk hU hT δ hδ hC_low
    L_U hL_nd hL_len hL_mem hL_pair hm_lt j hj_le hbad'
  have hb1 : 1 ≤ U.card - m := Nat.sub_pos_of_lt hm_lt
  by_cases hm2 : m ≤ 2
  · have hSc := (prefix_partition U L_U hL_nd hL_len hL_mem (p := m - j)
      (Nat.le_trans (Nat.sub_le m j) hm_lt.le)).2.2.1
    have hm_eq : m = 2 * k - 1 - d - (U.card - m) := by
      have hm_leU : m ≤ U.card := hm_lt.le
      rw [hU] at hm_leU ⊢; exact (Nat.sub_sub_self hm_leU).symm
    exact case2a_refute G hk hdk (b := U.card - m) hb1 (hU ▸ Nat.sub_le U.card m) hm2 hj_le
      hm_eq (L_U.take (m - j)).toFinset hSc hlow0
  · exact case2b_refute G hk hΔ hC2k C hC U hdeg hdk hU rfl hb1
      (Nat.lt_of_not_le hm2) hm_lt.le hj_le L_U hL_nd hL_len hL_mem hm_valid hlow0

end
end KGLow
