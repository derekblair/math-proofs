import MathProofs.StrongCliqueBound.KGLow.Staircase_Case2a
import MathProofs.StrongCliqueBound.KGLow.Staircase_Ham

/-!
  #9c2 `KGLow.Staircase_Case2b`: Subcase 2b (`m ≥ 3`) refutation via `case2_lemma74`
  and `staircase_compl_contradiction` (`E8` memory split).
-/

namespace KGLow

open SimpleGraph KGen

section

/-- **Case 2b (`m ≥ 3`) Refutation:** lifts `lowerZ` bound on `S_star` to `S` and invokes
`staircase_compl_contradiction`. -/
lemma case2b_refute {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : threshR1 k ≤ Δ) (hC2k : KGen.IsC2kFree G k)
    (C : Finset (Sym2 V)) (hC : CCKP43.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    {d b m j : ℕ} (hdk : d ≤ k - 1) (hU : U.card = 2 * k - 1 - d)
    (hb_eq : b = U.card - m) (hb1 : 1 ≤ b) (hm3 : 3 ≤ m) (hm_le : m ≤ U.card) (hj : j ≤ m)
    (L_U : List V) (hL_nd : L_U.Nodup) (hL_len : L_U.length = U.card) (hL_mem : ∀ x, x ∈ L_U ↔ x ∈ U)
    (hm_valid : IsStaircaseValid k Δ (scoreF G C U Δ) (fun i : Fin m => L_U[i.1]'(Nat.lt_of_lt_of_le i.isLt (hL_len ▸ hm_le))))
    (hlow0 : lowerZ (k : ℤ) (threshR1 k : ℤ) 0 (d : ℤ) (b : ℤ) (j : ℤ) ≤
      2 * ((complEdges G (L_U.take (m - j)).toFinset).card : ℤ)) : False := by
  have hΔ4 : 4 * k - 2 ≤ Δ := Nat.le_trans (four_mul_sub_two_le_threshR1 hk) hΔ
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
    rw [← Int.ofNat_le, Nat.cast_mul] at h0
    exact h0
  have hm1 : 1 ≤ m := Nat.le_trans (by decide : 1 ≤ 3) hm3
  have hm_2k : m ≤ 2 * k - 1 - d := hU ▸ hm_le
  have hb_2k : b = (2 * k - 1 - d) - m := hU ▸ hb_eq
  have hm_2k1 : m ≤ 2 * k - 1 := Nat.le_trans hm_2k (Nat.sub_le (2 * k - 1) d)
  have h74 := case2_lemma74 k d b m j hk hdk hb1 hm1 hm_2k hb_2k hj
  have havg : (2 * k - 1 - m) * (m - 1) < 2 * (complEdges G S).card := by
    rw [← Int.ofNat_lt, Nat.cast_mul 2 _]
    exact lt_of_lt_of_le h74 (le_trans hlow0 hmono)
  let u : Fin m → V := fun i => L_U[i.1]'(Nat.lt_of_lt_of_le i.isLt hmL)
  have hu_mem : ∀ a : Fin m, u a ∈ S := fun a => List.mem_toFinset.mpr (by
    rw [List.mem_iff_getElem]
    exact ⟨a.1, hlen_m.symm ▸ a.isLt, List.getElem_take⟩)
  have hu_inj : Function.Injective u := fun a b h =>
    Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp h)
  exact staircase_compl_contradiction G hk hΔ4 hC2k C hC U hdeg hm3 hm_2k1
    S hS_sub_U hS_card u hu_mem hu_inj hm_valid havg

end
end KGLow
