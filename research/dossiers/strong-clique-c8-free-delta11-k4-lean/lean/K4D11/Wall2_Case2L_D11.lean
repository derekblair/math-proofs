module

public import K4D12.W2Special
public import K4D11.Arith_D11

/-!
  `K4D11.Wall2_Case2L_D11`: Case-2 lower bound (`b ≥ 1`) of **Wall 2** at `Δ = 11` (copy of `K4D12.Wall2_Case2L_D12`); adaptation of `K4D13.Wall2_D13` /
  `K4D13.Wall2_Case2_D13` with the `Δ = 11` arithmetic of `K4D11.Arith_D11` (only `d = 1` is
  used at `Δ = 11`; `d = 0` is W70 and `d = 2` is cell (5,·)). Native, Neon review pending.
-/

namespace K4D11

open SimpleGraph KGen KGLow K4D12

-- keep lint logs (which embed the absolute source path) out of the .olean, so cold replay is byte-identical
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

@[expose] public section

private lemma case2_mstar_le_d11 {Δ j fval : ℕ} (hΔ : Δ = 11)
    (hbad : max (Δ - 2 * 4 + 2) (Δ - 4 - 2 * j) < fval) :
    max ((Δ : ℤ) - 5) ((Δ : ℤ) - 3 - 2 * j) ≤ (fval : ℤ) := by
  have hm : ((max (Δ - 2 * 4 + 2) (Δ - 4 - 2 * j) : ℕ) : ℤ) =
      max ((Δ : ℤ) - 6) ((Δ : ℤ) - 4 - 2 * j) := by omega
  have hlt : max ((Δ : ℤ) - 6) ((Δ : ℤ) - 4 - 2 * j) < (fval : ℤ) := by
    rw [← hm, Int.ofNat_lt]; exact hbad
  omega

private lemma case2_beta_eq_d11 (Δ d j U_card : ℕ) (hd : d ≤ 2) (hU : U_card = 7 - d) :
    max ((Δ : ℤ) - 5) ((Δ : ℤ) - 3 - 2 * j) - ((U_card : ℤ) - 1) =
      betaStarZ 4 (Δ : ℤ) (d : ℤ) (j : ℤ) := by
  unfold betaStarZ betaIZ betaIIZ; omega

lemma case2_lowerZ_bound_d11 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : Δ = 11)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    {d : ℕ} (hd2 : d ≤ 2) (hU : U.card = 7 - d)
    (hT : compHalfSum (edgeInducedGraph G C hC.1) U ≤ d)
    (hC_low : 7 * (Δ - 3) + 1 ≤ C.card)
    (L_U : List V) (hL_nd : L_U.Nodup) (hL_len : L_U.length = U.card)
    (hL_mem : ∀ x, x ∈ L_U ↔ x ∈ U)
    (hL_pair : L_U.Pairwise (fun x y => scoreF G C U Δ x ≤ scoreF G C U Δ y))
    {m : ℕ} (hm_lt : m < U.card) (j : ℕ) (hj : j ≤ m)
    (hbad : max (Δ - 2 * 4 + 2) (Δ - 4 - 2 * j) < scoreF G C U Δ (L_U[m - j]'(by omega))) :
    lowerZ 4 (Δ : ℤ) 0 (d : ℤ) ((U.card - m : ℕ) : ℤ) (j : ℤ) ≤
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
    exact le_trans (case2_mstar_le_d11 hΔ hbad) (Int.ofNat_le.mpr hle_f)
  have hC_low' : (2 * 4 - 1) * (Δ - 4 + 1) + 1 ≤ C.card + 0 := by
    have h7 : (2 * 4 - 1) * (Δ - 4 + 1) = 7 * (Δ - 3) := by congr 1; omega
    omega
  have hno3t := no3T_subset_compl_bound G (k := 4) (Δ := Δ) (by decide) (by omega)
    C hC U hdeg (d := d) (by omega) (by omega) hT 0 hC_low' S_star B_star hdisj hun Mstar hB_M
  have hβ_eq := case2_beta_eq_d11 Δ d j U.card hd2 hU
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
  have hSS : (complEdges G S_star).card = (complEdges G (L_U.take (m - j)).toFinset).card := rfl
  unfold lowerZ
  simp only [Nat.cast_ofNat, Nat.cast_zero] at hno3t
  omega

end
end K4D11
