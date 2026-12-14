module

public import K4D11.Wall2_Case2_D11
public import K4D11.W70Graph

/-!
  `K4D11.Wall2_D11`: **Wall 2** at `Δ = 11` (cells `T ≤ 2`): `|U| ≤ 4` by the decomposition bound
  (`44 + 10 = 54`); `|U| = 7` is cell (7,0), `K4D11.w70_refute`; `|U| = 6` is the staircase-prefix
  argument of `K4D12.Wall2_D12` with the `Δ = 11`, `d = 1` arithmetic; `|U| = 5` is taken as the
  hypothesis `h5` (discharged by `K4D11.Cell52`). Native, Neon review pending.
-/

namespace K4D11

open SimpleGraph KGen KGLow K4D12

-- keep lint logs (which embed the absolute source path) out of the .olean, so cold replay is byte-identical
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

@[expose] public section

private lemma smallT_case_b0_d1_d11 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : Δ = 11) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    (hU : U.card = 6)
    (hT : compHalfSum (edgeInducedGraph G C hC.1) U ≤ 1)
    (u : Fin U.card → V) (hu_mem : ∀ a, u a ∈ U) (hu_inj : Function.Injective u)
    (hu_valid : IsStaircaseValid 4 Δ (scoreF G C U Δ) u)
    (hC_low : 7 * (Δ - 3) + 1 ≤ C.card) : False := by
  have hC_low' : (2 * 4 - 1) * (Δ - 4 + 1) + 1 ≤ C.card + 0 := by
    have h7 : (2 * 4 - 1) * (Δ - 4 + 1) = 7 * (Δ - 3) := by congr 1; omega
    omega
  have hmstr := no3T_master_ineq G (k := 4) (Δ := Δ) (by decide) (by omega) C hC U hdeg
    (d := 1) (by omega) (by omega) hT 0 hC_low'
  simp only [Nat.cast_ofNat] at hmstr
  have hbz : baseZ 4 (Δ : ℤ) 0 1 = 6 := by
    rw [show (Δ : ℤ) = 11 by omega]; exact baseZ_d11_1
  have hsum_nn : 0 ≤ ∑ x ∈ U, (slackE G C U Δ x : ℤ) :=
    Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  rw [Nat.cast_zero, Nat.cast_one, hbz] at hmstr
  have havg : (7 - U.card) * (U.card - 1) < 2 * (complEdges G U).card := by
    rw [hU]; omega
  exact stair_contra G (by omega) hC8 C hC U hdeg (by omega) (by omega)
    U Finset.Subset.rfl rfl u hu_mem hu_inj hu_valid havg

/-- `|U| = 6`, `T ≤ 1` at `Δ = 11`. -/
theorem wall2_U6_d11 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : Δ = 11) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    (hU6 : U.card = 6) (hT : compHalfSum (edgeInducedGraph G C hC.1) U ≤ 1)
    (hC_low : 7 * (Δ - 3) + 1 ≤ C.card) : False := by
  let d := 1
  have hU_eq : U.card = 7 - d := by omega
  let f : V → ℕ := scoreF G C U Δ
  let L_U : List V := sortRel (fun x y => f x ≤ f y) U.toList
  have hL_perm : List.Perm L_U U.toList := sortRel_perm _ _
  have hL_nd : L_U.Nodup := hL_perm.nodup_iff.mpr U.nodup_toList
  have hL_len : L_U.length = U.card := by rw [hL_perm.length_eq, Finset.length_toList]
  have hL_mem : ∀ x, x ∈ L_U ↔ x ∈ U := fun x => by rw [hL_perm.mem_iff, Finset.mem_toList]
  have hL_pair : L_U.Pairwise (fun x y => f x ≤ f y) :=
    sortRel_pairwise (fun x y => Nat.le_total (f x) (f y)) (fun _ _ _ => Nat.le_trans) _
  classical
  let IsPref : ℕ → Prop := fun m => ∃ hm : m ≤ U.card,
    IsStaircaseValid 4 Δ f (fun i : Fin m => L_U[i.1]'(by omega))
  have hPref0 : IsPref 0 := ⟨Nat.zero_le _, fun a => Fin.elim0 a⟩
  let m := Nat.findGreatest IsPref U.card
  have hm_spec : IsPref m := Nat.findGreatest_spec (P := IsPref) (Nat.zero_le U.card) hPref0
  have hm_le : m ≤ U.card := hm_spec.1
  have hm_valid : IsStaircaseValid 4 Δ f (fun i : Fin m => L_U[i.1]'(by omega)) := hm_spec.2
  by_cases hm_eq : m = U.card
  · let u : Fin U.card → V := fun i => L_U[i.1]'(by omega)
    have hu_mem : ∀ a : Fin U.card, u a ∈ U := fun a => (hL_mem _).mp (List.getElem_mem _)
    have hu_inj : Function.Injective u := fun a b h => Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp h)
    have hu_valid : IsStaircaseValid 4 Δ f u := fun a => by
      have h0 := hm_valid ⟨a.1, by omega⟩
      dsimp only [IsStaircaseValid, u] at h0 ⊢
      rwa [show m - 1 - a.1 = U.card - 1 - a.1 by rw [hm_eq]] at h0
    exact smallT_case_b0_d1_d11 G hΔ hC8 C hC U hdeg hU6 hT u hu_mem hu_inj hu_valid hC_low
  · have hm_lt : m < U.card := by omega
    have hm1_not : ¬ IsPref (m + 1) := fun h =>
      Nat.lt_irrefl m (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_findGreatest (by omega) h))
    have hex_bad : ∃ a₀ : Fin (m + 1),
        max (Δ - 2 * 4 + 2) (Δ - 4 - 2 * (m - a₀.1)) < f (L_U[a₀.1]'(by omega)) := by
      by_contra hall
      refine hm1_not ⟨by omega, fun a => ?_⟩
      have h1 : ¬ max (Δ - 2 * 4 + 2) (Δ - 4 - 2 * (m - a.1)) < f (L_U[a.1]'(by omega)) :=
        fun h => hall ⟨a, h⟩
      dsimp [IsStaircaseValid]
      exact Nat.le_of_not_lt h1
    obtain ⟨a₀, ha₀_bad⟩ := hex_bad
    exact smallT_case_b_pos_d11 G hΔ hC8 C hC U hdeg (d := 1) rfl hU_eq hT hC_low
      L_U hL_nd hL_len hL_mem hL_pair hm_lt hm_valid a₀ ha₀_bad

/-- **Wall 2 at `Δ = 11`:** refutes `|C| ≥ 57` whenever `T ≤ 2`, given cell `|U| = 5`. -/
theorem smallT_refute_d11 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ 11)
    (hUT : U.card + compHalfSum (edgeInducedGraph G C hC.1) U ≤ 7)
    (hT : compHalfSum (edgeInducedGraph G C hC.1) U ≤ 2)
    (hC_low : 57 ≤ C.card) (h5 : U.card = 5 → False) : False := by
  by_cases hU_small : U.card ≤ 4
  · have hdec := card_edgeFinset_le_of_decomp G C hC.1 U 11 hdeg
    have hUΔ : U.card * 11 ≤ 4 * 11 := Nat.mul_le_mul_right 11 hU_small
    rcases (by omega : compHalfSum (edgeInducedGraph G C hC.1) U = 0 ∨
        compHalfSum (edgeInducedGraph G C hC.1) U = 1 ∨
        compHalfSum (edgeInducedGraph G C hC.1) U = 2) with h | h | h <;>
      · rw [h] at hdec; omega
  by_cases hU7 : U.card = 7
  · exact w70_refute G hC8 C hC U hdeg hU7 (by omega) hC_low
  by_cases hU6 : U.card = 6
  · exact wall2_U6_d11 G rfl hC8 C hC U hdeg hU6 (by omega) (by omega)
  exact h5 (by omega)

end
end K4D11
