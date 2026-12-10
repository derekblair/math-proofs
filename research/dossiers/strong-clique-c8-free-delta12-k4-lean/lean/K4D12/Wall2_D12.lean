module

public import K4D12.Wall2_Case2_D12

/-!
  `K4D12.Wall2_D12`: **Wall 2** at `Δ = 12` (cells `T ≤ 2`): adaptation of `K4D13.Wall2_D13` /
  `K4D13.Wall2_Case2_D13` with the `Δ = 12` arithmetic of `Arith_D12` (no shift from `13`) and
  the two equality cases W2-a (`w2a_refute`) and W2-b (`w2b_refute`). Native, Neon review pending.
-/

namespace K4D12

open SimpleGraph KGen KGLow

@[expose] public section

private lemma smallT_case_b0_d0_d12 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : Δ = 12) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    (hU : U.card = 7) (hT : compHalfSum (edgeInducedGraph G C hC.1) U = 0)
    (u : Fin U.card → V) (hu_mem : ∀ a, u a ∈ U) (hu_inj : Function.Injective u)
    (hu_valid : IsStaircaseValid 4 Δ (scoreF G C U Δ) u)
    (hC_low : 7 * (Δ - 3) + 1 ≤ C.card) : False := by
  have hF0 : (complEdges G U).card = 0 := by
    by_contra hFpos
    have havg : (7 - U.card) * (U.card - 1) < 2 * (complEdges G U).card := by
      have h0 : 7 - U.card = 0 := by omega
      rw [h0, Nat.zero_mul]; omega
    exact stair_contra G (by omega) hC8 C hC U hdeg (by omega) (by omega)
      U Finset.Subset.rfl rfl u hu_mem hu_inj hu_valid havg
  have hC_low' : (2 * 4 - 1) * (Δ - 4 + 1) + 1 ≤ C.card + 0 := by
    have h7 : (2 * 4 - 1) * (Δ - 4 + 1) = 7 * (Δ - 3) := by congr 1; omega
    omega
  have hmstr := no3T_master_ineq G (k := 4) (Δ := Δ) (by decide) (by omega) C hC U hdeg
    (d := 0) (by omega) (by omega) (by omega) 0 hC_low'
  simp only [Nat.cast_ofNat] at hmstr
  have hbz : baseZ 4 (Δ : ℤ) 0 0 = 2 := by unfold baseZ; grind
  have hsum_nn : 0 ≤ ∑ x ∈ U, (slackE G C U Δ x : ℤ) :=
    Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  rw [Nat.cast_zero, hbz, hF0, Nat.cast_zero] at hmstr
  omega

private lemma smallT_case_b0_d_pos_d12 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : Δ = 12) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (hU : U.card = 7 - d)
    (hT : compHalfSum (edgeInducedGraph G C hC.1) U ≤ d)
    (u : Fin U.card → V) (hu_mem : ∀ a, u a ∈ U) (hu_inj : Function.Injective u)
    (hu_valid : IsStaircaseValid 4 Δ (scoreF G C U Δ) u)
    (hC_low : 7 * (Δ - 3) + 1 ≤ C.card) : False := by
  by_cases hd : d = 2
  · subst hd hΔ
    exact w2a_refute G hC8 C hC U hdeg hU hT (by omega) hU u hu_mem hu_inj hu_valid
  have hd1' : d = 1 := by omega
  subst hd1'
  have hC_low' : (2 * 4 - 1) * (Δ - 4 + 1) + 1 ≤ C.card + 0 := by
    have h7 : (2 * 4 - 1) * (Δ - 4 + 1) = 7 * (Δ - 3) := by congr 1; omega
    omega
  have hmstr := no3T_master_ineq G (k := 4) (Δ := Δ) (by decide) (by omega) C hC U hdeg
    (d := 1) (by omega) (by omega) hT 0 hC_low'
  simp only [Nat.cast_ofNat] at hmstr
  have hbz : baseZ 4 (Δ : ℤ) 0 1 = 8 := by
    rw [show (Δ : ℤ) = 12 by omega]; exact baseZ_d12_1
  have hsum_nn : 0 ≤ ∑ x ∈ U, (slackE G C U Δ x : ℤ) :=
    Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  rw [Nat.cast_zero, Nat.cast_one, hbz] at hmstr
  have havg : (7 - U.card) * (U.card - 1) < 2 * (complEdges G U).card := by
    rw [hU]; omega
  exact stair_contra G (by omega) hC8 C hC U hdeg (by omega) (by omega)
    U Finset.Subset.rfl rfl u hu_mem hu_inj hu_valid havg

/-- **Wall 2 at `Δ = 12`:** refutes `|C| ≥ 64` whenever `T ≤ 2`. -/
theorem smallT_refute_d12 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : Δ = 12) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    (hUT : U.card + compHalfSum (edgeInducedGraph G C hC.1) U ≤ 7)
    (hT : compHalfSum (edgeInducedGraph G C hC.1) U ≤ 2)
    (hC_low : 7 * (Δ - 3) + 1 ≤ C.card) : False := by
  by_cases hU_small : U.card ≤ 4
  · have hdec := card_edgeFinset_le_of_decomp G C hC.1 U Δ hdeg
    have hUΔ : U.card * Δ ≤ 4 * Δ := Nat.mul_le_mul_right Δ hU_small
    subst hΔ
    rcases (by omega : compHalfSum (edgeInducedGraph G C hC.1) U = 0 ∨
        compHalfSum (edgeInducedGraph G C hC.1) U = 1 ∨
        compHalfSum (edgeInducedGraph G C hC.1) U = 2) with h | h | h <;>
      · rw [h] at hdec; omega
  have hU_lo : 5 ≤ U.card := by omega
  have hU_hi : U.card ≤ 7 := by omega
  let d := 7 - U.card
  have hd2 : d ≤ 2 := by omega
  have hU_eq : U.card = 7 - d := by omega
  have hT_le_d : compHalfSum (edgeInducedGraph G C hC.1) U ≤ d := by omega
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
    by_cases hd0 : d = 0
    · have hU7 : U.card = 7 := by omega
      have hT0 : compHalfSum (edgeInducedGraph G C hC.1) U = 0 := by omega
      exact smallT_case_b0_d0_d12 G hΔ hC8 C hC U hdeg hU7 hT0 u hu_mem hu_inj hu_valid hC_low
    · exact smallT_case_b0_d_pos_d12 G hΔ hC8 C hC U hdeg (by omega) hd2 hU_eq hT_le_d
        u hu_mem hu_inj hu_valid hC_low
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
    exact smallT_case_b_pos_d12 G hΔ hC8 C hC U hdeg hd2 hU_eq hT_le_d hC_low
      L_U hL_nd hL_len hL_mem hL_pair hm_lt hm_valid a₀ ha₀_bad

end
end K4D12
