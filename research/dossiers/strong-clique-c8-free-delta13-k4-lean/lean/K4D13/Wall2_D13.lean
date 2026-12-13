module

public import K4D13.Wall2_Case2_D13

/-!
  #7b `K4D13.Wall2_D13`: Unified Wall 2 refutation and extremal-structure core for `k = 4, Δ ≥ 13`
  (**Proposition 6.4**: `smallT_refute_d13` for Mode A1, `smallT_extremal_structure_d13` for
  Modes Eq13 & Stab14, **E3** split).
-/

namespace K4D13

open SimpleGraph KGen KGLow

@[expose] public section

private lemma strict_deficit_refute_d13 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 13 ≤ Δ)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    (hU : U.card ≤ 4) (hT : compHalfSum (edgeInducedGraph G C hC.1) U ≤ 2)
    {δ δ₀ : ℕ} (hmode : (δ = 0 ∧ δ₀ = 0) ∨ (Δ = 13 ∧ δ = 1 ∧ δ₀ = 1) ∨ (14 ≤ Δ ∧ δ = Δ - 13 ∧ δ₀ = 0))
    (hC_low : 7 * (Δ - 3) + 1 ≤ C.card + δ) : False := by
  have hdec := card_edgeFinset_le_of_decomp G C hC.1 U Δ hdeg
  have harith := strict_deficit_d13 hΔ hT hU
  rcases hmode with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨h14, rfl, rfl⟩ <;> omega

private lemma smallT_case_b0_d0_d13 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 13 ≤ Δ) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    (hU : U.card = 7) (hT : compHalfSum (edgeInducedGraph G C hC.1) U = 0)
    (u : Fin U.card → V) (hu_mem : ∀ a, u a ∈ U) (hu_inj : Function.Injective u)
    (hu_valid : IsStaircaseValid 4 Δ (scoreF G C U Δ) u)
    (δ : ℕ) (hC_low : 7 * (Δ - 3) + 1 ≤ C.card + δ) :
    δ ≠ 0 ∧ (complEdges G U).card = 0 := by
  have hF0 : (complEdges G U).card = 0 := by
    by_contra hFpos
    have havg : (7 - U.card) * (U.card - 1) < 2 * (complEdges G U).card := by
      have h0 : 7 - U.card = 0 := by omega
      rw [h0, Nat.zero_mul]; omega
    exact staircase_compl_contradiction_d13 G hΔ hC8 C hC U hdeg (by omega) (by omega)
      U Finset.Subset.rfl rfl u hu_mem hu_inj hu_valid havg
  refine ⟨fun hδ0 => ?_, hF0⟩
  have hC_low' : (2 * 4 - 1) * (Δ - 4 + 1) + 1 ≤ C.card + δ := by
    have h7 : (2 * 4 - 1) * (Δ - 4 + 1) = 7 * (Δ - 3) := by congr 1; omega
    omega
  have hmstr := no3T_master_ineq G (k := 4) (Δ := Δ) (by decide) (by omega) C hC U hdeg
    (d := 0) (by omega) (by omega) (by omega) δ hC_low'
  simp only [Nat.cast_ofNat] at hmstr
  have hbz : baseZ 4 (Δ : ℤ) 0 0 = 2 := by unfold baseZ; grind
  have hsum_nn : 0 ≤ ∑ x ∈ U, (slackE G C U Δ x : ℤ) :=
    Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  rw [hδ0, Nat.cast_zero, hbz, hF0, Nat.cast_zero] at hmstr
  omega

private lemma smallT_case_b0_d_pos_d13 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 13 ≤ Δ) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (hU : U.card = 7 - d)
    (hT : compHalfSum (edgeInducedGraph G C hC.1) U ≤ d)
    (u : Fin U.card → V) (hu_mem : ∀ a, u a ∈ U) (hu_inj : Function.Injective u)
    (hu_valid : IsStaircaseValid 4 Δ (scoreF G C U Δ) u)
    (δ δ₀ : ℕ) (hmode : (δ = 0 ∧ δ₀ = 0) ∨ (Δ = 13 ∧ δ = 1 ∧ δ₀ = 1) ∨ (14 ≤ Δ ∧ δ = Δ - 13 ∧ δ₀ = 0))
    (hC_low : 7 * (Δ - 3) + 1 ≤ C.card + δ) : False := by
  have hC_low' : (2 * 4 - 1) * (Δ - 4 + 1) + 1 ≤ C.card + δ := by
    have h7 : (2 * 4 - 1) * (Δ - 4 + 1) = 7 * (Δ - 3) := by congr 1; omega
    omega
  have hmstr := no3T_master_ineq G (k := 4) (Δ := Δ) (by decide) (by omega) C hC U hdeg
    (d := d) (by omega) (by omega) hT δ hC_low'
  simp only [Nat.cast_ofNat] at hmstr
  have hmodeZ : (δ : ℤ) = 0 ∨ ((Δ : ℤ) = 13 ∧ (δ : ℤ) = 1) ∨ (14 ≤ (Δ : ℤ) ∧ (δ : ℤ) = (Δ : ℤ) - 13) := by
    rcases hmode with ⟨rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨h14, rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  have hb0 := b0_ham_margin_d13 (Δ := (Δ : ℤ)) (δ := (δ : ℤ)) (d := (d : ℤ))
    (by omega) hmodeZ (by omega) (by omega)
  have hsum_nn : 0 ≤ ∑ x ∈ U, (slackE G C U Δ x : ℤ) :=
    Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hltZ : (d : ℤ) * (6 - (d : ℤ)) < 2 * ((complEdges G U).card : ℤ) := by omega
  have hcast : (((7 - U.card) * (U.card - 1) : ℕ) : ℤ) = (d : ℤ) * (6 - (d : ℤ)) := by
    rw [Nat.cast_mul]; congr 1 <;> omega
  have havg : (7 - U.card) * (U.card - 1) < 2 * (complEdges G U).card := by
    rw [← Int.ofNat_lt, hcast, Nat.cast_mul, Nat.cast_ofNat]; exact hltZ
  exact staircase_compl_contradiction_d13 G hΔ hC8 C hC U hdeg (by omega) (by omega)
    U Finset.Subset.rfl rfl u hu_mem hu_inj hu_valid havg

/-- **Proposition 6.4 (`Wall 2` Core, `k = 4, Δ ≥ 13`):** Unified across Mode A1, Eq13, and Stab14. -/
private lemma smallT_core_d13 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 13 ≤ Δ) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    (hUT : U.card + compHalfSum (edgeInducedGraph G C hC.1) U ≤ 7)
    (hT : compHalfSum (edgeInducedGraph G C hC.1) U ≤ 2)
    (δ δ₀ : ℕ) (hmode : (δ = 0 ∧ δ₀ = 0) ∨ (Δ = 13 ∧ δ = 1 ∧ δ₀ = 1) ∨ (14 ≤ Δ ∧ δ = Δ - 13 ∧ δ₀ = 0))
    (hC_low : 7 * (Δ - 3) + 1 ≤ C.card + δ) :
    δ ≠ 0 ∧ U.card = 7 ∧
      compHalfSum (edgeInducedGraph G C hC.1) U = 0 ∧
      (complEdges G U).card = 0 := by
  by_cases hU_small : U.card ≤ 4
  · exact absurd (strict_deficit_refute_d13 G hΔ C hC U hdeg hU_small hT hmode hC_low) False.elim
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
      obtain ⟨hδ0, hF0⟩ := smallT_case_b0_d0_d13 G hΔ hC8 C hC U hdeg hU7 hT0
        u hu_mem hu_inj hu_valid δ hC_low
      exact ⟨hδ0, hU7, hT0, hF0⟩
    · exact absurd (smallT_case_b0_d_pos_d13 G hΔ hC8 C hC U hdeg (by omega) hd2 hU_eq hT_le_d
        u hu_mem hu_inj hu_valid δ δ₀ hmode hC_low) False.elim
  · exfalso
    have hm_lt : m < U.card := by omega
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
    exact smallT_case_b_pos_d13 G hΔ hC8 C hC U hdeg hd2 hU_eq hT_le_d δ δ₀ hmode hC_low
      L_U hL_nd hL_len hL_mem hL_pair hm_lt hm_valid a₀ ha₀_bad

/-- **Wall 2 (Mode A1, `k = 4, Δ ≥ 13`):** Refutes `|C| ≥ 7(Δ - 3) + 1` whenever `T ≤ 2`. -/
theorem smallT_refute_d13 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 13 ≤ Δ) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    (hUT : U.card + compHalfSum (edgeInducedGraph G C hC.1) U ≤ 7)
    (hT : compHalfSum (edgeInducedGraph G C hC.1) U ≤ 2)
    (hC_low : 7 * (Δ - 3) + 1 ≤ C.card) : False :=
  (smallT_core_d13 G hΔ hC8 C hC U hdeg hUT hT 0 0 (Or.inl ⟨rfl, rfl⟩) hC_low).1 rfl

/-- **Wall 2 (Modes Eq13 & Stab14, `k = 4, Δ ≥ 13`):** Forces `|U| = 7`, `T = 0`, and `G[U] = K_7`. -/
theorem smallT_extremal_structure_d13 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 13 ≤ Δ) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    (hUT : U.card + compHalfSum (edgeInducedGraph G C hC.1) U ≤ 7)
    (hT : compHalfSum (edgeInducedGraph G C hC.1) U ≤ 2)
    {δ : ℕ} (hmode : (Δ = 13 ∧ δ = 1) ∨ (14 ≤ Δ ∧ δ = Δ - 13))
    (hC_low : 7 * (Δ - 3) + 1 ≤ C.card + δ) :
    U.card = 7 ∧
      compHalfSum (edgeInducedGraph G C hC.1) U = 0 ∧
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → G.Adj x y) := by
  have hcore : ∃ δ₀ : ℕ, (δ = 0 ∧ δ₀ = 0) ∨ (Δ = 13 ∧ δ = 1 ∧ δ₀ = 1) ∨
      (14 ≤ Δ ∧ δ = Δ - 13 ∧ δ₀ = 0) := by
    rcases hmode with ⟨h13, h1⟩ | ⟨h14, hsub⟩
    · exact ⟨1, Or.inr (Or.inl ⟨h13, h1, rfl⟩)⟩
    · exact ⟨0, Or.inr (Or.inr ⟨h14, hsub, rfl⟩)⟩
  obtain ⟨δ₀, hmode'⟩ := hcore
  obtain ⟨_, hU, hT0, hF0⟩ := smallT_core_d13 G hΔ hC8 C hC U hdeg hUT hT δ δ₀ hmode' hC_low
  refine ⟨hU, hT0, fun x hx y hy hxy => ?_⟩
  by_contra hnadj
  have hmem : s(x, y) ∈ complEdges G U := by
    refine Finset.mem_sdiff.mpr ⟨mem_completeEdges.mpr ⟨?_, ?_⟩, ?_⟩
    · simp [Sym2.mk_isDiag_iff, hxy]
    · intro v hv; rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
    · intro hIn; exact hnadj (G.mem_edgeFinset.mp (Finset.mem_filter.mp hIn).1)
  have hpos := Finset.card_pos.mpr ⟨s(x, y), hmem⟩
  omega

end
end K4D13
