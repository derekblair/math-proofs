module

public import KGLow.Staircase_Case2

/-!
  #9 `KGLow.Staircase_Refute`: Maximal staircase-valid prefix wiring for Mode A1
  (`smallT_refute`) and Mode Stab (`smallT_extremal_structure`, `PROOF_R1.md` §7.2).
-/

namespace KGLow

open SimpleGraph KGen

@[expose] public section

private lemma smallT_core {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : threshR1 k ≤ Δ) (hC2k : KGen.IsC2kFree G k)
    (C : Finset (Sym2 V)) (hC : KGen.CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    (hUT : U.card + KGen.compHalfSum (KGen.edgeInducedGraph G C hC.1) U ≤ 2 * k - 1)
    (hT : KGen.compHalfSum (KGen.edgeInducedGraph G C hC.1) U ≤ k - 2)
    (δ : ℕ) (hδ : δ = 0 ∨ δ = Δ - threshR1 k)
    (hC_low : (2 * k - 1) * (Δ - k + 1) + 1 ≤ C.card + δ) :
    δ ≠ 0 ∧ U.card = 2 * k - 1 ∧
      KGen.compHalfSum (KGen.edgeInducedGraph G C hC.1) U = 0 ∧
      (complEdges G U).card = 0 := by
  by_cases hU_small : U.card ≤ k - 1
  · exact absurd (strict_deficit_refute G hk hΔ C hC U hdeg hU_small hT hδ hC_low) False.elim
  have hU_lo : k ≤ U.card := by omega
  have hU_hi : U.card ≤ 2 * k - 1 := by omega
  let d := 2 * k - 1 - U.card
  have hdk : d ≤ k - 1 := by omega
  have hU_eq : U.card = 2 * k - 1 - d := by omega
  have hT_le_d : KGen.compHalfSum (KGen.edgeInducedGraph G C hC.1) U ≤ d := by omega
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
    IsStaircaseValid k Δ f (fun i : Fin m => L_U[i.1]'(by omega))
  have hPref0 : IsPref 0 := ⟨Nat.zero_le _, fun a => Fin.elim0 a⟩
  let m := Nat.findGreatest IsPref U.card
  have hm_spec : IsPref m := Nat.findGreatest_spec (P := IsPref) (Nat.zero_le U.card) hPref0
  have hm_le : m ≤ U.card := hm_spec.1
  have hm_valid : IsStaircaseValid k Δ f (fun i : Fin m => L_U[i.1]'(by omega)) := hm_spec.2
  by_cases hm_eq : m = U.card
  · let u : Fin U.card → V := fun i => L_U[i.1]'(by omega)
    have hu_mem : ∀ a : Fin U.card, u a ∈ U := fun a => (hL_mem _).mp (List.getElem_mem _)
    have hu_inj : Function.Injective u := fun a b h => Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp h)
    have hu_valid : IsStaircaseValid k Δ f u := fun a => by
      have h0 := hm_valid ⟨a.1, by omega⟩
      dsimp only [IsStaircaseValid, u] at h0 ⊢
      rwa [show m - 1 - a.1 = U.card - 1 - a.1 by rw [hm_eq]] at h0
    by_cases hd0 : d = 0
    · have hU_2k : U.card = 2 * k - 1 := by omega
      have hT0 : KGen.compHalfSum (KGen.edgeInducedGraph G C hC.1) U = 0 := by omega
      obtain ⟨hδ0, hF0⟩ := smallT_case_b0_d0 G hk hΔ hC2k C hC U hdeg hU_2k hT0
        u hu_mem hu_inj hu_valid δ hC_low
      exact ⟨hδ0, hU_2k, hT0, hF0⟩
    · exact absurd (smallT_case_b0_d_pos G hk hΔ hC2k C hC U hdeg (by omega) hdk hU_eq hT_le_d
        u hu_mem hu_inj hu_valid δ hδ hC_low) False.elim
  · exfalso
    have hm_lt : m < U.card := by omega
    have hm1_not : ¬ IsPref (m + 1) := fun h =>
      Nat.lt_irrefl m (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_findGreatest (by omega) h))
    have hex_bad : ∃ a₀ : Fin (m + 1),
        max (Δ - 2 * k + 2) (Δ - k - 2 * (m - a₀.1)) < f (L_U[a₀.1]'(by omega)) := by
      by_contra hall
      refine hm1_not ⟨by omega, fun a => ?_⟩
      have h1 : ¬ max (Δ - 2 * k + 2) (Δ - k - 2 * (m - a.1)) < f (L_U[a.1]'(by omega)) :=
        fun h => hall ⟨a, h⟩
      dsimp [IsStaircaseValid]
      exact Nat.le_of_not_lt h1
    obtain ⟨a₀, ha₀_bad⟩ := hex_bad
    exact smallT_case_b_pos G hk hΔ hC2k C hC U hdeg hdk hU_eq hT_le_d δ hδ hC_low
      L_U hL_nd hL_len hL_mem hL_pair hm_lt hm_valid a₀ ha₀_bad

/-- **Wall 2 (Mode A1):** No strong clique of size `≥ (2k - 1)(Δ - k + 1) + 1` exists when `T ≤ k - 2`. -/
theorem smallT_refute {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : threshR1 k ≤ Δ) (hC2k : KGen.IsC2kFree G k)
    (C : Finset (Sym2 V)) (hC : KGen.CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    (hUT : U.card + KGen.compHalfSum (KGen.edgeInducedGraph G C hC.1) U ≤ 2 * k - 1)
    (hT : KGen.compHalfSum (KGen.edgeInducedGraph G C hC.1) U ≤ k - 2)
    (hC_low : (2 * k - 1) * (Δ - k + 1) + 1 ≤ C.card) : False :=
  (smallT_core G hk hΔ hC2k C hC U hdeg hUT hT 0 (Or.inl rfl) hC_low).1 rfl

/-- **Wall 2 (Mode Stab):** Under the stability hypothesis `|C| + (Δ - f(k)) ≥ (2k - 1)(Δ - k + 1) + 1`
with `T ≤ k - 2`, `U` must satisfy `|U| = 2k - 1`, `T = 0`, and `G[U]` is a clique `K_{2k - 1}`. -/
theorem smallT_extremal_structure {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : threshR1 k + 1 ≤ Δ) (hC2k : KGen.IsC2kFree G k)
    (C : Finset (Sym2 V)) (hC : KGen.CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    (hUT : U.card + KGen.compHalfSum (KGen.edgeInducedGraph G C hC.1) U ≤ 2 * k - 1)
    (hT : KGen.compHalfSum (KGen.edgeInducedGraph G C hC.1) U ≤ k - 2)
    (hC_low : (2 * k - 1) * (Δ - k + 1) + 1 ≤ C.card + (Δ - threshR1 k)) :
    U.card = 2 * k - 1 ∧
      KGen.compHalfSum (KGen.edgeInducedGraph G C hC.1) U = 0 ∧
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → G.Adj x y) := by
  obtain ⟨_, hU, hT0, hF0⟩ :=
    smallT_core G hk (by omega) hC2k C hC U hdeg hUT hT (Δ - threshR1 k) (Or.inr rfl) hC_low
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
end KGLow
