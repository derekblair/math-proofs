module

public import KGLow.Staircase_Realize
public import KGen.HamAvg

/-!
  #9a `KGLow.Staircase_Ham`: **Lemma 6.2** (`exists_simpleCycle_2k_of_strict_avg`),
  **Lemma 7.1** (`strict_deficit_refute`), and isolated `b = 0` staircase refutations
  (`PROOF_R1.md` §§6.2, 7.1, 7.2 Case 1).
-/

namespace KGLow

open SimpleGraph KGen

@[expose] public section

/-- **Lemma 6.2 (`Strict-Average HamAvg + CycleInterp`):** If `S` (`3 ≤ |S| = m ≤ 2k - 1`)
satisfies `2 * |E(F[S])| > (2k - 1 - m)(m - 1)`, then `(K_m, edgeWeight G u)` has a
simple cycle of length `L ≤ m` and weight `2 * k`. -/
theorem exists_simpleCycle_2k_of_strict_avg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {k m : ℕ} (hk : 3 ≤ k) (hm : 3 ≤ m) (hm_hi : m ≤ 2 * k - 1)
    (S : Finset V) (hS : S.card = m) (u : Fin m → V)
    (hu_mem : ∀ a : Fin m, u a ∈ S) (hu_inj : Function.Injective u)
    (havg : (2 * k - 1 - m) * (m - 1) < 2 * (complEdges G S).card) :
    ∃ (L : ℕ) (c : SimpleCycle m L), L ≤ m ∧ cycWt (edgeWeight G u) c = 2 * k := by
  let H_F : SimpleGraph (Fin m) :=
    { Adj := fun a b => a ≠ b ∧ ¬ G.Adj (u a) (u b)
      symm := ⟨fun _ _ ⟨hne, hn⟩ => ⟨hne.symm, fun h => hn h.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  let _ : DecidableRel H_F.Adj := fun a b => inferInstanceAs (Decidable (a ≠ b ∧ ¬ G.Adj (u a) (u b)))
  have hu_surj : Finset.univ.image u = S := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; exact hu_mem a
    · rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin, hS]
  have hHF_card : H_F.edgeFinset.card = (complEdges G S).card := by
    refine Finset.card_bij (fun e _ => Sym2.map u e) ?_ ?_ ?_
    · intro e he
      rcases e with ⟨a, b⟩
      have hadj : H_F.Adj a b := (H_F.mem_edgeFinset).mp he
      have hne : u a ≠ u b := hu_inj.ne hadj.1
      refine Finset.mem_sdiff.mpr ⟨mem_completeEdges.mpr ⟨?_, ?_⟩, ?_⟩
      · simpa [Sym2.mk_isDiag_iff] using hne
      · intro v hv; rcases Sym2.mem_iff.mp hv with rfl | rfl <;> exact hu_mem _
      · intro hIn
        exact hadj.2 (G.mem_edgeFinset.mp (Finset.mem_filter.mp hIn).1)
    · intro _ _ _ _ heq; exact Sym2.map.injective hu_inj heq
    · intro e he
      obtain ⟨hcomp, hnot⟩ := Finset.mem_sdiff.mp he
      obtain ⟨hnd, hall⟩ := mem_completeEdges.mp hcomp
      rcases e with ⟨x, y⟩
      have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using hnd
      have hxS : x ∈ Finset.univ.image u := hu_surj.symm ▸ hall x (Sym2.mem_mk_left x y)
      have hyS : y ∈ Finset.univ.image u := hu_surj.symm ▸ hall y (Sym2.mem_mk_right x y)
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hxS
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hyS
      refine ⟨s(a, b), (H_F.mem_edgeFinset).mpr ⟨fun h => hxy (congrArg u h), fun hadj => ?_⟩, rfl⟩
      exact hnot (Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj, hall⟩)
  have hwt_sum : ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, edgeWeight G u a b =
      m * (m - 1) + 2 * (complEdges G S).card := by
    rw [← hHF_card, ← sum_erase_weight_adj2 H_F]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => ?_
    have hba : a ≠ b := (Finset.mem_erase.mp hb).1.symm
    dsimp [edgeWeight, H_F]
    by_cases hadj : G.Adj (u a) (u b)
    · simp [hba, hadj]
    · simp [hba, hadj]
  have hm0 : 0 < m := by omega
  have hm2 : 2 ≤ m := by omega
  have hsum_gt : (m - 1) * (2 * k - 1) < ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, edgeWeight G u a b := by
    rw [hwt_sum]
    have hsplit : m * (m - 1) + (2 * k - 1 - m) * (m - 1) = (2 * k - 1) * (m - 1) := by
      rw [← Nat.add_mul, show m + (2 * k - 1 - m) = 2 * k - 1 by omega]
    rw [Nat.mul_comm (m - 1) (2 * k - 1)]
    omega
  have havg_eq := weighted_cycle_ham_avg hm2 hm0 (edgeWeight G u)
  have hfac : (m - 1) * (Nat.factorial m * (2 * k - 1)) <
      (m - 1) * ∑ π : Equiv.Perm (Fin m), hamWt hm0 (edgeWeight G u) π := by
    calc (m - 1) * (Nat.factorial m * (2 * k - 1))
        = Nat.factorial m * ((m - 1) * (2 * k - 1)) := by rw [Nat.mul_left_comm]
      _ < Nat.factorial m * ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, edgeWeight G u a b :=
          Nat.mul_lt_mul_of_pos_left hsum_gt (Nat.factorial_pos m)
      _ = (m - 1) * ∑ π : Equiv.Perm (Fin m), hamWt hm0 (edgeWeight G u) π := havg_eq.symm
  have htot : Fintype.card (Equiv.Perm (Fin m)) * (2 * k - 1) <
      ∑ π : Equiv.Perm (Fin m), hamWt hm0 (edgeWeight G u) π := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact Nat.lt_of_mul_lt_mul_left hfac
  have hpi : ∃ π₀ : Equiv.Perm (Fin m), 2 * k ≤ hamWt hm0 (edgeWeight G u) π₀ := by
    by_contra hnone
    have hle : ∀ π : Equiv.Perm (Fin m), hamWt hm0 (edgeWeight G u) π ≤ 2 * k - 1 := fun π =>
      Nat.le_pred_of_lt (Nat.lt_of_not_le fun h => hnone ⟨π, by omega⟩)
    have hbound : ∑ π : Equiv.Perm (Fin m), hamWt hm0 (edgeWeight G u) π ≤
        Fintype.card (Equiv.Perm (Fin m)) * (2 * k - 1) := by
      calc ∑ π : Equiv.Perm (Fin m), hamWt hm0 (edgeWeight G u) π
          ≤ ∑ _ : Equiv.Perm (Fin m), (2 * k - 1) := Finset.sum_le_sum fun π _ => hle π
        _ = Fintype.card (Equiv.Perm (Fin m)) * (2 * k - 1) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    omega
  obtain ⟨π₀, hπ₀⟩ := hpi
  exact even_weight_cycle_interpolation hm hk (edgeWeight G u) (edgeWeight_symm G u)
    (fun _ _ _ => edgeWeight_pos G u _ _) (edgeWeight_le_two G u) ⟨π₀, hπ₀⟩

lemma staircase_compl_contradiction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ m : ℕ} (hk : 3 ≤ k) (hΔ : 4 * k - 2 ≤ Δ) (hC2k : KGen.IsC2kFree G k)
    (C : Finset (Sym2 V)) (hC : KGen.CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    (hm : 3 ≤ m) (hm_hi : m ≤ 2 * k - 1)
    (S : Finset V) (hS_sub : S ⊆ U) (hS_card : S.card = m) (u : Fin m → V)
    (hu_mem : ∀ a : Fin m, u a ∈ S) (hu_inj : Function.Injective u)
    (hstair : IsStaircaseValid k Δ (scoreF G C U Δ) u)
    (havg : (2 * k - 1 - m) * (m - 1) < 2 * (complEdges G S).card) : False := by
  obtain ⟨L, c, _, hc_wt⟩ := exists_simpleCycle_2k_of_strict_avg G hk hm hm_hi S hS_card u hu_mem hu_inj havg
  exact c2k_of_staircase_simpleCycle_2k G hk hΔ hC2k C hC U hdeg hm u
    (fun a => hS_sub (hu_mem a)) hu_inj hstair c hc_wt

/-- **Lemma 7.1 (Strict-Deficit Refutation):** `|U| ≤ k - 1` and `T ≤ k - 2` refutes
`|C| + δ ≥ (2k - 1)(Δ - k + 1) + 1` for both `δ = 0` and `δ = Δ - threshR1 k`. -/
lemma strict_deficit_refute {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : threshR1 k ≤ Δ)
    (C : Finset (Sym2 V)) (hC : KGen.CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    (hU : U.card ≤ k - 1)
    (hT : KGen.compHalfSum (KGen.edgeInducedGraph G C hC.1) U ≤ k - 2)
    {δ : ℕ} (hδ : δ = 0 ∨ δ = Δ - threshR1 k)
    (hC_low : (2 * k - 1) * (Δ - k + 1) + 1 ≤ C.card + δ) : False := by
  have hdec := KGen.card_edgeFinset_le_of_decomp G C hC.1 U Δ hdeg
  have harith := lemma7_1_strict_deficit hk hΔ hT hU
  rcases hδ with rfl | rfl <;> omega

/-- Subcase 1a (`b = 0, d = 0`): forces `δ ≠ 0`, `|U| = 2k - 1`, `T = 0`, `|E(F)| = 0`. -/
lemma smallT_case_b0_d0 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : threshR1 k ≤ Δ) (hC2k : KGen.IsC2kFree G k)
    (C : Finset (Sym2 V)) (hC : KGen.CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    (hU : U.card = 2 * k - 1)
    (hT : KGen.compHalfSum (KGen.edgeInducedGraph G C hC.1) U = 0)
    (u : Fin U.card → V) (hu_mem : ∀ a, u a ∈ U) (hu_inj : Function.Injective u)
    (hu_valid : IsStaircaseValid k Δ (scoreF G C U Δ) u)
    (δ : ℕ) (hC_low : (2 * k - 1) * (Δ - k + 1) + 1 ≤ C.card + δ) :
    δ ≠ 0 ∧ (complEdges G U).card = 0 := by
  have hΔ4 : 4 * k - 2 ≤ Δ := Nat.le_trans (four_mul_sub_two_le_threshR1 hk) hΔ
  have hF0 : (complEdges G U).card = 0 := by
    by_contra hFpos
    have havg : (2 * k - 1 - U.card) * (U.card - 1) < 2 * (complEdges G U).card := by
      have h0 : 2 * k - 1 - U.card = 0 := by omega
      rw [h0, Nat.zero_mul]
      omega
    exact staircase_compl_contradiction G hk hΔ4 hC2k C hC U hdeg (by omega) (by omega)
      U Finset.Subset.rfl rfl u hu_mem hu_inj hu_valid havg
  refine ⟨fun hδ0 => ?_, hF0⟩
  have hmstr := no3T_master_ineq G hk (by omega) C hC U hdeg (d := 0) (by omega) (by omega)
    (by omega) δ hC_low
  have hbz : baseZ (k : ℤ) (Δ : ℤ) (0 : ℤ) (0 : ℤ) = 2 := by unfold baseZ; grind
  have hsum_nn : 0 ≤ ∑ x ∈ U, (slackE G C U Δ x : ℤ) :=
    Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  rw [hδ0, Nat.cast_zero, hbz, hF0, Nat.cast_zero] at hmstr
  omega

/-- Subcase 1b (`b = 0, 1 ≤ d ≤ k - 1`): always refutes via `b0_ham_margin` + `Staircase_Realize`. -/
lemma smallT_case_b0_d_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : threshR1 k ≤ Δ) (hC2k : KGen.IsC2kFree G k)
    (C : Finset (Sym2 V)) (hC : KGen.CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    {d : ℕ} (hd1 : 1 ≤ d) (hdk : d ≤ k - 1) (hU : U.card = 2 * k - 1 - d)
    (hT : KGen.compHalfSum (KGen.edgeInducedGraph G C hC.1) U ≤ d)
    (u : Fin U.card → V) (hu_mem : ∀ a, u a ∈ U) (hu_inj : Function.Injective u)
    (hu_valid : IsStaircaseValid k Δ (scoreF G C U Δ) u)
    (δ : ℕ) (hδ : δ = 0 ∨ δ = Δ - threshR1 k)
    (hC_low : (2 * k - 1) * (Δ - k + 1) + 1 ≤ C.card + δ) : False := by
  have hΔ4 : 4 * k - 2 ≤ Δ := Nat.le_trans (four_mul_sub_two_le_threshR1 hk) hΔ
  have hmstr := no3T_master_ineq G hk (by omega) C hC U hdeg hdk hU hT δ hC_low
  have hth : 4 * (k : ℤ) - 2 ≤ (threshR1 k : ℤ) := by
    have h0 := Int.ofNat_le.mpr (four_mul_sub_two_le_threshR1 hk)
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat] at h0
    exact h0
  have hb0 := b0_ham_margin (k := (k : ℤ)) (Δ₀ := (threshR1 k : ℤ)) (s := ((Δ - threshR1 k : ℕ) : ℤ))
    (Δ := (Δ : ℤ)) (δ := (δ : ℤ)) (d := (d : ℤ)) (by omega) hth (by omega)
    (by omega) (by omega) (by omega) (by rcases hδ with h | h <;> simp [h])
  have hsum_nn : 0 ≤ ∑ x ∈ U, (slackE G C U Δ x : ℤ) :=
    Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hltZ : (d : ℤ) * (2 * (k : ℤ) - 2 - (d : ℤ)) < 2 * ((complEdges G U).card : ℤ) := by omega
  have hcast : (((2 * k - 1 - U.card) * (U.card - 1) : ℕ) : ℤ) =
      (d : ℤ) * (2 * (k : ℤ) - 2 - (d : ℤ)) := by
    rw [Nat.cast_mul]; congr 1 <;> omega
  have havg : (2 * k - 1 - U.card) * (U.card - 1) < 2 * (complEdges G U).card := by
    rw [← Int.ofNat_lt, hcast, Nat.cast_mul, Nat.cast_ofNat]; exact hltZ
  exact staircase_compl_contradiction G hk hΔ4 hC2k C hC U hdeg (by omega) (by omega)
    U Finset.Subset.rfl rfl u hu_mem hu_inj hu_valid havg

end
end KGLow
