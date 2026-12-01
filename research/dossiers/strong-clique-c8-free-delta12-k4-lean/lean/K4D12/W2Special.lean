module

public import K4D12.Star5
public import K4D12.W2aCyc
public import K4D12.Wall1_D12
public import K4D12.Arith_D12
public import K4D13.Wall2_D13

/-!
  `K4D12.W2Special`: the two Wall-2 equality cases at `Δ = 12` (`PROOF_K4D12.md` §4):
  `w2b_refute` (|U| = 7, T = 0, b = 2, j = 1) and `w2a_refute` (|U| = 5, T ≤ 2, b = 0),
  using Lemma 4.1 (`star5`), `Staircase_Realize_Low`, and the direct W2-a accounting.
  Native, Neon review pending.
-/

namespace K4D12

open SimpleGraph KGen KGLow

@[expose] public section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `#226` strict-average route, valid for `2k = 8 ≤ Δ`. -/
lemma stair_contra (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ m : ℕ} (hΔ : 8 ≤ Δ) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ)
    (hm : 3 ≤ m) (hm_hi : m ≤ 7)
    (S : Finset V) (hS_sub : S ⊆ U) (hS_card : S.card = m) (u : Fin m → V)
    (hu_mem : ∀ a : Fin m, u a ∈ S) (hu_inj : Function.Injective u)
    (hstair : IsStaircaseValid 4 Δ (scoreF G C U Δ) u)
    (havg : (7 - m) * (m - 1) < 2 * (complEdges G S).card) : False := by
  obtain ⟨L, c, _, hc_wt⟩ := exists_simpleCycle_2k_of_strict_avg G (k := 4) (by decide)
    hm (by omega) S hS_card u hu_mem hu_inj (by simpa using havg)
  exact K4D13.c2k_of_staircase_simpleCycle_2k_low G (k := 4) (by decide) (by omega : 2 * 4 ≤ Δ)
    hC8 C hC U hdeg hm u (fun a => hS_sub (hu_mem a)) hu_inj hstair c hc_wt

/-- A weight-8 cycle on a staircase-valid 5-prefix is impossible. -/
lemma cyc_contra (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 8 ≤ Δ)
    (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ) (u : Fin 5 → V)
    (hu_mem : ∀ a, u a ∈ U) (hu_inj : Function.Injective u)
    (hstair : IsStaircaseValid 4 Δ (scoreF G C U Δ) u)
    (h : ∃ (L : ℕ) (c : SimpleCycle 5 L), cycWt (edgeWeight G u) c = 8) : False := by
  obtain ⟨L, c, hc⟩ := h
  exact K4D13.c2k_of_staircase_simpleCycle_2k_low G (k := 4) (by decide) (by omega : 2 * 4 ≤ Δ)
    hC8 C hC U hdeg (by decide) u hu_mem hu_inj hstair c hc

omit [Fintype V] in
lemma surj_of_card (u : Fin 5 → V) (S : Finset V) (hu_mem : ∀ a, u a ∈ S)
    (hu_inj : Function.Injective u) (hS : S.card = 5) : ∀ w ∈ S, ∃ k, u k = w := by
  have hu_surj : Finset.univ.image u = S := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; exact hu_mem a
    · rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin, hS]
  intro w hw
  rw [← hu_surj] at hw
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hw
  exact ⟨k, hk⟩

/-- `|E(F)| = |complEdges G S|` for a bijection `u : Fin 5 → S`. -/
lemma fg_card (G : SimpleGraph V) [DecidableRel G.Adj] (u : Fin 5 → V) (S : Finset V)
    (hu_mem : ∀ a, u a ∈ S) (hu_inj : Function.Injective u) (hS : S.card = 5) :
    (FG G u).edgeFinset.card = (complEdges G S).card := by
  have hsurj := surj_of_card u S hu_mem hu_inj hS
  refine Finset.card_bij (fun e _ => Sym2.map u e) ?_ ?_ ?_
  · intro e he
    rcases e with ⟨a, b⟩
    have hadj : (FG G u).Adj a b := ((FG G u).mem_edgeFinset).mp he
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
    obtain ⟨a, rfl⟩ := hsurj x (hall x (Sym2.mem_mk_left x y))
    obtain ⟨b, rfl⟩ := hsurj y (hall y (Sym2.mem_mk_right _ y))
    refine ⟨s(a, b), ((FG G u).mem_edgeFinset).mpr ⟨fun h => hxy (congrArg u h), fun hadj => ?_⟩, rfl⟩
    exact hnot (Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj, hall⟩)

/-- **W2-b** (`|U| = 7`, `T = 0`, staircase-valid 5-prefix `S`, `S*` its first four vertices,
`2 |F[S*]| ≥ 8`): a `C₈` appears. -/
theorem w2b_refute (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 8 ≤ Δ)
    (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ Δ) (u : Fin 5 → V)
    (S Sstar : Finset V) (hSU : S ⊆ U) (hS : S.card = 5) (hu_mem : ∀ a, u a ∈ S)
    (hu_inj : Function.Injective u) (hstair : IsStaircaseValid 4 Δ (scoreF G C U Δ) u)
    (hsub : Sstar ⊆ S) (hS4 : u 4 ∉ Sstar) (h4 : 4 ≤ (complEdges G Sstar).card) : False := by
  have hF5 : (complEdges G S).card ≤ 4 := by
    by_contra h
    exact stair_contra G hΔ hC8 C hC U hdeg (by decide : 3 ≤ 5) (by decide) S hSU hS u hu_mem
      hu_inj hstair (by omega)
  have hsubF := complEdges_subset_of_subset G hsub
  have heq : complEdges G Sstar = complEdges G S :=
    Finset.eq_of_subset_of_card_le hsubF (le_trans hF5 h4)
  have hiso : ∀ i : Fin 5, i ≠ 4 → G.Adj (u i) (u 4) := by
    intro i hi
    by_contra hn
    have hmem : s(u i, u 4) ∈ complEdges G S := by
      refine Finset.mem_sdiff.mpr ⟨mem_completeEdges.mpr ⟨?_, ?_⟩, ?_⟩
      · simpa [Sym2.mk_isDiag_iff] using hu_inj.ne hi
      · intro v hv; rcases Sym2.mem_iff.mp hv with rfl | rfl <;> exact hu_mem _
      · intro hIn; exact hn (G.mem_edgeFinset.mp (Finset.mem_filter.mp hIn).1)
    rw [← heq] at hmem
    exact hS4 ((mem_completeEdges.mp (Finset.mem_sdiff.mp hmem).1).2 _ (Sym2.mem_mk_right _ _))
  have hE : 4 ≤ (FG G u).edgeFinset.card := by
    rw [fg_card G u S hu_mem hu_inj hS, ← heq]; exact h4
  rcases star5 G u hE with hcyc | ⟨z, hz⟩
  · exact cyc_contra G hΔ hC8 C hC U hdeg u (fun a => hSU (hu_mem a)) hu_inj hstair hcyc
  · by_cases hz4 : z = 4
    · subst hz4
      exact ((hz 0 4 (by decide)).mpr (Or.inr rfl)) (hiso 0 (by decide))
    · exact ((hz z 4 hz4).mpr (Or.inl rfl)) (hiso z hz4)

/-- **W2-a** (`|U| = 5`, `T ≤ 2`, `U` fully staircase-valid, `Δ = 12`): `|C| ≥ 64` is impossible. -/
theorem w2a_refute (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ 12)
    (hU : U.card = 5) (hT : compHalfSum (edgeInducedGraph G C hC.1) U ≤ 2)
    (hC_low : 64 ≤ C.card)
    {m : ℕ} (hm : m = 5) (u : Fin m → V) (hu_mem : ∀ a, u a ∈ U)
    (hu_inj : Function.Injective u) (hstair : IsStaircaseValid 4 12 (scoreF G C U 12) u) :
    False := by
  subst hm
  have hpart1 : (C.filter fun e => ∃ v ∈ e, v ∈ U).card +
      (C.filter fun e => ∀ v ∈ e, v ∉ U).card = C.card := by
    have hneg : C.filter (fun e => ¬ ∃ v ∈ e, v ∈ U) = C.filter fun e => ∀ v ∈ e, v ∉ U := by
      ext e; simp
    rw [← hneg]
    exact Finset.card_filter_add_card_filter_not (s := C) (p := fun e => ∃ v ∈ e, v ∈ U)
  have hpart2 := K4D13.card_Cin_add_Ccross_eq_hit C U
  have hcross := K4D13.card_cross_eq_sum_extNbrs C U
  have hCin_le : (C.filter fun e => ∀ v ∈ e, v ∈ U) ⊆ inducedEdges G U := fun e he => by
    obtain ⟨heC, hall⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr (hC.1 e heC), hall⟩
  have hsum : ∑ x ∈ U, ((extNbrs C U x).card + degInU G U x + slackE G C U 12 x) = 60 := by
    calc ∑ x ∈ U, ((extNbrs C U x).card + degInU G U x + slackE G C U 12 x)
        = ∑ x ∈ U, ((extNbrs C U x).card + scoreF G C U 12 x) :=
          Finset.sum_congr rfl fun x _ => by unfold scoreF; omega
      _ = ∑ _x ∈ U, 12 := Finset.sum_congr rfl fun x hx =>
          card_extNbrs_add_scoreF_eq G C hC.1 U 12 (hdeg x hx)
      _ = 60 := by simp [hU]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← two_mul_inducedEdges_eq_sum_degInU,
    ← hcross] at hsum
  have hIF := two_mul_inducedEdges_add_complEdges G U
  rw [hU] at hIF
  have hout : (C.filter fun e => ∀ v ∈ e, v ∉ U).card ≤ 10 := by
    have h1 := card_filter_avoid_le_delGraph G C hC.1 U
    have h2 := card_delGraph_edges_le_hD12 G hC8 C hC.1 U (by omega)
    have h3 : h_D12 (compHalfSum (edgeInducedGraph G C hC.1) U) ≤ 10 := by
      rcases (by omega : compHalfSum (edgeInducedGraph G C hC.1) U = 0 ∨
          compHalfSum (edgeInducedGraph G C hC.1) U = 1 ∨
          compHalfSum (edgeInducedGraph G C hC.1) U = 2) with h | h | h <;> rw [h] <;> decide
    omega
  have hCin_card := Finset.card_le_card hCin_le
  -- `|F| ≥ 5` is the strict-average case
  have hF5 : (complEdges G U).card ≤ 4 := by
    by_contra h
    exact stair_contra G (Δ := 12) (by decide) hC8 C hC U hdeg (by decide : 3 ≤ 5) (by decide)
      U Finset.Subset.rfl hU u hu_mem hu_inj hstair (by omega)
  have hslack0 : ∑ x ∈ U, slackE G C U 12 x = 0 := by omega
  have hI6 : (inducedEdges G U).card = 6 := by omega
  have hCin_eq : (C.filter fun e => ∀ v ∈ e, v ∈ U) = inducedEdges G U :=
    Finset.eq_of_subset_of_card_le hCin_le (by omega)
  have hE : 4 ≤ (FG G u).edgeFinset.card := by
    rw [fg_card G u U hu_mem hu_inj hU]; omega
  rcases star5 G u hE with hcyc | ⟨z, hz⟩
  · exact cyc_contra G (by decide) hC8 C hC U hdeg u hu_mem hu_inj hstair hcyc
  have hsurj := surj_of_card u U hu_mem hu_inj hU
  let q : Fin 4 → V := fun i => u (z.succAbove i)
  have hq : Function.Injective q := hu_inj.comp Fin.succAbove_right_injective
  have hqU : ∀ i, q i ∈ U := fun i => hu_mem _
  have hQ : ∀ i j, i ≠ j → G.Adj (q i) (q j) := by
    intro i j hij
    by_contra hn
    rcases (hz _ _ (fun h => hij (Fin.succAbove_right_injective h))).mp hn with h | h
    · exact Fin.succAbove_ne z i h
    · exact Fin.succAbove_ne z j h
  have hzq : ∀ i, ¬ G.Adj (u z) (q i) := fun i =>
    (hz z (z.succAbove i) (Fin.succAbove_ne z i).symm).mpr (Or.inl rfl)
  have hQC : ∀ i j, i ≠ j → s(q i, q j) ∈ C := by
    intro i j hij
    have hmem : s(q i, q j) ∈ inducedEdges G U := Finset.mem_filter.mpr
      ⟨G.mem_edgeFinset.mpr (hQ i j hij), fun v hv => by
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;> exact hqU _⟩
    rw [← hCin_eq] at hmem
    exact (Finset.mem_filter.mp hmem).1
  -- `z` has `12` outer `C`-neighbours
  have hdz : degInU G U (u z) = 0 := by
    unfold degInU
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    obtain ⟨hwN, hwU⟩ := Finset.mem_inter.mp hw
    obtain ⟨k, rfl⟩ := hsurj w hwU
    have hadj := (G.mem_neighborFinset _ _).mp hwN
    by_cases hkz : k = z
    · subst hkz; exact G.irrefl hadj
    · exact ((hz z k (Ne.symm hkz)).mpr (Or.inl rfl)) hadj
  have hsz : slackE G C U 12 (u z) = 0 := by
    have := Finset.single_le_sum (f := fun x => slackE G C U 12 x) (fun _ _ => Nat.zero_le _)
      (hu_mem z)
    omega
  have hext := card_extNbrs_add_scoreF_eq G C hC.1 U 12 (hdeg (u z) (hu_mem z))
  unfold scoreF at hext
  rw [hdz, hsz] at hext
  obtain ⟨w1, w2, w3, hw1, hw2, hw3, h12, h13, h23⟩ :=
    Finset.two_lt_card_iff.mp (show 2 < (extNbrs C U (u z)).card by omega)
  simp only [extNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2 hw3
  let K : Finset V := Finset.univ.image q
  have hzK : u z ∉ K := fun h => by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
    exact Fin.succAbove_ne z k (hu_inj hk)
  have hwK : ∀ w, w ∉ U → w ∉ K := fun w hw h => by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
    exact hw (hqU k)
  have hqK : ∀ i, q i ∈ K := fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have cov : ∀ w, w ∉ U → s(u z, w) ∈ C → ∀ i j : Fin 4, i ≠ j →
      G.Adj w (q i) ∨ G.Adj w (q j) := by
    intro w hw hzw i j hij
    rcases cover_of_strong hC hzw hzK (hwK w hw) (hQC i j hij) (hqK i) (hqK j) with h | h | h | h
    · exact absurd h (hzq i)
    · exact Or.inl h
    · exact absurd h (hzq j)
    · exact Or.inr h
  have hneU : ∀ w, w ∉ U → ∀ i, w ≠ q i := fun w hw i h => hw (h ▸ hqU i)
  have hzw : ∀ w, w ∉ U → u z ≠ w := fun w hw h => hw (h ▸ hu_mem z)
  exact w2a_c8 hC8 hq (fun i h => Fin.succAbove_ne z i (hu_inj h).symm) (hneU _ hw1.1) (hneU _ hw2.1)
    (hneU _ hw3.1) (hzw _ hw1.1) (hzw _ hw2.1) (hzw _ hw3.1) h12 h13 h23 hQ
    (hC.1 _ hw1.2) (hC.1 _ hw2.2) (hC.1 _ hw3.2)
    (cov _ hw1.1 hw1.2) (cov _ hw2.1 hw2.2) (cov _ hw3.1 hw3.2)

end
end K4D12
