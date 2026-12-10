module

public import K4D13.HamConn7
public import KGLow.Step5Bipartite_Sharp
public import KGLow.No3T_Compl
public import KGen.Step5Bipartite

/-!
  #4a `K4D13.T3_K47`: Shared `C_in` / `C_cross` accounting helpers and **Lemma 5.3**
  (`t3_u4_e18_eq70_absurd`: `K_{4, 7} ⊇ K_{4, 4}` refutation of `|U| = 4, |C_out| ≤ 18, |C| ≥ 70`
  at `Δ = 13`, **E2** Option A pure-decidable without `open scoped Classical`).
-/

namespace K4D13

open SimpleGraph KGen KGLow

@[expose] public section

lemma card_cross_eq_sum_extNbrs {V : Type*} [Fintype V] [DecidableEq V]
    (C : Finset (Sym2 V)) (U : Finset V) :
    (C.filter (fun e => (∃ v ∈ e, v ∈ U) ∧ ∃ v ∈ e, v ∉ U)).card =
      ∑ x ∈ U, (extNbrs C U x).card := by
  let E_cross := C.filter (fun e => (∃ v ∈ e, v ∈ U) ∧ ∃ v ∈ e, v ∉ U)
  have h1 : E_cross.card = ∑ e ∈ E_cross, (U.filter (fun x => x ∈ e)).card := by
    calc E_cross.card = ∑ _e ∈ E_cross, 1 := by simp
      _ = ∑ e ∈ E_cross, (U.filter (fun x => x ∈ e)).card := by
        refine Finset.sum_congr rfl fun e he => ?_
        obtain ⟨_, ⟨u, hu, huU⟩, ⟨w, hw, hwU⟩⟩ := Finset.mem_filter.mp he
        rcases e with ⟨a, b⟩
        have huniq : U.filter (fun x => x ∈ s(a, b)) = {u} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hxU, hx⟩
            rcases Sym2.mem_iff.mp hx with rfl | rfl <;>
              rcases Sym2.mem_iff.mp hu with rfl | rfl <;>
              rcases Sym2.mem_iff.mp hw with rfl | rfl <;>
              solve | rfl | exact absurd hxU hwU | exact absurd huU hwU
          · rintro rfl; exact ⟨huU, hu⟩
        rw [huniq, Finset.card_singleton]
  rw [h1, sum_card_filter_mem]
  refine Finset.sum_congr rfl fun x hxU => ?_
  symm
  refine Finset.card_bij (fun w _ => s(x, w)) ?_ ?_ ?_
  · intro w hw
    simp only [extNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hw.2, ⟨x, Sym2.mem_mk_left x w, hxU⟩, ⟨w, Sym2.mem_mk_right x w, hw.1⟩⟩,
       Sym2.mem_mk_left x w⟩
  · intro w₁ _ w₂ hw₂ heq
    have hw₂U : w₂ ∉ U := (Finset.mem_filter.mp hw₂).2.1
    rcases Sym2.eq_iff.mp heq with ⟨_, hw⟩ | ⟨hxw₂, _⟩
    · exact hw
    · exact absurd (hxw₂ ▸ hxU) hw₂U
  · intro e he
    obtain ⟨heCr, hxe⟩ := Finset.mem_filter.mp he
    obtain ⟨heC, _, ⟨w, hw, hwU⟩⟩ := Finset.mem_filter.mp heCr
    rcases e with ⟨a, b⟩
    rcases Sym2.mem_iff.mp hxe with rfl | rfl <;> rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact absurd hxU hwU
    · exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwU, heC⟩, rfl⟩
    · exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwU, Sym2.eq_swap ▸ heC⟩, Sym2.eq_swap⟩
    · exact absurd hxU hwU

lemma card_Cin_add_Ccross_eq_hit {V : Type*} [Fintype V] [DecidableEq V]
    (C : Finset (Sym2 V)) (U : Finset V) :
    (C.filter fun e => ∀ v ∈ e, v ∈ U).card +
      (C.filter fun e => (∃ v ∈ e, v ∈ U) ∧ ∃ v ∈ e, v ∉ U).card =
      (C.filter fun e => ∃ v ∈ e, v ∈ U).card := by
  let E := C.filter fun e => ∃ v ∈ e, v ∈ U
  have h1 : C.filter (fun e => ∀ v ∈ e, v ∈ U) = E.filter (fun e => ∀ v ∈ e, v ∈ U) := by
    ext e; simp only [E, Finset.mem_filter]
    constructor
    · intro ⟨heC, hall⟩; rcases e with ⟨a, b⟩
      exact ⟨⟨heC, ⟨a, Sym2.mem_mk_left a b, hall a (Sym2.mem_mk_left a b)⟩⟩, hall⟩
    · rintro ⟨⟨heC, _⟩, hall⟩; exact ⟨heC, hall⟩
  have h2 : C.filter (fun e => (∃ v ∈ e, v ∈ U) ∧ ∃ v ∈ e, v ∉ U) =
      E.filter (fun e => ¬ ∀ v ∈ e, v ∈ U) := by
    ext e; simp only [E, Finset.mem_filter]
    constructor
    · rintro ⟨heC, hex, ⟨v, hve, hvU⟩⟩; exact ⟨⟨heC, hex⟩, fun hall => hvU (hall v hve)⟩
    · rintro ⟨⟨heC, hex⟩, hnot⟩; refine ⟨heC, hex, ?_⟩
      by_contra hnone; exact hnot fun v hv => by_contra fun hvU => hnone ⟨v, hv, hvU⟩
  rw [h1, h2]
  exact Finset.card_filter_add_card_filter_not (s := E) (p := fun e => ∀ v ∈ e, v ∈ U)

lemma card_Cin_add_Ccross_eq_card {V : Type*} [Fintype V] [DecidableEq V]
    (C : Finset (Sym2 V)) (U : Finset V) (hChit : ∀ e ∈ C, ∃ u ∈ U, u ∈ e) :
    (C.filter fun e => ∀ v ∈ e, v ∈ U).card +
      (C.filter fun e => (∃ v ∈ e, v ∈ U) ∧ ∃ v ∈ e, v ∉ U).card = C.card := by
  rw [card_Cin_add_Ccross_eq_hit]
  congr 1; ext e; simp only [Finset.mem_filter]; exact ⟨fun h => h.1, fun h => ⟨h, by obtain ⟨u, hu, hue⟩ := hChit e h; exact ⟨u, hue, hu⟩⟩⟩

/-- **Lemma 5.3 (`t3_u4_e18_eq70_absurd`, E2 Option A):** At `Δ = 13`, if `|U| = 4` and
at most `18` edges of `C` avoid `U`, then `|C| ≥ 70` forces `K_{4, 7} ⊇ K_{4, 4}`, contradiction. -/
theorem t3_u4_e18_eq70_absurd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ 13)
    (hU : U.card = 4)
    (hCout : (C.filter fun e => ∀ v ∈ e, v ∉ U).card ≤ 18)
    (hC70 : 70 ≤ C.card) : False := by
  have hpart1 : (C.filter fun e => ∃ v ∈ e, v ∈ U).card +
      (C.filter fun e => ∀ v ∈ e, v ∉ U).card = C.card := by
    have hneg : C.filter (fun e => ¬ ∃ v ∈ e, v ∈ U) = C.filter fun e => ∀ v ∈ e, v ∉ U := by
      ext e; simp
    rw [← hneg]; exact Finset.card_filter_add_card_filter_not (s := C) (p := fun e => ∃ v ∈ e, v ∈ U)
  have hpart2 := card_Cin_add_Ccross_eq_hit C U
  have hCin_le : (C.filter fun e => ∀ v ∈ e, v ∈ U).card ≤ (inducedEdges G U).card :=
    Finset.card_le_card fun e he => by
      obtain ⟨heC, hall⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr (hC.1 e heC), hall⟩
  have hCcr_eq := card_cross_eq_sum_extNbrs C U
  have hsum_deg : ∑ x ∈ U, ((extNbrs C U x).card + degInU G U x + slackE G C U 13 x) = 52 := by
    calc ∑ x ∈ U, ((extNbrs C U x).card + degInU G U x + slackE G C U 13 x)
        = ∑ x ∈ U, ((extNbrs C U x).card + scoreF G C U 13 x) :=
          Finset.sum_congr rfl fun x _ => by unfold scoreF; omega
      _ = ∑ _x ∈ U, 13 := Finset.sum_congr rfl fun x hx =>
          card_extNbrs_add_scoreF_eq G C hC.1 U 13 (hdeg x hx)
      _ = 52 := by simp [hU]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← two_mul_inducedEdges_eq_sum_degInU,
    ← hCcr_eq] at hsum_deg
  have hIU0 : (inducedEdges G U).card = 0 := by omega
  have hCcr52 : ∑ x ∈ U, (extNbrs C U x).card = 52 := by omega
  have hext_le : ∀ x ∈ U, (extNbrs C U x).card ≤ 13 := fun x hx => by
    have h0 := card_extNbrs_add_scoreF_eq G C hC.1 U 13 (hdeg x hx); omega
  have hext_eq : ∀ x ∈ U, (extNbrs C U x).card = 13 :=
    (Finset.sum_eq_sum_iff_of_le hext_le).mp (by rw [hCcr52]; simp [hU])
  have hU_indep : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y := fun x hx y hy hadj => by
    have hmem : s(x, y) ∈ inducedEdges G U := Finset.mem_filter.mpr
      ⟨G.mem_edgeFinset.mpr hadj, fun v hv => by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩
    have hpos := Finset.card_pos.mpr ⟨s(x, y), hmem⟩
    omega
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  let S₀ := extGNbrs G U u₀
  have hS₀_le : S₀.card ≤ 13 := by
    have hsub : S₀ ⊆ G.neighborFinset u₀ := fun w hw =>
      (G.mem_neighborFinset u₀ w).mpr (Finset.mem_filter.mp hw).2.2
    exact (Finset.card_le_card hsub).trans (by rw [G.card_neighborFinset_eq_degree]; exact hdeg u₀ hu₀)
  have hS₀_ge : 13 ≤ S₀.card := by
    rw [← hext_eq u₀ hu₀]
    exact Finset.card_le_card (extNbrs_subset_extGNbrs G C hC.1 U u₀)
  have hdisj_ext : ∀ z : V, Disjoint (extNbrs C U z) U := fun z =>
    Finset.disjoint_left.mpr fun w hw => (Finset.mem_filter.mp hw).2.1
  have hdiff_le : ∀ u ∈ U.erase u₀, (S₀ \ extGNbrs G U u).card ≤ 2 := fun u hu => by
    obtain ⟨hne, huU⟩ := Finset.mem_erase.mp hu
    have hsharp := common_neighbors_ge_of_nonadj_sharp (by decide : 3 ≤ 4) hC8 hC
      hu₀ huU hne.symm (hU_indep u₀ hu₀ u huU) (hdisj_ext u₀) (hdisj_ext u)
      (fun w hw => (Finset.mem_filter.mp hw).2.2) (fun w hw => (Finset.mem_filter.mp hw).2.2)
    rw [hext_eq u₀ hu₀, hext_eq u huU, min_self] at hsharp
    have hsub : (G.neighborFinset u₀ ∩ G.neighborFinset u) \ U ⊆ S₀ ∩ extGNbrs G U u := fun w hw => by
      obtain ⟨hinter, hwU⟩ := Finset.mem_sdiff.mp hw
      obtain ⟨hw0, hwu⟩ := Finset.mem_inter.mp hinter
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwU, (G.mem_neighborFinset _ _).mp hw0⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwU, (G.mem_neighborFinset _ _).mp hwu⟩⟩
    have hinter_ge : 11 ≤ (S₀ ∩ extGNbrs G U u).card := le_trans (by omega) (Finset.card_le_card hsub)
    have hpart := Finset.card_inter_add_card_sdiff S₀ (extGNbrs G U u)
    omega
  let W := S₀.filter fun w => ∀ u ∈ U, G.Adj u w
  have hSW_sub : S₀ \ W ⊆ (U.erase u₀).biUnion fun u => S₀ \ extGNbrs G U u := fun w hw => by
    obtain ⟨hwS, hwW⟩ := Finset.mem_sdiff.mp hw
    have hwU : w ∉ U := (Finset.mem_filter.mp hwS).2.1
    have hnot : ¬ ∀ u ∈ U, G.Adj u w := fun hall => hwW (Finset.mem_filter.mpr ⟨hwS, hall⟩)
    simp only [not_forall] at hnot
    obtain ⟨u, huU, hnadj⟩ := hnot
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_erase.mpr ⟨fun h => hnadj (h ▸ (Finset.mem_filter.mp hwS).2.2), huU⟩,
      Finset.mem_sdiff.mpr ⟨hwS, fun h => hnadj (Finset.mem_filter.mp h).2.2⟩⟩
  have hSW_le : (S₀ \ W).card ≤ 6 := by
    calc (S₀ \ W).card
        ≤ ((U.erase u₀).biUnion fun u => S₀ \ extGNbrs G U u).card := Finset.card_le_card hSW_sub
      _ ≤ ∑ u ∈ U.erase u₀, (S₀ \ extGNbrs G U u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ U.erase u₀, 2 := Finset.sum_le_sum hdiff_le
      _ = 6 := by rw [Finset.sum_const, Finset.card_erase_of_mem hu₀, hU]; rfl
  have hW_ge : 4 ≤ W.card := by
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun w => ∀ u ∈ U, G.Adj u w) S₀)
    change (S₀ \ W).card + W.card = S₀.card at hs; omega
  have hdisj_UW : Disjoint U W := Finset.disjoint_left.mpr fun w hwU hwW =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hwW).1).2.1 hwU
  exact hC8 (complete_bipartite_isCycle_two_mul (by decide : 3 ≤ 4) hdisj_UW (by omega) hW_ge
    fun _ ha _ hb => (Finset.mem_filter.mp hb).2 _ ha)

end
end K4D13
