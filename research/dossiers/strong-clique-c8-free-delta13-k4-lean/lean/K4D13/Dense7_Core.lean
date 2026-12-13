module

public import K4D13.T3_K47

/-!
  #4b `K4D13.Dense7_Core`: **Theorem 4.4** (`dense7_hits_all_edges`, `dense7_structure_or_bound`:
  7-vertex dense core dichotomy — 5-property `K_7` core OR `|C| ≤ 6Δ - 12`).
-/

namespace K4D13

open SimpleGraph KGen KGLow

@[expose] public section

private lemma two_mul_completeEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (completeEdges S).card = S.card * (S.card - 1) := by
  have hsub : inducedEdges G S ⊆ completeEdges S := by
    intro e he
    obtain ⟨heG, hall⟩ := Finset.mem_filter.mp he
    rw [mem_completeEdges]
    refine ⟨?_, hall⟩
    rcases e with ⟨a, b⟩
    simpa [Sym2.mk_isDiag_iff] using G.ne_of_adj (G.mem_edgeFinset.mp heG)
  have hs : (completeEdges S \ inducedEdges G S).card + (inducedEdges G S).card =
      (completeEdges S).card := Finset.card_sdiff_add_card_eq_card hsub
  have hid := two_mul_inducedEdges_add_complEdges G S
  unfold complEdges at hid
  omega

private lemma induce_card_ge_of_C_in {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset (Sym2 V)) (hC_sub : ∀ e ∈ C, e ∈ G.edgeSet) (U' : Finset V) :
    (C.filter fun e => ∀ v ∈ e, v ∈ U').card ≤ (G.induce (U' : Set V)).edgeFinset.card := by
  have hsub : C.filter (fun e => ∀ v ∈ e, v ∈ U') ⊆
      (G.induce (U' : Set V)).edgeFinset.image (Sym2.map Subtype.val) := by
    intro e he
    obtain ⟨heC, hall⟩ := Finset.mem_filter.mp he
    rcases e with ⟨a, b⟩
    exact Finset.mem_image.mpr
      ⟨s(⟨a, hall a (Sym2.mem_mk_left a b)⟩, ⟨b, hall b (Sym2.mem_mk_right a b)⟩),
       ((G.induce (U' : Set V)).mem_edgeFinset).mpr (hC_sub _ heC), rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- **Theorem 4.4(1) (`dense7_hits_all_edges`):** Every edge of a strong clique `C` meets any
7-vertex subset `U'` carrying at least `19` internal `C`-edges. -/
theorem dense7_hits_all_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    {U' : Finset V} (hU' : U'.card = 7)
    (hCin19 : 19 ≤ (C.filter fun e => ∀ v ∈ e, v ∈ U').card) :
    ∀ e ∈ C, ∃ u ∈ U', u ∈ e := by
  have hE19 : 19 ≤ (G.induce (U' : Set V)).edgeFinset.card :=
    le_trans hCin19 (induce_card_ge_of_C_in G C hC.1 U')
  intro e heC
  by_contra hno
  rcases e with ⟨a, b⟩
  have haU : a ∉ U' := fun ha => hno ⟨a, ha, Sym2.mem_mk_left a b⟩
  have hbU : b ∉ U' := fun hb => hno ⟨b, hb, Sym2.mem_mk_right a b⟩
  let A := (U'.filter fun u => G.Adj u a) ∪ (U'.filter fun u => G.Adj u b)
  have hAa := dense7_ext_deg_le_one G hC8 hU' hE19 haU
  have hAb := dense7_ext_deg_le_one G hC8 hU' hE19 hbU
  have hA_card : A.card ≤ 2 := (Finset.card_union_le _ _).trans (by omega)
  have hA_sub : A ⊆ U' := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  let Z := U' \ A
  have hZ_card : 5 ≤ Z.card := by
    have hs := Finset.card_sdiff_add_card_eq_card hA_sub
    change Z.card + A.card = U'.card at hs; omega
  have hZ_edges : 10 ≤ (completeEdges Z).card := by
    have hz := two_mul_completeEdges G Z
    have hmul : 5 * 4 ≤ Z.card * (Z.card - 1) := Nat.mul_le_mul hZ_card (by omega)
    omega
  let C_in := C.filter fun e => ∀ v ∈ e, v ∈ U'
  have hCin_sub : C_in ⊆ completeEdges U' := fun e' he' => by
    obtain ⟨he'C, hall⟩ := Finset.mem_filter.mp he'
    rw [mem_completeEdges]; refine ⟨?_, hall⟩
    rcases e' with ⟨x, y⟩; simpa [Sym2.mk_isDiag_iff] using G.ne_of_adj (hC.1 _ he'C)
  have hU_edges : (completeEdges U').card = 21 := by
    have hu := two_mul_completeEdges G U'; rw [hU'] at hu; omega
  have hmiss_card : (completeEdges U' \ C_in).card ≤ 2 := by
    have hCin19' : 19 ≤ C_in.card := hCin19
    have hs := Finset.card_sdiff_add_card_eq_card hCin_sub; omega
  have hZ_sub : completeEdges Z ⊆ completeEdges U' := fun e' he' => by
    rw [mem_completeEdges] at he' ⊢; exact ⟨he'.1, fun v hv => Finset.sdiff_subset (he'.2 v hv)⟩
  have hnot_sub : ¬ completeEdges Z ⊆ completeEdges U' \ C_in := fun hsub => by
    have := Finset.card_le_card hsub; omega
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨xy, hxy_Z, hxy_not⟩ := hnot_sub
  have hxy_Cin : xy ∈ C_in := by
    by_contra hnot; exact hxy_not (Finset.mem_sdiff.mpr ⟨hZ_sub hxy_Z, hnot⟩)
  obtain ⟨u, v, hu, hv, huv⟩ := hC.2 xy (Finset.mem_filter.mp hxy_Cin).1 s(a, b) heC
  have huZ : u ∈ Z := (mem_completeEdges.mp hxy_Z).2 u hu
  have huU : u ∈ U' := Finset.sdiff_subset huZ
  have huA : u ∉ A := (Finset.mem_sdiff.mp huZ).2
  have hv_notU : v ∉ U' := by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
  have hadj_uv : G.Adj u v := by
    rcases huv with h | h; exact absurd h (fun heq => hv_notU (heq ▸ huU)); exact h
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact huA (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huU, hadj_uv⟩))
  · exact huA (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huU, hadj_uv⟩))

private lemma caseB_bound_at {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 6 ≤ Δ)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ x : V, G.degree x ≤ Δ)
    (U' : Finset V) (hU' : U'.card = 7)
    (hCin19 : 19 ≤ (C.filter fun e => ∀ v ∈ e, v ∈ U').card)
    (hChit : ∀ e ∈ C, ∃ u ∈ U', u ∈ e)
    {x y : V} (hxU : x ∈ U') (hyU : y ∈ U') (hxy_ne : x ≠ y) (hxy_nadj : ¬ G.Adj x y)
    (hx_ext : (extNbrs C U' x).card ≤ 2) : C.card ≤ 6 * Δ - 12 := by
  have hpart := card_Cin_add_Ccross_eq_card C U' hChit
  have hCin_le : (C.filter fun e => ∀ v ∈ e, v ∈ U').card ≤ (inducedEdges G U').card :=
    Finset.card_le_card fun e he => by
      obtain ⟨heC, hall⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr (hC.1 e heC), hall⟩
  have hCcr_eq := card_cross_eq_sum_extNbrs C U'
  have hdeg_sum : ∀ u ∈ U', (extNbrs C U' u).card + degInU G U' u ≤ Δ := fun u _ => by
    have h0 := card_extNbrs_add_scoreF_eq G C hC.1 U' Δ (hdeg u); unfold scoreF at h0; omega
  have hsum_er : ∑ u ∈ U'.erase x, ((extNbrs C U' u).card + degInU G U' u) ≤ 6 * Δ := by
    calc ∑ u ∈ U'.erase x, ((extNbrs C U' u).card + degInU G U' u)
        ≤ ∑ _u ∈ U'.erase x, Δ := Finset.sum_le_sum fun u hu => hdeg_sum u (Finset.mem_erase.mp hu).2
      _ = (U'.erase x).card * Δ := by simp
      _ = 6 * Δ := by rw [Finset.card_erase_of_mem hxU, hU']
  have hdx_le : degInU G U' x ≤ 5 := by
    have hsub : G.neighborFinset x ∩ U' ⊆ (U'.erase x).erase y := fun w hw => by
      obtain ⟨hwN, hwU⟩ := Finset.mem_inter.mp hw
      have hadj : G.Adj x w := (G.mem_neighborFinset x w).mp hwN
      exact Finset.mem_erase.mpr ⟨fun hwy => hxy_nadj (hwy ▸ hadj),
        Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, hwU⟩⟩
    have hy_er : y ∈ U'.erase x := Finset.mem_erase.mpr ⟨hxy_ne.symm, hyU⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hy_er, Finset.card_erase_of_mem hxU, hU'] at hcard; exact hcard
  have hsum_all_ext := Finset.add_sum_erase U' (fun u => (extNbrs C U' u).card) hxU
  have hsum_all_deg := Finset.add_sum_erase U' (fun u => degInU G U' u) hxU
  rw [Finset.sum_add_distrib] at hsum_er
  have htwo := two_mul_inducedEdges_eq_sum_degInU G U'
  omega

/-- **Theorem 4.4(2) (`dense7_structure_or_bound`):** Any 7-vertex core `U'` with `|C_in(U')| ≥ 19`
either induces `K_7` (satisfying all 5 stability properties and `|C| ≤ 7(Δ - 3)`) or drops to `|C| ≤ 6Δ - 12`. -/
theorem dense7_structure_or_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 6 ≤ Δ) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (hdeg : ∀ x : V, G.degree x ≤ Δ)
    (U' : Finset V) (hU' : U'.card = 7)
    (hCin19 : 19 ≤ (C.filter fun e => ∀ v ∈ e, v ∈ U').card) :
    (C.card ≤ 7 * (Δ - 3) ∧ U'.card = 7 ∧
      (∀ u ∈ U', ∀ v ∈ U', u ≠ v → G.Adj u v) ∧
      (∀ e ∈ C, ∃ u ∈ U', u ∈ e) ∧
      (∀ w : V, w ∉ U' → (U'.filter fun u => G.Adj u w).card ≤ 1) ∧
      (∀ u ∈ U', (Finset.univ.filter fun w => w ∉ U' ∧ s(u, w) ∈ C).card ≤ Δ - 6)) ∨
    C.card ≤ 6 * Δ - 12 := by
  have hE19 : 19 ≤ (G.induce (U' : Set V)).edgeFinset.card :=
    le_trans hCin19 (induce_card_ge_of_C_in G C hC.1 U')
  have hChit := dense7_hits_all_edges G hC8 C hC hU' hCin19
  have hWdeg : ∀ w : V, w ∉ U' → (U'.filter fun u => G.Adj u w).card ≤ 1 :=
    fun w hw => dense7_ext_deg_le_one G hC8 hU' hE19 hw
  by_cases hK7 : ∀ u ∈ U', ∀ v ∈ U', u ≠ v → G.Adj u v
  · left
    have hBdeg : ∀ u ∈ U', (Finset.univ.filter fun w => w ∉ U' ∧ s(u, w) ∈ C).card ≤ Δ - 6 := by
      intro u hu
      let A := U'.erase u
      let B := extNbrs C U' u
      have hsubA : A ⊆ G.neighborFinset u := fun v hv => by
        obtain ⟨hne, hvU⟩ := Finset.mem_erase.mp hv
        exact (G.mem_neighborFinset u v).mpr (hK7 u hu v hvU hne.symm)
      have hsubB : B ⊆ G.neighborFinset u := fun w hw =>
        (G.mem_neighborFinset u w).mpr (hC.1 _ (Finset.mem_filter.mp hw).2.2)
      have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun w hwA hwB =>
        (Finset.mem_filter.mp hwB).2.1 (Finset.mem_erase.mp hwA).2
      have hsum := Finset.card_le_card (Finset.union_subset hsubA hsubB)
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hu, hU',
        G.card_neighborFinset_eq_degree] at hsum
      have hdu := hdeg u; change B.card ≤ Δ - 6; omega
    have hpart := card_Cin_add_Ccross_eq_card C U' hChit
    have hCin_le : (C.filter fun e => ∀ v ∈ e, v ∈ U').card ≤ 21 := by
      have hsub : C.filter (fun e => ∀ v ∈ e, v ∈ U') ⊆ completeEdges U' := fun e he => by
        obtain ⟨heC, hall⟩ := Finset.mem_filter.mp he
        rw [mem_completeEdges]; refine ⟨?_, hall⟩
        rcases e with ⟨a, b⟩; simpa [Sym2.mk_isDiag_iff] using G.ne_of_adj (hC.1 _ heC)
      have hu := two_mul_completeEdges G U'; rw [hU'] at hu
      have hle := Finset.card_le_card hsub; omega
    have hCcr_le : (C.filter fun e => (∃ v ∈ e, v ∈ U') ∧ ∃ v ∈ e, v ∉ U').card ≤ 7 * (Δ - 6) := by
      rw [card_cross_eq_sum_extNbrs C U']
      calc ∑ u ∈ U', (extNbrs C U' u).card
          ≤ ∑ _u ∈ U', (Δ - 6) := Finset.sum_le_sum fun u hu => hBdeg u hu
        _ = 7 * (Δ - 6) := by simp [hU']
    have hC_le : C.card ≤ 7 * (Δ - 3) := by
      have hmul : 21 + 7 * (Δ - 6) = 7 * (Δ - 3) := by omega
      omega
    exact ⟨hC_le, hU', hK7, hChit, hWdeg, hBdeg⟩
  · right
    simp only [not_forall] at hK7
    obtain ⟨x, hxU, y, hyU, hxy_ne, hxy_nadj⟩ := hK7
    have hcommon0 : ((G.neighborFinset x ∩ G.neighborFinset y) \ U').card = 0 := by
      rw [Finset.card_eq_zero]
      refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw => ?_
      obtain ⟨hinter, hwU⟩ := Finset.mem_sdiff.mp hw
      obtain ⟨hwx, hwy⟩ := Finset.mem_inter.mp hinter
      have hsub : ({x, y} : Finset V) ⊆ U'.filter fun u => G.Adj u w := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz
        · rw [hz]; exact Finset.mem_filter.mpr ⟨hxU, (G.mem_neighborFinset x w).mp hwx⟩
        · rw [hz]; exact Finset.mem_filter.mpr ⟨hyU, (G.mem_neighborFinset y w).mp hwy⟩
      have hcard2 := Finset.card_pair hxy_ne
      have hle := Finset.card_le_card hsub; have hw1 := hWdeg w hwU; omega
    have hdisj : ∀ z : V, Disjoint (extNbrs C U' z) U' := fun z =>
      Finset.disjoint_left.mpr fun w hw => (Finset.mem_filter.mp hw).2.1
    have hsharp := common_neighbors_ge_of_nonadj_sharp (by decide : 3 ≤ 4) hC8 hC
      hxU hyU hxy_ne hxy_nadj (hdisj x) (hdisj y)
      (fun w hw => (Finset.mem_filter.mp hw).2.2) (fun w hw => (Finset.mem_filter.mp hw).2.2)
    rw [hcommon0, zero_add] at hsharp
    rcases le_total (extNbrs C U' x).card (extNbrs C U' y).card with hxy | hyx
    · have hx2 : (extNbrs C U' x).card ≤ 2 := by rw [min_eq_left hxy] at hsharp; omega
      exact caseB_bound_at G hΔ C hC hdeg U' hU' hCin19 hChit hxU hyU hxy_ne hxy_nadj hx2
    · have hy2 : (extNbrs C U' y).card ≤ 2 := by rw [min_eq_right hyx] at hsharp; omega
      exact caseB_bound_at G hΔ C hC hdeg U' hU' hCin19 hChit hyU hxU hxy_ne.symm
        (fun h => hxy_nadj h.symm) hy2

end
end K4D13
