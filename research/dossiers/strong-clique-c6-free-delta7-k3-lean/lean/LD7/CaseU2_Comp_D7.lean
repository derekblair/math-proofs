/-
  `LD7/CaseU2_Comp_D7.lean`: Barrier 3 (`|U| = 2`, `Δ = 7`) unique component extraction
  (`exists_unique_comp_le7_of_del_ge12`), split from `CaseU2_D7` so every module stays `≤ 420` LOC.
  Does NOT import `LD10.CaseU4_K3`.
-/

import LD7.CaseU2_K4K4

namespace LD7

open scoped Classical
open SimpleGraph CCKP43 LD3 LD8

private lemma two_mul_h7_le_seven_mul {t : ℕ} (ht : t ≤ 2) : 2 * h7 t ≤ 7 * t := by
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;> decide

private lemma le_of_subsingleton_edgeFinset_u2 {W : Type*} {F : SimpleGraph W}
    {h1 h2 : Fintype F.edgeSet} {k : ℕ}
    (hle : @Finset.card (Sym2 W) (@SimpleGraph.edgeFinset W F h2) ≤ k) :
    @Finset.card (Sym2 W) (@SimpleGraph.edgeFinset W F h1) ≤ k := by
  obtain rfl : h1 = h2 := Subsingleton.elim h1 h2; exact hle

private lemma eq_of_subsingleton_edgeFinset_u2 {W : Type*} {F : SimpleGraph W}
    {h1 h2 : Fintype F.edgeSet} :
    @Finset.card (Sym2 W) (@SimpleGraph.edgeFinset W F h1) =
      @Finset.card (Sym2 W) (@SimpleGraph.edgeFinset W F h2) := by
  obtain rfl : h1 = h2 := Subsingleton.elim h1 h2; rfl

private lemma degree_le_of_subsingleton_u2 {W : Type*} {F : SimpleGraph W} {w : W}
    {h1 h2 : Fintype (F.neighborSet w)} {k : ℕ}
    (hle : @SimpleGraph.degree W F w h2 ≤ k) :
    @SimpleGraph.degree W F w h1 ≤ k := by
  obtain rfl : h1 = h2 := Subsingleton.elim h1 h2; exact hle

/-- Component extraction for `|U| = 2`, `Δ = 7`, `12 ≤ |E(H - U)|`, `compHalfSum H U ≤ 3`. -/
lemma exists_unique_comp_le7_of_del_ge12 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hdeg7 : ∀ v : V, G.degree v ≤ 7) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    (hExt : IsExtR3Free (edgeInducedGraph G S hS.1))
    (U : Finset V) (hsum3 : compHalfSum (edgeInducedGraph G S hS.1) U ≤ 3)
    (h12 : 12 ≤ (delGraph (edgeInducedGraph G S hS.1) U).edgeFinset.card) :
    ∃ C₀ : Finset V,
      Disjoint U C₀ ∧ C₀.card = 7 ∧
      (delGraph (edgeInducedGraph G S hS.1) U).edgeFinset.card =
        ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset.card ∧
      IsK4DotK4 ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)) := by
  set H := edgeInducedGraph G S hS.1
  have hH_le : H ≤ G := edgeInducedGraph_le G S hS.1
  have hcomp_bound : ∀ c : (delGraph H U).ConnectedComponent,
      ((delGraph H U).induce c.supp).edgeFinset.card ≤ h7 (c.supp.ncard / 2) := fun c => by
    have hc_le : c.supp.ncard / 2 ≤ 5 := by
      have hs := Finset.single_le_sum (fun x _ => Nat.zero_le (x.supp.ncard / 2)) (Finset.mem_univ c)
      change c.supp.ncard / 2 ≤ compHalfSum H U at hs; omega
    have hc_c6 : IsC6Free ((delGraph H U).induce c.supp) := by
      let f : ((delGraph H U).induce c.supp) →g G :=
        { toFun := fun x => x.1.1, map_rel' := fun hadj => hH_le hadj.2.2 }
      rintro ⟨u, p, hp, hlen⟩
      exact hC6 ⟨f u, p.map f, hp.map (fun x y h => Subtype.ext (Subtype.ext h)), by simpa using hlen⟩
    have hc_ext : IsExtR3Free ((delGraph H U).induce c.supp) := fun C₀ hC₀ => by
      let C₀' : Finset V := C₀.image (fun x => x.1.1)
      have hinj : Function.Injective (fun x : c.supp => x.1.1) := fun x y h => Subtype.ext (Subtype.ext h)
      obtain ⟨hle7, hnF1, hnF2⟩ := hExt C₀' (by rw [Finset.card_image_of_injective C₀ hinj, hC₀])
      refine ⟨?_, ?_, ?_⟩
      · let f : C₀ → C₀' := fun x => ⟨x.1.1.1, Finset.mem_image_of_mem _ x.2⟩
        have hf_inj : Function.Injective f := fun x y h =>
          Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : C₀' => z.1) h)))
        have hcard_le : ((delGraph H U).induce c.supp |>.induce (C₀ : Set c.supp)).edgeFinset.card ≤
            (H.induce (C₀' : Set V)).edgeFinset.card := by
          refine Finset.card_le_card_of_injOn (Sym2.map f) ?_
            (fun _ _ _ _ heq => Sym2.map.injective hf_inj heq)
          intro e he
          induction e using Sym2.ind with | _ x y =>
            have hadj : H.Adj x.1.1.1 y.1.1.1 := by
              rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he; exact he.2.2
            rw [Sym2.map_mk, Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
            exact hadj
        exact le_of_subsingleton_edgeFinset_u2 (hcard_le.trans hle7)
      · rintro ⟨a, ha, b, hb, c₁, hc₁, d₁, hd₁, e, he,
            hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde,
            eab, eac, ead, eae, ebc, ecd, ede⟩
        exact hnF1 ⟨a.1.1, Finset.mem_image_of_mem _ ha, b.1.1, Finset.mem_image_of_mem _ hb,
          c₁.1.1, Finset.mem_image_of_mem _ hc₁, d₁.1.1, Finset.mem_image_of_mem _ hd₁,
          e.1.1, Finset.mem_image_of_mem _ he,
          fun h => hab (hinj h), fun h => hac (hinj h), fun h => had (hinj h), fun h => hae (hinj h),
          fun h => hbc (hinj h), fun h => hbd (hinj h), fun h => hbe (hinj h), fun h => hcd (hinj h),
          fun h => hce (hinj h), fun h => hde (hinj h),
          eab.2.2, eac.2.2, ead.2.2, eae.2.2, ebc.2.2, ecd.2.2, ede.2.2⟩
      · rintro ⟨a, ha, b, hb, c₁, hc₁, d₁, hd₁, e, he,
            hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde,
            eac, ead, eae, ebc, ebd, ebe, ecd⟩
        exact hnF2 ⟨a.1.1, Finset.mem_image_of_mem _ ha, b.1.1, Finset.mem_image_of_mem _ hb,
          c₁.1.1, Finset.mem_image_of_mem _ hc₁, d₁.1.1, Finset.mem_image_of_mem _ hd₁,
          e.1.1, Finset.mem_image_of_mem _ he,
          fun h => hab (hinj h), fun h => hac (hinj h), fun h => had (hinj h), fun h => hae (hinj h),
          fun h => hbc (hinj h), fun h => hbd (hinj h), fun h => hbe (hinj h), fun h => hcd (hinj h),
          fun h => hce (hinj h), fun h => hde (hinj h),
          eac.2.2, ead.2.2, eae.2.2, ebc.2.2, ebd.2.2, ebe.2.2, ecd.2.2⟩
    have hc_deg7 : ∀ w : c.supp, ((delGraph H U).induce c.supp).degree w ≤ 7 := fun w => by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hinj : Function.Injective (fun x : c.supp => x.1.1) := fun x y h => Subtype.ext (Subtype.ext h)
      have hsub : (((delGraph H U).induce c.supp).neighborFinset w).image (fun x => x.1.1) ⊆
          G.neighborFinset w.1.1 := fun z hz => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        exact (G.mem_neighborFinset _ _).mpr (hH_le ((SimpleGraph.mem_neighborFinset _ _ _).mp hx).2.2)
      calc (((delGraph H U).induce c.supp).neighborFinset w).card
          = ((((delGraph H U).induce c.supp).neighborFinset w).image (fun x => x.1.1)).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (G.neighborFinset w.1.1).card := Finset.card_le_card hsub
        _ = G.degree w.1.1 := G.card_neighborFinset_eq_degree _
        _ ≤ 7 := hdeg7 w.1.1
    have hcard_eq : Fintype.card c.supp = c.supp.ncard := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hbound := c6free_extR3_card_edges_le_h7 ((delGraph H U).induce c.supp) hc_c6 hc_ext
      (fun w => degree_le_of_subsingleton_u2 (hc_deg7 w)) hc_le (by omega)
    exact le_of_subsingleton_edgeFinset_u2 hbound
  have hdecomp := card_edgeFinset_delGraph_eq_sum_components H U
  have hex_ge3 : ∃ c₀ : (delGraph H U).ConnectedComponent, 3 ≤ c₀.supp.ncard / 2 := by
    by_contra hle2
    push Not at hle2
    have h2e : 2 * (delGraph H U).edgeFinset.card ≤ 7 * 3 := by
      calc 2 * (delGraph H U).edgeFinset.card
          = ∑ c : (delGraph H U).ConnectedComponent,
              2 * ((delGraph H U).induce c.supp).edgeFinset.card := by
            rw [hdecomp, Finset.mul_sum]
        _ ≤ ∑ c : (delGraph H U).ConnectedComponent, 2 * h7 (c.supp.ncard / 2) :=
            Finset.sum_le_sum fun c _ => Nat.mul_le_mul_left 2 (hcomp_bound c)
        _ ≤ ∑ c : (delGraph H U).ConnectedComponent, 7 * (c.supp.ncard / 2) :=
            Finset.sum_le_sum fun c _ => two_mul_h7_le_seven_mul (by have := hle2 c; omega)
        _ = 7 * compHalfSum H U := by rw [← Finset.mul_sum]; rfl
        _ ≤ 7 * 3 := Nat.mul_le_mul_left 7 hsum3
    omega
  obtain ⟨c₀, hc0_ge3⟩ := hex_ge3
  have hc0_eq3 : c₀.supp.ncard / 2 = 3 := by
    have hs := Finset.single_le_sum (fun x _ => Nat.zero_le (x.supp.ncard / 2)) (Finset.mem_univ c₀)
    change c₀.supp.ncard / 2 ≤ compHalfSum H U at hs; omega
  have hrest_zero : ∀ c : (delGraph H U).ConnectedComponent, c ≠ c₀ →
      ((delGraph H U).induce c.supp).edgeFinset.card = 0 := fun c hne => by
    have hadd := (Finset.add_sum_erase Finset.univ
      (fun x : (delGraph H U).ConnectedComponent => x.supp.ncard / 2) (Finset.mem_univ c₀)).symm
    have hs := Finset.single_le_sum (fun x _ => Nat.zero_le (x.supp.ncard / 2))
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ c⟩)
    have hsum_def : compHalfSum H U = ∑ x : (delGraph H U).ConnectedComponent, x.supp.ncard / 2 := rfl
    have hc_z : c.supp.ncard / 2 = 0 := by omega
    have hk := ((delGraph H U).induce c.supp).card_edgeFinset_le_card_choose_two
    have hcard_eq : Fintype.card c.supp = c.supp.ncard := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hch := Nat.choose_le_choose 2 (by omega : Fintype.card c.supp ≤ 1)
    have hv : Nat.choose 1 2 = 0 := by decide
    omega
  have hdel_eq_c0 : (delGraph H U).edgeFinset.card = ((delGraph H U).induce c₀.supp).edgeFinset.card := by
    rw [hdecomp, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀)]
    have h0 : ∑ c ∈ Finset.univ.erase c₀, ((delGraph H U).induce c.supp).edgeFinset.card = 0 :=
      Finset.sum_eq_zero fun c hc => hrest_zero c (Finset.mem_erase.mp hc).1
    omega
  let W := ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts
  let Sc := Finset.univ.filter fun w : W => (delGraph H U).connectedComponentMk w = c₀
  let C₀ : Finset V := Sc.image Subtype.val
  have hdisj : Disjoint U C₀ := Finset.disjoint_left.mpr fun v hvU hvC => by
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hvC
    exact (by simpa [W] using w.2 : w.1 ∉ U) hvU
  have hc0_card_eq : Fintype.card c₀.supp = C₀.card := by
    have h1 : Fintype.card c₀.supp = Sc.card := by
      have hcoe : Fintype.card (Sc : Set W) = Sc.card := Fintype.card_coe Sc
      rw [← hcoe]
      exact Fintype.card_congr
        { toFun := fun w => ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩⟩
          invFun := fun w => ⟨w.1, (Finset.mem_filter.mp w.2).2⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Subtype.ext rfl }
    rw [h1]; dsimp only [C₀]; exact (Finset.card_image_of_injective Sc Subtype.val_injective).symm
  have hC0_le7 : C₀.card ≤ 7 := by
    have hnc : Fintype.card c₀.supp = c₀.supp.ncard := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    omega
  let ι : c₀.supp → C₀ := fun x =>
    ⟨x.1.1, Finset.mem_image_of_mem Subtype.val (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)⟩
  have hι_inj : Function.Injective ι := fun x y h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : C₀ => z.1) h))
  have hedges_c0_eq : ((delGraph H U).induce c₀.supp).edgeFinset.card =
      (H.induce (C₀ : Set V)).edgeFinset.card := by
    refine Finset.card_bij (fun e _ => Sym2.map ι e) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with | _ x y =>
        have hadj : H.Adj x.1.1 y.1.1 := by
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he; exact he.2.2
        rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj]
        exact hadj
    · intro _ _ _ _ heq; exact Sym2.map.injective hι_inj heq
    · intro e' he'
      induction e' using Sym2.ind with | _ a b =>
        have hadj : H.Adj a.1 b.1 := by
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he'; exact he'
        obtain ⟨wa, hwa, ha_eq⟩ := Finset.mem_image.mp a.2
        obtain ⟨wb, hwb, hb_eq⟩ := Finset.mem_image.mp b.2
        have hwa_c : (delGraph H U).connectedComponentMk wa = c₀ := (Finset.mem_filter.mp hwa).2
        have hwb_c : (delGraph H U).connectedComponentMk wb = c₀ := (Finset.mem_filter.mp hwb).2
        have hadj_del : (delGraph H U).Adj wa wb := ⟨by simpa [W] using wa.2, by simpa [W] using wb.2,
          by rw [ha_eq, hb_eq]; exact hadj⟩
        refine ⟨s(⟨wa, hwa_c⟩, ⟨wb, hwb_c⟩),
          SimpleGraph.mem_edgeFinset.mpr hadj_del, ?_⟩
        rw [Sym2.map_mk]
        exact congrArg₂ (fun u v : C₀ => s(u, v)) (Subtype.ext ha_eq) (Subtype.ext hb_eq)
  have hC0_c6 : IsC6Free (H.induce (C₀ : Set V)) := by
    let f : (H.induce (C₀ : Set V)) →g G :=
      { toFun := fun x => x.1, map_rel' := fun hadj => hH_le hadj }
    rintro ⟨u, p, hp, hlen⟩
    exact hC6 ⟨f u, p.map f, hp.map (fun x y h => Subtype.ext h), by simpa using hlen⟩
  have hC0_ext : IsExtR3Free (H.induce (C₀ : Set V)) := isExtR3Free_induce hExt C₀
  have hcoe_C0 : Fintype.card (C₀ : Set V) = C₀.card := Fintype.card_coe C₀
  have h12_C0 : 12 ≤ (H.induce (C₀ : Set V)).edgeFinset.card := by
    rw [← hedges_c0_eq, ← hdel_eq_c0]; exact h12
  obtain ⟨hcard7, hk4k4⟩ := c6free_extR3_le7_ge12_is_K4dotK4 (H.induce (C₀ : Set V))
    hC0_c6 hC0_ext (by rw [hcoe_C0]; exact hC0_le7)
    (by exact eq_of_subsingleton_edgeFinset_u2 ▸ h12_C0)
  exact ⟨C₀, hdisj, by omega, hdel_eq_c0.trans hedges_c0_eq, hk4k4⟩

private lemma tri_deg_in_C0_eq_three {V : Type*} [Fintype V] (H : SimpleGraph V)
    {x : V} {T₁ T₂ C₀ : Finset V} (hxC : x ∈ C₀) (hxT₁ : x ∉ T₁)
    (hT₁_sub : T₁ ⊆ C₀) (hT₁_card : T₁.card = 3)
    (hC₀_eq : C₀ = insert x (T₁ ∪ T₂))
    (hxadj1 : ∀ u ∈ T₁, H.Adj x u) (hk1 : ∀ u ∈ T₁, ∀ v ∈ T₁, u ≠ v → H.Adj u v)
    (hno_cross : ∀ u ∈ T₁, ∀ v ∈ T₂, ¬ H.Adj u v) :
    ∀ w ∈ T₁, (H.neighborFinset w ∩ C₀).card = 3 := fun w hw => by
  have heq : H.neighborFinset w ∩ C₀ = insert x (T₁.erase w) := by
    ext z; simp only [Finset.mem_inter, H.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro ⟨hadj, hzC⟩
      rw [hC₀_eq] at hzC
      rcases Finset.mem_insert.mp hzC with rfl | hz12
      · exact Or.inl rfl
      · rcases Finset.mem_union.mp hz12 with hz1 | hz2
        · exact Or.inr ⟨(H.ne_of_adj hadj).symm, hz1⟩
        · exact absurd hadj (hno_cross w hw z hz2)
    · rintro (rfl | ⟨hzw, hz1⟩)
      · exact ⟨(hxadj1 w hw).symm, hxC⟩
      · exact ⟨hk1 w hw z hz1 hzw.symm, hT₁_sub hz1⟩
  have hx_n : x ∉ T₁.erase w := fun h => hxT₁ (Finset.mem_of_mem_erase h)
  rw [heq, Finset.card_insert_of_notMem hx_n, Finset.card_erase_of_mem hw, hT₁_card]

/-- Unpack a `7`-vertex `K₄ · K₄` subgraph into disjoint triangles `T₁, T₂` around apex `x` with `12` edges. -/
theorem k4dotk4_extract_data_d7 {V : Type*} [Fintype V] (G H : SimpleGraph V)
    (hH_le : H ≤ G) (hC6 : IsC6Free G) {C₀ : Finset V} (hC₀ : C₀.card = 7)
    (hk4 : IsK4DotK4 (H.induce (C₀ : Set V))) :
    ∃ x : V, ∃ T₁ T₂ : Finset V,
      x ∈ C₀ ∧ x ∉ T₁ ∧ x ∉ T₂ ∧ T₁ ⊆ C₀ ∧ T₂ ⊆ C₀ ∧
      T₁.card = 3 ∧ T₂.card = 3 ∧ Disjoint T₁ T₂ ∧ C₀ = insert x (T₁ ∪ T₂) ∧
      (∀ u ∈ T₁, H.Adj x u) ∧ (∀ u ∈ T₂, H.Adj x u) ∧
      (∀ u ∈ T₁, ∀ v ∈ T₁, u ≠ v → H.Adj u v) ∧
      (∀ u ∈ T₂, ∀ v ∈ T₂, u ≠ v → H.Adj u v) ∧
      (H.induce (C₀ : Set V)).edgeFinset.card = 12 := by
  obtain ⟨x', T1', T2', hx1', hx2', hdisj12', hT1', hT2', hxadj1', hxadj2', hk1', hk2', _⟩ := hk4
  let x : V := x'.1
  have hxC : x ∈ C₀ := x'.2
  let T₁ : Finset V := T1'.image Subtype.val
  let T₂ : Finset V := T2'.image Subtype.val
  have hT1_sub : T₁ ⊆ C₀ := fun _ hw => by obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hw; exact u.2
  have hT2_sub : T₂ ⊆ C₀ := fun _ hw => by obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hw; exact u.2
  have hT1_card : T₁.card = 3 := by
    dsimp only [T₁]; rw [Finset.card_image_of_injective _ Subtype.val_injective, hT1']
  have hT2_card : T₂.card = 3 := by
    dsimp only [T₂]; rw [Finset.card_image_of_injective _ Subtype.val_injective, hT2']
  have hxT1 : x ∉ T₁ := fun h => by
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp h; exact hx1' (Subtype.ext heq.symm ▸ hu)
  have hxT2 : x ∉ T₂ := fun h => by
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp h; exact hx2' (Subtype.ext heq.symm ▸ hu)
  have hdisj12 : Disjoint T₁ T₂ := Finset.disjoint_left.mpr fun _ hw1 hw2 => by
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hw1
    obtain ⟨u₂, hu₂, heq⟩ := Finset.mem_image.mp hw2
    exact Finset.disjoint_left.mp hdisj12' hu₁ (Subtype.ext heq ▸ hu₂)
  have hxadj1 : ∀ u ∈ T₁, H.Adj x u := fun _ hu => by
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu; exact hxadj1' u' hu'
  have hxadj2 : ∀ u ∈ T₂, H.Adj x u := fun _ hu => by
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu; exact hxadj2' u' hu'
  have hk1 : ∀ u ∈ T₁, ∀ v ∈ T₁, u ≠ v → H.Adj u v := fun _ hu _ hv huv => by
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    exact hk1' u' hu' v' hv' (fun h => huv (congrArg Subtype.val h))
  have hk2 : ∀ u ∈ T₂, ∀ v ∈ T₂, u ≠ v → H.Adj u v := fun _ hu _ hv huv => by
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    exact hk2' u' hu' v' hv' (fun h => huv (congrArg Subtype.val h))
  have hno_cross : ∀ u ∈ T₁, ∀ v ∈ T₂, ¬ H.Adj u v := fun u hu v hv hadj => by
    obtain ⟨a₂, ha₂⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hu, hT1_card]; omega : 0 < (T₁.erase u).card)
    have ha2u : a₂ ≠ u := (Finset.mem_erase.mp ha₂).1
    have ha2T : a₂ ∈ T₁ := (Finset.mem_erase.mp ha₂).2
    obtain ⟨a₃, ha₃⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem ha₂, Finset.card_erase_of_mem hu, hT1_card]; omega :
        0 < ((T₁.erase u).erase a₂).card)
    have ha32 : a₃ ≠ a₂ := (Finset.mem_erase.mp ha₃).1
    have ha3u : a₃ ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp ha₃).2).1
    have ha3T : a₃ ∈ T₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha₃).2).2
    obtain ⟨b₂, hb₂⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hv, hT2_card]; omega : 0 < (T₂.erase v).card)
    have hb2v : b₂ ≠ v := (Finset.mem_erase.mp hb₂).1
    have hb2T : b₂ ∈ T₂ := (Finset.mem_erase.mp hb₂).2
    have hdisj_elem : ∀ s₁ ∈ T₁, ∀ s₂ ∈ T₂, s₁ ≠ s₂ := fun s₁ hs1 s₂ hs2 h =>
      Finset.disjoint_left.mp hdisj12 hs1 (h ▸ hs2)
    have hx_ne : ∀ s ∈ T₁, x ≠ s := fun s hs h => hxT1 (h ▸ hs)
    have hx_ne2 : ∀ s ∈ T₂, x ≠ s := fun s hs h => hxT2 (h ▸ hs)
    exact false_of_six_cycle_ld8 hC6 u v b₂ x a₂ a₃
      (hdisj_elem u hu v hv) (hdisj_elem u hu b₂ hb2T) (hx_ne u hu).symm ha2u.symm ha3u.symm
      hb2v.symm (hx_ne2 v hv).symm (hdisj_elem a₂ ha2T v hv).symm (hdisj_elem a₃ ha3T v hv).symm
      (hx_ne2 b₂ hb2T).symm (hdisj_elem a₂ ha2T b₂ hb2T).symm (hdisj_elem a₃ ha3T b₂ hb2T).symm
      (hx_ne a₂ ha2T) (hx_ne a₃ ha3T) ha32.symm
      (hH_le hadj) (hH_le (hk2 v hv b₂ hb2T hb2v.symm)) (hH_le (hxadj2 b₂ hb2T).symm)
      (hH_le (hxadj1 a₂ ha2T)) (hH_le (hk1 a₂ ha2T a₃ ha3T ha32.symm))
      (hH_le (hk1 a₃ ha3T u hu ha3u))
  have hC0_eq : C₀ = insert x (T₁ ∪ T₂) := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw12
      · exact hxC
      · rcases Finset.mem_union.mp hw12 with hw1 | hw2 <;> [exact hT1_sub hw1; exact hT2_sub hw2]
    · have hxn : x ∉ T₁ ∪ T₂ := fun h => by
        rcases Finset.mem_union.mp h with h1 | h2 <;> [exact hxT1 h1; exact hxT2 h2]
      rw [Finset.card_insert_of_notMem hxn, Finset.card_union_of_disjoint hdisj12, hT1_card, hT2_card, hC₀]
  have hC0_edges : (H.induce (C₀ : Set V)).edgeFinset.card = 12 := by
    have hsum12 := sum_degIn_eq_twice_card_induce H C₀
    have h_x : (H.neighborFinset x ∩ C₀).card = 6 := by
      have heq : H.neighborFinset x ∩ C₀ = T₁ ∪ T₂ := by
        ext w; simp only [Finset.mem_inter, H.mem_neighborFinset, Finset.mem_union]
        exact ⟨fun ⟨hadj, hwC⟩ => (Finset.mem_insert.mp (hC0_eq ▸ hwC)).elim
          (fun h => absurd hadj (by rw [h]; exact H.loopless.irrefl x)) (fun h => Finset.mem_union.mp h),
          fun h => h.elim (fun h1 => ⟨hxadj1 w h1, hT1_sub h1⟩) (fun h2 => ⟨hxadj2 w h2, hT2_sub h2⟩)⟩
      rw [heq, Finset.card_union_of_disjoint hdisj12, hT1_card, hT2_card]
    have h_t1 := tri_deg_in_C0_eq_three H hxC hxT1 hT1_sub hT1_card hC0_eq hxadj1 hk1 hno_cross
    have hC0_eq2 : C₀ = insert x (T₂ ∪ T₁) := by rw [hC0_eq, Finset.union_comm]
    have h_t2 := tri_deg_in_C0_eq_three H hxC hxT2 hT2_sub hT2_card hC0_eq2 hxadj2 hk2
      (fun u hu v hv hadj => hno_cross v hv u hu hadj.symm)
    have hxn : x ∉ T₁ ∪ T₂ := fun h => by
      rcases Finset.mem_union.mp h with h1 | h2 <;> [exact hxT1 h1; exact hxT2 h2]
    have hsum_part : ∑ w ∈ C₀, (H.neighborFinset w ∩ C₀).card =
        (H.neighborFinset x ∩ C₀).card +
          (∑ w ∈ T₁, (H.neighborFinset w ∩ C₀).card + ∑ w ∈ T₂, (H.neighborFinset w ∩ C₀).card) := by
      conv_lhs => arg 1; rw [hC0_eq]
      rw [Finset.sum_insert hxn, Finset.sum_union hdisj12]
    rw [hsum_part, h_x, Finset.sum_congr rfl h_t1, Finset.sum_congr rfl h_t2,
      Finset.sum_const_nat (fun _ _ => rfl), Finset.sum_const_nat (fun _ _ => rfl),
      hT1_card, hT2_card] at hsum12
    omega
  exact ⟨x, T₁, T₂, hxC, hxT1, hxT2, hT1_sub, hT2_sub, hT1_card, hT2_card, hdisj12, hC0_eq,
    hxadj1, hxadj2, hk1, hk2, hC0_edges⟩

end LD7
