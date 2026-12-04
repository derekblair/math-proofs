/-
  `LD8/CaseU3_Tools.lean`: Barrier 3 (`P8-C`) `|U| = 3` component and accounting tools
  (`PROOF_1C_D8.md` §3, upfront `MAJOR-1` split so all modules stay `≤ 420` LOC).
-/

import LD8.FiveVertGe7
import LD8.CaseU5_D8

namespace LD8

open scoped Classical
open SimpleGraph CCKP43 LD3

/-- If `|U| = 3`, `U.card + compHalfSum H U ≤ 5`, and `|E(H - U)| ≥ 7`, then `H - U` has a
    unique non-trivial component `C₀`, with `Disjoint U C₀`, `C₀.card = 5`, and all edges
    of `H` either meet `U` or lie inside `C₀`. -/
theorem exists_unique_comp_five_of_del_ge7 {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U : Finset V} (hU : U.card = 3)
    (hTB : U.card + compHalfSum (edgeInducedGraph G S hS.1) U ≤ 5)
    (hdel7 : 7 ≤ (delGraph (edgeInducedGraph G S hS.1) U).edgeFinset.card) :
    ∃ C₀ : Finset V, Disjoint U C₀ ∧ C₀.card = 5 ∧
      7 ≤ ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset.card ∧
      (delGraph (edgeInducedGraph G S hS.1) U).edgeFinset.card =
        ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset.card ∧
      ∀ e ∈ (edgeInducedGraph G S hS.1).edgeFinset, (∃ u ∈ U, u ∈ e) ∨ (∀ v ∈ e, v ∈ C₀) := by
  set H := edgeInducedGraph G S hS.1
  set D := delGraph H U
  have hcomp_le2 : compHalfSum H U ≤ 2 := by omega
  have hcomp_exists : ∃ c : D.ConnectedComponent, 2 ≤ c.supp.ncard / 2 := by
    by_contra hnone
    push Not at hnone
    have hcomp_le : ∀ c : D.ConnectedComponent,
        (D.induce c.supp).edgeFinset.card ≤ 3 * (c.supp.ncard / 2) := fun c => by
      have hcard_eq : Fintype.card c.supp = c.supp.ncard := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      have hk2 : (D.induce c.supp).edgeFinset.card ≤ (c.supp.ncard).choose 2 := by
        simpa [hcard_eq] using (SimpleGraph.card_edgeFinset_le_card_choose_two (G := D.induce c.supp))
      have hlt : c.supp.ncard ≤ 3 := by have := hnone c; omega
      rcases (by omega : c.supp.ncard = 0 ∨ c.supp.ncard = 1 ∨ c.supp.ncard = 2 ∨ c.supp.ncard = 3)
        with h0 | h1 | h2 | h3
      · rw [h0] at hk2 ⊢; simpa using hk2
      · rw [h1] at hk2 ⊢; simpa using hk2
      · rw [h2] at hk2 ⊢; norm_num at hk2 ⊢; omega
      · rw [h3] at hk2 ⊢; norm_num at hk2 ⊢; omega
    have hD_le : D.edgeFinset.card ≤ 3 * compHalfSum H U := by
      rw [card_edgeFinset_delGraph_eq_sum_components H U]
      calc ∑ c : D.ConnectedComponent, (D.induce c.supp).edgeFinset.card
          ≤ ∑ c : D.ConnectedComponent, 3 * (c.supp.ncard / 2) := Finset.sum_le_sum fun c _ => hcomp_le c
        _ = 3 * ∑ c : D.ConnectedComponent, (c.supp.ncard / 2) := (Finset.mul_sum _ _ _).symm
        _ = 3 * compHalfSum H U := rfl
    have hdel7' : 7 ≤ D.edgeFinset.card := hdel7
    omega
  obtain ⟨c, hc_ge2⟩ := hcomp_exists
  have hc_single : c.supp.ncard / 2 ≤ compHalfSum H U :=
    Finset.single_le_sum (fun x _ => Nat.zero_le (x.supp.ncard / 2)) (Finset.mem_univ c)
  have hc_eq2 : c.supp.ncard / 2 = 2 := by omega
  have hother0 : ∀ c' : D.ConnectedComponent, c' ≠ c → c'.supp.ncard ≤ 1 := fun c' hc' => by
    have hsub2 : ({c, c'} : Finset D.ConnectedComponent) ⊆ Finset.univ := Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset (f := fun x : D.ConnectedComponent => x.supp.ncard / 2) hsub2
    rw [Finset.sum_pair hc'.symm] at hsum
    change c.supp.ncard / 2 + c'.supp.ncard / 2 ≤ compHalfSum H U at hsum
    omega
  have hD_eq_c : D.edgeFinset.card = (D.induce c.supp).edgeFinset.card := by
    rw [card_edgeFinset_delGraph_eq_sum_components H U]
    have h0 : ∀ c' : D.ConnectedComponent, c' ≠ c → (D.induce c'.supp).edgeFinset.card = 0 := fun c' hc' => by
      have hcard_eq : Fintype.card c'.supp = c'.supp.ncard := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      have hk2 : (D.induce c'.supp).edgeFinset.card ≤ (c'.supp.ncard).choose 2 := by
        simpa [hcard_eq] using (SimpleGraph.card_edgeFinset_le_card_choose_two (G := D.induce c'.supp))
      have hle1 := hother0 c' hc'
      have hch0 : Nat.choose 0 2 = 0 := by decide
      have hch1 : Nat.choose 1 2 = 0 := by decide
      rcases (by omega : c'.supp.ncard = 0 ∨ c'.supp.ncard = 1) with hnc | hnc
      · rw [hnc, hch0] at hk2; omega
      · rw [hnc, hch1] at hk2; omega
    rw [← Finset.add_sum_erase Finset.univ (fun x : D.ConnectedComponent => (D.induce x.supp).edgeFinset.card)
      (Finset.mem_univ c)]
    have hrest0 : ∑ x ∈ Finset.univ.erase c, (D.induce x.supp).edgeFinset.card = 0 :=
      Finset.sum_eq_zero fun x hx => h0 x (Finset.mem_erase.mp hx).1
    omega
  have hv_mem : ∀ {v : V}, v ∉ U → v ∈ ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts := fun hv => by
    simpa using hv
  have hnotU : ∀ x : ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts, x.1 ∉ U := fun x => by
    simpa using x.2
  set C₀ : Finset V := c.supp.toFinset.image Subtype.val
  have hC₀_mem : ∀ v (hv : v ∉ U), v ∈ C₀ ↔ ⟨v, hv_mem hv⟩ ∈ c.supp := fun v hv => by
    simp only [C₀, Finset.mem_image, Set.mem_toFinset]
    constructor
    · rintro ⟨⟨w, hwU⟩, hw, hweq⟩
      exact (Subtype.ext hweq : (⟨w, hwU⟩ : ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts) = ⟨v, hv_mem hv⟩) ▸ hw
    · intro h; exact ⟨⟨v, hv_mem hv⟩, h, rfl⟩
  have hdisj : Disjoint U C₀ := by
    rw [Finset.disjoint_left]
    intro u huU huC
    obtain ⟨⟨w, hwU⟩, _, hwu⟩ := Finset.mem_image.mp huC
    exact hnotU ⟨w, hwU⟩ (hwu ▸ huU)
  have hD_c_eq_H : (D.induce c.supp).edgeFinset.card = (H.induce (C₀ : Set V)).edgeFinset.card := by
    let f : c.supp → C₀ := fun v => ⟨v.1.1, Finset.mem_image.mpr ⟨v.1, Set.mem_toFinset.mpr v.2, rfl⟩⟩
    refine Finset.card_bij (fun e _ => e.map f) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : x.1.1 ∉ U ∧ y.1.1 ∉ U ∧ H.Adj x.1.1 y.1.1 := by
          simpa [D, LD3.delGraph, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
        simpa [f, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hadj.2.2
    · intro _ _ _ _ heq
      exact Sym2.map.injective (f := f)
        (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : C₀ => z.1) h))) heq
    · intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : H.Adj x.1 y.1 := by
          simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
        have hxU : x.1 ∉ U := Finset.disjoint_right.mp hdisj x.2
        have hyU : y.1 ∉ U := Finset.disjoint_right.mp hdisj y.2
        refine ⟨s(⟨⟨x.1, hv_mem hxU⟩, (hC₀_mem x.1 hxU).mp x.2⟩,
                 ⟨⟨y.1, hv_mem hyU⟩, (hC₀_mem y.1 hyU).mp y.2⟩), ?_, by simp [f]⟩
        simpa [D, LD3.delGraph, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using ⟨hxU, hyU, hadj⟩
  have hC₀_ncard : C₀.card = c.supp.ncard := by
    rw [show C₀ = c.supp.toFinset.image Subtype.val from rfl,
      Finset.card_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card']
  have hk2_C₀ : (H.induce (C₀ : Set V)).edgeFinset.card ≤ C₀.card.choose 2 := by
    have hcard : Fintype.card (C₀ : Set V) = C₀.card := Fintype.card_coe C₀
    simpa [hcard] using (SimpleGraph.card_edgeFinset_le_card_choose_two (G := H.induce (C₀ : Set V)))
  have hdel7' : 7 ≤ D.edgeFinset.card := hdel7
  have hC₀_5 : C₀.card = 5 := by
    rcases (by omega : C₀.card = 4 ∨ C₀.card = 5) with h4 | h5
    · have hch4 : Nat.choose 4 2 = 6 := by decide
      rw [h4, hch4] at hk2_C₀; omega
    · exact h5
  have hC₀_e7 : 7 ≤ (H.induce (C₀ : Set V)).edgeFinset.card := by omega
  have hD_e_eq : (delGraph H U).edgeFinset.card = (H.induce (C₀ : Set V)).edgeFinset.card :=
    hD_eq_c.trans hD_c_eq_H
  refine ⟨C₀, hdisj, hC₀_5, hC₀_e7, hD_e_eq, ?_⟩
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    by_cases hxu : x ∈ U
    · exact Or.inl ⟨x, hxu, Sym2.mem_mk_left x y⟩
    · by_cases hyu : y ∈ U
      · exact Or.inl ⟨y, hyu, Sym2.mem_mk_right x y⟩
      · right
        have hadj_H : H.Adj x y := H.mem_edgeSet.mp (H.mem_edgeFinset.mp he)
        let x' : ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts := ⟨x, hv_mem hxu⟩
        let y' : ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts := ⟨y, hv_mem hyu⟩
        have hadj_D : D.Adj x' y' := by simpa [D, LD3.delGraph] using ⟨hxu, hyu, hadj_H⟩
        have hcomp_eq : D.connectedComponentMk x' = D.connectedComponentMk y' :=
          ConnectedComponent.connectedComponentMk_eq_of_adj hadj_D
        have hge2_x : 2 ≤ (D.connectedComponentMk x').supp.ncard := by
          have hsub : ({x', y'} : Set ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts) ⊆
              (D.connectedComponentMk x').supp := fun z hz => by
            rcases hz with hzx | hzy
            · rw [hzx]; exact (D.connectedComponentMk x').mem_supp_iff x' |>.mpr rfl
            · rw [hzy]; exact (D.connectedComponentMk x').mem_supp_iff y' |>.mpr hcomp_eq.symm
          have hne : x' ≠ y' := fun h => hadj_H.ne (congrArg Subtype.val h)
          have := Set.ncard_le_ncard hsub (Set.toFinite _)
          rw [Set.ncard_pair hne] at this; exact this
        have hcc : D.connectedComponentMk x' = c := by
          by_contra hne
          have := hother0 _ hne; omega
        intro v hv
        rw [Sym2.mem_iff] at hv
        rcases hv with hvx | hvy
        · rw [hvx]; exact (hC₀_mem x hxu).mpr (hcc ▸ ((D.connectedComponentMk x').mem_supp_iff x').mpr rfl)
        · rw [hvy]; exact (hC₀_mem y hyu).mpr (hcc ▸ hcomp_eq ▸ ((D.connectedComponentMk y').mem_supp_iff y').mpr rfl)

/-- **Accounting Lemma (`PROOF_1C_D8.md` §3):** exact degree/edge identity for `|U| = 3`
    when all `H`-edges either meet `U` or lie in `C₀`. -/
theorem u3_accounting_exact {V : Type*} [Fintype V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : 8 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U C₀ : Finset V} (hU : U.card = 3) (hdisj : Disjoint U C₀) (hC₀ : C₀.card = 5)
    (hall : ∀ e ∈ (edgeInducedGraph G S hS.1).edgeFinset, (∃ u ∈ U, u ∈ e) ∨ (∀ v ∈ e, v ∈ C₀))
    (hS_lb : 5 * Δ - 9 ≤ S.card) :
    let H := edgeInducedGraph G S hS.1
    let I₀ := Finset.univ \ (U ∪ C₀)
    let eC := (H.induce (C₀ : Set V)).edgeFinset.card
    let eU := (H.induce (U : Set V)).edgeFinset.card
    S.card + eU = (∑ u ∈ U, H.degree u) + eC ∧
    eC ≤ 10 ∧
    eU + ∑ u ∈ U, (Δ - H.degree u) + 2 * Δ ≤ eC + 9 ∧
    (∀ u ∈ U, H.degree u = (H.neighborFinset u ∩ U).card +
      (H.neighborFinset u ∩ C₀).card + (H.neighborFinset u ∩ I₀).card) ∧
    (∀ u ∈ U, (H.neighborFinset u ∩ U).card ≤ eU) := by
  intro H I₀ eC eU
  have hS_eq : S.card = H.edgeFinset.card :=
    congrArg Finset.card (edgeInducedGraph_edgeFinset G S hS.1).symm
  let E_U := H.edgeFinset.filter fun e => ∃ u ∈ U, u ∈ e
  let E_C := H.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ C₀
  have hpart : H.edgeFinset = E_U ∪ E_C := by
    ext e; simp only [E_U, E_C, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro he
      rcases hall e he with h1 | h2
      · exact Or.inl ⟨he, h1⟩
      · exact Or.inr ⟨he, h2⟩
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  have hdisj_E : Disjoint E_U E_C := by
    rw [Finset.disjoint_left]; rintro e he1 he2
    obtain ⟨u, huU, hue⟩ := (Finset.mem_filter.mp he1).2
    exact Finset.disjoint_left.mp hdisj huU ((Finset.mem_filter.mp he2).2 u hue)
  have hcard_all : ∀ A : Finset V,
      (H.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ A).card = (H.induce (A : Set V)).edgeFinset.card := fun A => by
    symm; refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he; induction e using Sym2.ind with | _ x y =>
      have hadj : H.Adj x.1 y.1 := by simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
      refine Finset.mem_filter.mpr
        ⟨by simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hadj, fun v hv => ?_⟩
      rw [Sym2.mem_map] at hv; rcases hv with ⟨w, _, rfl⟩; exact w.2
    · intro _ _ _ _ h; exact Sym2.map.injective Subtype.val_injective h
    · intro e he; have he' := Finset.mem_filter.mp he
      induction e using Sym2.ind with | _ x y =>
      have hxA := he'.2 x (Sym2.mem_mk_left x y); have hyA := he'.2 y (Sym2.mem_mk_right x y)
      have hadj : H.Adj x y := H.mem_edgeSet.mp (H.mem_edgeFinset.mp he'.1)
      exact ⟨s(⟨x, hxA⟩, ⟨y, hyA⟩), by simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hadj, by simp⟩
  have hE_C_eq : E_C.card = eC := hcard_all C₀
  let E_UU := H.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ U
  let E_ext := H.edgeFinset.filter fun e => (∃ u ∈ U, u ∈ e) ∧ ¬ ∀ v ∈ e, v ∈ U
  have hE_U_part : E_U = E_UU ∪ E_ext := by
    ext e; induction e using Sym2.ind with | _ x y =>
    simp only [E_U, E_UU, E_ext, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨he, hu⟩
      by_cases hall : ∀ v ∈ s(x, y), v ∈ U
      · exact Or.inl ⟨he, hall⟩
      · exact Or.inr ⟨he, hu, hall⟩
    · rintro (⟨he, hall⟩ | ⟨he, hu, _⟩)
      · exact ⟨he, x, hall x (Sym2.mem_mk_left x y), Sym2.mem_mk_left x y⟩
      · exact ⟨he, hu⟩
  have hE_U_disj : Disjoint E_UU E_ext := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
  have hE_UU_eq : E_UU.card = eU := hcard_all U
  have hs_inj : ∀ u w₁ w₂ : V, s(u, w₁) = s(u, w₂) → w₁ = w₂ := fun u w₁ w₂ heq => by
    have hmem : w₂ ∈ s(u, w₁) := by rw [heq]; exact Sym2.mem_mk_right u w₂
    rw [Sym2.mem_iff] at hmem; rcases hmem with h | h
    · have h1 : w₁ ∈ s(u, w₂) := by rw [← heq]; exact Sym2.mem_mk_right u w₁
      rw [Sym2.mem_iff] at h1; rcases h1 with h' | h'
      · exact h'.trans h.symm
      · exact h'
    · exact h.symm
  have hE_ext_eq : E_ext.card = ∑ u ∈ U, (H.neighborFinset u \ U).card := by
    have hbi : E_ext = U.biUnion (fun u => (H.neighborFinset u \ U).image (fun w => s(u, w))) := by
      ext e; simp only [E_ext, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff]
      induction e using Sym2.ind with | _ x y =>
      constructor
      · rintro ⟨he, ⟨u, huU, hue⟩, hnot⟩
        have hadj : H.Adj x y := H.mem_edgeSet.mp (H.mem_edgeFinset.mp he)
        rw [Sym2.mem_iff] at hue
        rcases hue with rfl | rfl
        · have hyU : y ∉ U := fun hy => hnot fun v hv => by
            rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> assumption
          exact ⟨u, huU, y, ⟨(mem_neighborFinset H u y).mpr hadj, hyU⟩, rfl⟩
        · have hxU : x ∉ U := fun hx => hnot fun v hv => by
            rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> assumption
          exact ⟨u, huU, x, ⟨(mem_neighborFinset H u x).mpr hadj.symm, hxU⟩, Sym2.eq_swap⟩
      · rintro ⟨u, huU, w, ⟨hwN, hwU⟩, heq⟩
        have hadj : H.Adj u w := (mem_neighborFinset H u w).mp hwN
        refine ⟨heq ▸ H.mem_edgeFinset.mpr (H.mem_edgeSet.mpr hadj),
          ⟨u, huU, heq ▸ Sym2.mem_mk_left u w⟩,
          fun hall => hwU (hall w (heq ▸ Sym2.mem_mk_right u w))⟩
    have hpdisj : Set.PairwiseDisjoint (↑U) (fun u => (H.neighborFinset u \ U).image (fun w => s(u, w))) := by
      intro u₁ _ u₂ hu2 hne; rw [Function.onFun, Finset.disjoint_left]; intro e h1 h2
      obtain ⟨w₁, hw1, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨w₂, _, heq⟩ := Finset.mem_image.mp h2
      have hmem : u₂ ∈ s(u₁, w₁) := by rw [← heq]; exact Sym2.mem_mk_left u₂ w₂
      rw [Sym2.mem_iff] at hmem; rcases hmem with h | h
      · exact hne h.symm
      · exact (Finset.mem_sdiff.mp hw1).2 (h ▸ hu2)
    rw [hbi, Finset.card_biUnion hpdisj]
    exact Finset.sum_congr rfl fun u _ => Finset.card_image_of_injOn fun w₁ _ w₂ _ heq => hs_inj u w₁ w₂ heq
  have hU_sum := sum_degIn_eq_twice_card_induce H U
  have hdeg_split : ∀ u : V, H.degree u = (H.neighborFinset u ∩ U).card + (H.neighborFinset u \ U).card := fun u => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_inter_add_card_sdiff (H.neighborFinset u) U).symm
  have hsum_deg_U : ∑ u ∈ U, H.degree u = 2 * eU + E_ext.card := by
    calc ∑ u ∈ U, H.degree u
        = ∑ u ∈ U, ((H.neighborFinset u ∩ U).card + (H.neighborFinset u \ U).card) :=
          Finset.sum_congr rfl fun u _ => hdeg_split u
      _ = (∑ u ∈ U, (H.neighborFinset u ∩ U).card) + ∑ u ∈ U, (H.neighborFinset u \ U).card :=
          Finset.sum_add_distrib
      _ = 2 * eU + E_ext.card := by omega
  have hS_acc : S.card + eU = (∑ u ∈ U, H.degree u) + eC := by
    rw [hS_eq, hpart, Finset.card_union_of_disjoint hdisj_E, hE_C_eq, hE_U_part,
      Finset.card_union_of_disjoint hE_U_disj, hE_UU_eq]; omega
  have heC_le10 : eC ≤ 10 := by
    have hc : Fintype.card (C₀ : Set V) = C₀.card := Fintype.card_coe C₀
    have hk := SimpleGraph.card_edgeFinset_le_card_choose_two (G := H.induce (C₀ : Set V))
    rw [hc, hC₀] at hk
    exact hk.trans (by decide : Nat.choose 5 2 ≤ 10)
  have hsum_def : ∑ u ∈ U, H.degree u + ∑ u ∈ U, (Δ - H.degree u) = 3 * Δ := by
    calc ∑ u ∈ U, H.degree u + ∑ u ∈ U, (Δ - H.degree u)
        = ∑ u ∈ U, (H.degree u + (Δ - H.degree u)) := Finset.sum_add_distrib.symm
      _ = ∑ _u ∈ U, Δ := Finset.sum_congr rfl fun u _ => by
            have hle : H.degree u ≤ Δ := (edgeInducedGraph_degree_le G S hS.1 u).trans (hdeg u)
            omega
      _ = 3 * Δ := by rw [Finset.sum_const_nat (fun _ _ => rfl), hU]
  have hnbr_part : ∀ u ∈ U, H.degree u =
      (H.neighborFinset u ∩ U).card + (H.neighborFinset u ∩ C₀).card + (H.neighborFinset u ∩ I₀).card := fun u _ => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have h1 : H.neighborFinset u ∩ U ∪ (H.neighborFinset u ∩ C₀ ∪ H.neighborFinset u ∩ I₀) = H.neighborFinset u := by
      ext w; simp only [I₀, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    have hd1 : Disjoint (H.neighborFinset u ∩ U) (H.neighborFinset u ∩ C₀ ∪ H.neighborFinset u ∩ I₀) := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      have hwu := (Finset.mem_inter.mp hw1).2
      rcases Finset.mem_union.mp hw2 with hwC | hwI
      · exact Finset.disjoint_left.mp hdisj hwu (Finset.mem_inter.mp hwC).2
      · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hwI).2).2 (Finset.mem_union_left C₀ hwu)
    have hd2 : Disjoint (H.neighborFinset u ∩ C₀) (H.neighborFinset u ∩ I₀) := by
      rw [Finset.disjoint_left]; intro w hwC hwI
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hwI).2).2 (Finset.mem_union_right U (Finset.mem_inter.mp hwC).2)
    conv_lhs => rw [← h1]
    rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, add_assoc]
  have hdegU_le : ∀ u ∈ U, (H.neighborFinset u ∩ U).card ≤ eU := fun u huU => by
    have hsub : (H.neighborFinset u ∩ U).image (fun w => s(u, w)) ⊆ E_UU := fun e he => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
      have hw' := Finset.mem_inter.mp hw
      have hadj : H.Adj u w := (mem_neighborFinset H u w).mp hw'.1
      refine Finset.mem_filter.mpr ⟨H.mem_edgeFinset.mpr (H.mem_edgeSet.mpr hadj), fun z hz => ?_⟩
      rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> [exact huU; exact hw'.2]
    have hcard := Finset.card_le_card hsub
    rw [← hE_UU_eq]
    have hinj : (H.neighborFinset u ∩ U).card =
        ((H.neighborFinset u ∩ U).image (fun w => s(u, w))).card := by
      symm; exact Finset.card_image_of_injOn fun w₁ _ w₂ _ heq => hs_inj u w₁ w₂ heq
    omega
  exact ⟨hS_acc, heC_le10, by omega, hnbr_part, hdegU_le⟩

end LD8
