/-
  `LD3/CommonC6.lean`: Shared `C₆` builders (`K33_contains_C6`, `P3_weak_C6`),
  Step 5 on arbitrary `I₀` (`step5_bipartite_C6_common_nbrs`), triple-intersection bound,
  and exact edge-splitting identity on `U`.
-/

import LD3.Defs
import LD3.TutteBergeEasy
import Mathlib.Data.Finset.Card

namespace LD3

open scoped Classical
open SimpleGraph CCKP43

/-- **Lemma 4.1 (`PROOF_1A.md`):** Disjoint `X, Y` of size ≥ 3 with all `X × Y` edges force `C₆`. -/
theorem K33_contains_C6 {V : Type*} {G : SimpleGraph V} {X Y : Finset V}
    (hdisj : Disjoint X Y) (hX : 3 ≤ X.card) (hY : 3 ≤ Y.card)
    (hcomplete : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) :
    ¬ IsC6Free G := by
  obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, h12, h13, h23⟩ :=
    Finset.two_lt_card.mp (by omega : 2 < X.card)
  obtain ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, hy12, hy13, hy23⟩ :=
    Finset.two_lt_card.mp (by omega : 2 < Y.card)
  have hxy : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y := fun x hx y hy heq =>
    Finset.disjoint_left.mp hdisj hx (heq ▸ hy)
  have hnd : [x₁, y₁, x₂, y₂, x₃, y₃].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨hxy x₁ hx₁ y₁ hy₁, h12, hxy x₁ hx₁ y₂ hy₂, h13, hxy x₁ hx₁ y₃ hy₃⟩,
      ⟨(hxy x₂ hx₂ y₁ hy₁).symm, hy12, (hxy x₃ hx₃ y₁ hy₁).symm, hy13⟩,
      ⟨hxy x₂ hx₂ y₂ hy₂, h23, hxy x₂ hx₂ y₃ hy₃⟩,
      ⟨(hxy x₃ hx₃ y₂ hy₂).symm, hy23⟩,
      hxy x₃ hx₃ y₃ hy₃⟩
  have hchain : [x₁, y₁, x₂, y₂, x₃, y₃].IsChain G.Adj := by
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨hcomplete x₁ hx₁ y₁ hy₁, (hcomplete x₂ hx₂ y₁ hy₁).symm,
      hcomplete x₂ hx₂ y₂ hy₂, (hcomplete x₃ hx₃ y₂ hy₂).symm, hcomplete x₃ hx₃ y₃ hy₃⟩
  have hclose : G.Adj
      ([x₁, y₁, x₂, y₂, x₃, y₃].getLast (by simp))
      ([x₁, y₁, x₂, y₂, x₃, y₃].head (by simp)) := by
    simpa using (hcomplete x₁ hx₁ y₃ hy₃).symm
  exact fun hC6 => hC6 (list_to_isCycle [x₁, y₁, x₂, y₂, x₃, y₃] (by simp) hnd hchain hclose)

/-- **Lemma 4.2 (`PROOF_1A.md`):** Weak `P₃` closure to `C₆` (`P3_weak_C6`). -/
theorem P3_weak_C6 {V : Type*} [Fintype V] {G : SimpleGraph V} {U : Finset V}
    {a b c : V} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : 1 ≤ ((G.neighborFinset a ∩ G.neighborFinset b ∩ G.neighborFinset c) \ U).card)
    (h2 : 2 ≤ ((G.neighborFinset c ∩ G.neighborFinset b) \ U).card)
    (h3 : 3 ≤ ((G.neighborFinset c ∩ G.neighborFinset a) \ U).card) :
    ¬ IsC6Free G := by
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset a ∩
    G.neighborFinset b ∩ G.neighborFinset c) \ U).card)
  have hx₁_a : G.Adj a x₁ := by
    have := (Finset.mem_sdiff.mp hx₁).1
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at this
    exact this.1.1
  have hx₁_b : G.Adj b x₁ := by
    have := (Finset.mem_sdiff.mp hx₁).1
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at this
    exact this.1.2
  have hx₁_U : x₁ ∉ U := (Finset.mem_sdiff.mp hx₁).2
  let S2 := ((G.neighborFinset c ∩ G.neighborFinset b) \ U).erase x₁
  have hS2_pos : 0 < S2.card := by
    dsimp [S2]
    by_cases hmem : x₁ ∈ (G.neighborFinset c ∩ G.neighborFinset b) \ U
    · rw [Finset.card_erase_of_mem hmem]; omega
    · rw [Finset.erase_eq_of_notMem hmem]; omega
  obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp hS2_pos
  have hx₂_ne1 : x₂ ≠ x₁ := (Finset.mem_erase.mp hx₂).1
  have hx₂_s : x₂ ∈ (G.neighborFinset c ∩ G.neighborFinset b) \ U := (Finset.mem_erase.mp hx₂).2
  have hx₂_c : G.Adj c x₂ := by
    have := (Finset.mem_sdiff.mp hx₂_s).1
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at this
    exact this.1
  have hx₂_b : G.Adj b x₂ := by
    have := (Finset.mem_sdiff.mp hx₂_s).1
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at this
    exact this.2
  have hx₂_U : x₂ ∉ U := (Finset.mem_sdiff.mp hx₂_s).2
  let S3 := (((G.neighborFinset c ∩ G.neighborFinset a) \ U).erase x₁).erase x₂
  have hS3_pos : 0 < S3.card := by
    dsimp [S3]
    have h_er1 : 2 ≤ (((G.neighborFinset c ∩ G.neighborFinset a) \ U).erase x₁).card := by
      by_cases hmem : x₁ ∈ (G.neighborFinset c ∩ G.neighborFinset a) \ U
      · rw [Finset.card_erase_of_mem hmem]; omega
      · rw [Finset.erase_eq_of_notMem hmem]; omega
    by_cases hmem : x₂ ∈ ((G.neighborFinset c ∩ G.neighborFinset a) \ U).erase x₁
    · rw [Finset.card_erase_of_mem hmem]; omega
    · rw [Finset.erase_eq_of_notMem hmem]; omega
  obtain ⟨x₃, hx₃⟩ := Finset.card_pos.mp hS3_pos
  have hx₃_ne2 : x₃ ≠ x₂ := (Finset.mem_erase.mp hx₃).1
  have hx₃_ne1 : x₃ ≠ x₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃).2).1
  have hx₃_s : x₃ ∈ (G.neighborFinset c ∩ G.neighborFinset a) \ U :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃).2).2
  have hx₃_c : G.Adj c x₃ := by
    have := (Finset.mem_sdiff.mp hx₃_s).1
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at this
    exact this.1
  have hx₃_a : G.Adj a x₃ := by
    have := (Finset.mem_sdiff.mp hx₃_s).1
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at this
    exact this.2
  have hx₃_U : x₃ ∉ U := (Finset.mem_sdiff.mp hx₃_s).2
  have hnd : [a, x₁, b, x₂, c, x₃].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨fun h => hx₁_U (h ▸ ha), hab, fun h => hx₂_U (h ▸ ha), hac, fun h => hx₃_U (h ▸ ha)⟩,
      ⟨fun h => hx₁_U (h.symm ▸ hb), hx₂_ne1.symm, fun h => hx₁_U (h.symm ▸ hc), hx₃_ne1.symm⟩,
      ⟨fun h => hx₂_U (h ▸ hb), hbc, fun h => hx₃_U (h ▸ hb)⟩,
      ⟨fun h => hx₂_U (h.symm ▸ hc), hx₃_ne2.symm⟩,
      fun h => hx₃_U (h.symm ▸ hc)⟩
  have hchain : [a, x₁, b, x₂, c, x₃].IsChain G.Adj := by
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨hx₁_a, hx₁_b.symm, hx₂_b, hx₂_c.symm, hx₃_c⟩
  have hclose : G.Adj
      ([a, x₁, b, x₂, c, x₃].getLast (by simp))
      ([a, x₁, b, x₂, c, x₃].head (by simp)) := by
    simpa using hx₃_a.symm
  exact fun hC6 => hC6 (list_to_isCycle [a, x₁, b, x₂, c, x₃] (by simp) hnd hchain hclose)

/-- **Lemma 4.3 (`PROOF_1A.md`, Finding F5):** Step 5 parameterized over ANY `I₀` disjoint from `U`. -/
theorem step5_bipartite_C6_common_nbrs {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S) (hC6 : IsC6Free G)
    {U I₀ : Finset V} (hdisj : Disjoint U I₀)
    {u v : V} (hu : u ∈ U) (hv : v ∈ U) (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    let H := edgeInducedGraph G S hS.1
    let Nu := H.neighborFinset u ∩ I₀
    let Nv := H.neighborFinset v ∩ I₀
    let Su := G.neighborFinset u ∩ I₀
    let Sv := G.neighborFinset v ∩ I₀
    ((Nu \ Sv).card ≤ 1 ∨ (Nv \ Su).card ≤ 1) ∧
    min Nu.card Nv.card ≤ (Su ∩ Sv).card + 1 := by
  intro H Nu Nv Su Sv
  have hH_le : H ≤ G := edgeInducedGraph_le G S hS.1
  have hNu_sub : Nu ⊆ Su := by
    intro z hz
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz ⊢
    exact ⟨hH_le hz.1, hz.2⟩
  have hNv_sub : Nv ⊆ Sv := by
    intro z hz
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz ⊢
    exact ⟨hH_le hz.1, hz.2⟩
  let A := Nu \ Sv
  let B := Nv \ Su
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    have hzSu : z ∈ Su := hNu_sub (Finset.mem_sdiff.mp hzA).1
    exact (Finset.mem_sdiff.mp hzB).2 hzSu
  have hAB_adj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by
    intro a ha b hb
    have ha_mem := Finset.mem_sdiff.mp ha
    have hb_mem := Finset.mem_sdiff.mp hb
    have haNu := Finset.mem_inter.mp ha_mem.1
    have hbNv := Finset.mem_inter.mp hb_mem.1
    have ha_H : s(u, a) ∈ S := (H.mem_neighborFinset u a).mp haNu.1
    have hb_H : s(v, b) ∈ S := (H.mem_neighborFinset v b).mp hbNv.1
    have haI : a ∈ I₀ := haNu.2
    have hbI : b ∈ I₀ := hbNv.2
    have han_v : ¬ G.Adj v a := fun hadj =>
      ha_mem.2 (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v a).mpr hadj, haI⟩)
    have hbn_u : ¬ G.Adj u b := fun hadj =>
      hb_mem.2 (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u b).mpr hadj, hbI⟩)
    obtain ⟨x, y, hx, hy, hxy⟩ := hS.2 _ ha_H _ hb_H
    rw [Sym2.mem_iff] at hx hy
    have hux : ∀ z ∈ I₀, u ≠ z := fun z hz heq => Finset.disjoint_left.mp hdisj hu (heq ▸ hz)
    have hvx : ∀ z ∈ I₀, v ≠ z := fun z hz heq => Finset.disjoint_left.mp hdisj hv (heq ▸ hz)
    have hab_ne : a ≠ b := fun heq => Finset.disjoint_left.mp hAB_disj ha (heq ▸ hb)
    rcases hx with hxu | hxa <;> rcases hy with hyv | hyb
    · rw [hxu, hyv] at hxy
      rcases hxy with h | h
      · exact absurd h huv
      · exact absurd h hnadj
    · rw [hxu, hyb] at hxy
      rcases hxy with h | h
      · exact absurd h (hux b hbI)
      · exact absurd h hbn_u
    · rw [hxa, hyv] at hxy
      rcases hxy with h | h
      · exact absurd h (hvx a haI).symm
      · exact absurd h.symm han_v
    · rw [hxa, hyb] at hxy
      rcases hxy with h | h
      · exact absurd h hab_ne
      · exact h
  have hle1 : A.card ≤ 1 ∨ B.card ≤ 1 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := Finset.one_lt_card.mp hnot.1
    obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := Finset.one_lt_card.mp hnot.2
    have ha₁I : a₁ ∈ I₀ := (Finset.mem_inter.mp (Finset.mem_sdiff.mp ha₁).1).2
    have ha₂I : a₂ ∈ I₀ := (Finset.mem_inter.mp (Finset.mem_sdiff.mp ha₂).1).2
    have hb₁I : b₁ ∈ I₀ := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hb₁).1).2
    have hb₂I : b₂ ∈ I₀ := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hb₂).1).2
    have hUI : ∀ x ∈ U, ∀ z ∈ I₀, x ≠ z := fun x hx z hz heq =>
      Finset.disjoint_left.mp hdisj hx (heq ▸ hz)
    have hAB_ne : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb heq =>
      Finset.disjoint_left.mp hAB_disj ha (heq ▸ hb)
    have hnd : [u, a₁, b₁, v, b₂, a₂].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨hUI u hu a₁ ha₁I, hUI u hu b₁ hb₁I, huv, hUI u hu b₂ hb₂I, hUI u hu a₂ ha₂I⟩,
        ⟨hAB_ne a₁ ha₁ b₁ hb₁, (hUI v hv a₁ ha₁I).symm, hAB_ne a₁ ha₁ b₂ hb₂, ha12⟩,
        ⟨(hUI v hv b₁ hb₁I).symm, hb12, (hAB_ne a₂ ha₂ b₁ hb₁).symm⟩,
        ⟨hUI v hv b₂ hb₂I, hUI v hv a₂ ha₂I⟩,
        (hAB_ne a₂ ha₂ b₂ hb₂).symm⟩
    have hua₁ : G.Adj u a₁ :=
      hH_le ((H.mem_neighborFinset u a₁).mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp ha₁).1).1)
    have hua₂ : G.Adj u a₂ :=
      hH_le ((H.mem_neighborFinset u a₂).mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp ha₂).1).1)
    have hvb₁ : G.Adj v b₁ :=
      hH_le ((H.mem_neighborFinset v b₁).mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hb₁).1).1)
    have hvb₂ : G.Adj v b₂ :=
      hH_le ((H.mem_neighborFinset v b₂).mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hb₂).1).1)
    have hchain : [u, a₁, b₁, v, b₂, a₂].IsChain G.Adj := by
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨hua₁, hAB_adj a₁ ha₁ b₁ hb₁, hvb₁.symm, hvb₂, (hAB_adj a₂ ha₂ b₂ hb₂).symm⟩
    have hclose : G.Adj
        ([u, a₁, b₁, v, b₂, a₂].getLast (by simp))
        ([u, a₁, b₁, v, b₂, a₂].head (by simp)) := by
      simpa using hua₂.symm
    exact hC6 (list_to_isCycle [u, a₁, b₁, v, b₂, a₂] (by simp) hnd hchain hclose)
  refine ⟨hle1, ?_⟩
  rcases hle1 with hA | hB
  · have hA' : (Nu \ Sv).card ≤ 1 := hA
    have hsum : Nu.card = (Nu \ Sv).card + (Nu ∩ Sv).card :=
      (Finset.card_sdiff_add_card_inter Nu Sv).symm
    have hinter : (Nu ∩ Sv).card ≤ (Su ∩ Sv).card :=
      Finset.card_le_card (Finset.inter_subset_inter_right hNu_sub)
    have hle_nu : Nu.card ≤ (Su ∩ Sv).card + 1 := by
      rw [hsum, Nat.add_comm]
      exact Nat.add_le_add hinter hA'
    exact Nat.le_trans (min_le_left _ _) hle_nu
  · have hB' : (Nv \ Su).card ≤ 1 := hB
    have hsum : Nv.card = (Nv \ Su).card + (Nv ∩ Su).card :=
      (Finset.card_sdiff_add_card_inter Nv Su).symm
    have hinter : (Nv ∩ Su).card ≤ (Su ∩ Sv).card := by
      rw [Finset.inter_comm Su Sv]
      exact Finset.card_le_card (Finset.inter_subset_inter_right hNv_sub)
    have hle_nv : Nv.card ≤ (Su ∩ Sv).card + 1 := by
      rw [hsum, Nat.add_comm]
      exact Nat.add_le_add hinter hB'
    exact Nat.le_trans (min_le_right _ _) hle_nv

/-- **Proposition 4.4 (`PROOF_1A.md`):** Inclusion-exclusion triple-intersection bound. -/
lemma card_inter_tri_bound {V : Type*} (Sa Sb Sc : Finset V) :
    (Sc ∩ Sa).card + (Sc ∩ Sb).card ≤ Sc.card + (Sa ∩ Sb ∩ Sc).card := by
  have hinc := Finset.card_union_add_card_inter (Sc ∩ Sa) (Sc ∩ Sb)
  have hunion : (Sc ∩ Sa) ∪ (Sc ∩ Sb) ⊆ Sc :=
    Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have hinter : (Sc ∩ Sa) ∩ (Sc ∩ Sb) = Sa ∩ Sb ∩ Sc := by
    ext x
    simp only [Finset.mem_inter]
    tauto
  have h1 := Finset.card_le_card hunion
  rw [hinter] at hinc
  omega

/-- Exact edge-splitting identity for any `U : Finset V`. -/
theorem card_edgeFinset_add_induce_eq {V : Type*} [Fintype V] (H : SimpleGraph V) (U : Finset V) :
    H.edgeFinset.card + (H.induce (U : Set V)).edgeFinset.card =
      (∑ x ∈ U, H.degree x) + (delGraph H U).edgeFinset.card := by
  let E_UU := H.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ U
  let E_UI := H.edgeFinset.filter fun e => (∃ v ∈ e, v ∈ U) ∧ (∃ v ∈ e, v ∉ U)
  let E_II := H.edgeFinset.filter fun e => ∀ v ∈ e, v ∉ U
  have hpart1 : H.edgeFinset = E_UU ∪ (E_UI ∪ E_II) := by
    ext e
    simp only [Finset.mem_union, E_UU, E_UI, E_II, Finset.mem_filter]
    constructor
    · intro he
      induction e using Sym2.ind with
      | _ x y =>
        by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
        · left
          refine ⟨he, fun v hv => ?_⟩
          rw [Sym2.mem_iff] at hv
          rcases hv with rfl | rfl <;> assumption
        · right; left
          exact ⟨he, ⟨x, Sym2.mem_mk_left x y, hx⟩, ⟨y, Sym2.mem_mk_right x y, hy⟩⟩
        · right; left
          exact ⟨he, ⟨y, Sym2.mem_mk_right x y, hy⟩, ⟨x, Sym2.mem_mk_left x y, hx⟩⟩
        · right; right
          refine ⟨he, fun v hv => ?_⟩
          rw [Sym2.mem_iff] at hv
          rcases hv with rfl | rfl <;> assumption
    · rintro (h | h | h) <;> exact h.1
  have hdisj1 : Disjoint E_UU (E_UI ∪ E_II) := by
    rw [Finset.disjoint_left]
    intro e hUU hrest
    have h1 := (Finset.mem_filter.mp hUU).2
    rw [Finset.mem_union] at hrest
    rcases hrest with hUI | hII
    · obtain ⟨_, _, v, hv, hvU⟩ := Finset.mem_filter.mp hUI
      exact hvU (h1 v hv)
    · have h2 := (Finset.mem_filter.mp hII).2
      induction e using Sym2.ind with
      | _ x y => exact h2 x (Sym2.mem_mk_left x y) (h1 x (Sym2.mem_mk_left x y))
  have hdisj2 : Disjoint E_UI E_II := by
    rw [Finset.disjoint_left]
    intro e hUI hII
    obtain ⟨_, ⟨v, hv, hvU⟩, _⟩ := Finset.mem_filter.mp hUI
    exact (Finset.mem_filter.mp hII).2 v hv hvU
  have hE_split : H.edgeFinset.card = E_UU.card + E_UI.card + E_II.card := by
    rw [hpart1, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2]
    omega
  have hUU_eq : E_UU.card = (H.induce (U : Set V)).edgeFinset.card := by
    symm
    refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : H.Adj x.1 y.1 := by
          simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] using he
        simp only [E_UU, Finset.mem_filter, Sym2.map_mk, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet]
        refine ⟨hadj, fun v hv => ?_⟩
        rw [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · exact x.2
        · exact y.2
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      obtain ⟨heH, heU⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : H.Adj x y := H.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp heH)
        have hx : x ∈ (U : Set V) := heU x (Sym2.mem_mk_left x y)
        have hy : y ∈ (U : Set V) := heU y (Sym2.mem_mk_right x y)
        refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, by simp⟩
        simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] using hadj
  have hII_eq : E_II.card = (delGraph H U).edgeFinset.card := by
    symm
    refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have hadj_del : (delGraph H U).Adj x y := by
          simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
        have hadj : H.Adj x.1 y.1 := hadj_del.2.2
        simp only [E_II, Finset.mem_filter, Sym2.map_mk, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet]
        refine ⟨hadj, fun v hv => ?_⟩
        rw [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · exact x.2.2
        · exact y.2.2
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      obtain ⟨heH, heI⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : H.Adj x y := H.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp heH)
        have hxI : x ∉ U := heI x (Sym2.mem_mk_left x y)
        have hyI : y ∉ U := heI y (Sym2.mem_mk_right x y)
        refine ⟨s(⟨x, Set.mem_univ _, hxI⟩, ⟨y, Set.mem_univ _, hyI⟩), ?_, by simp⟩
        simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, delGraph,
          Subgraph.induce_adj, hxI, hyI] using hadj
  have hdeg_split :
      ∑ x ∈ U, H.degree x =
        (∑ x ∈ U, (H.neighborFinset x ∩ U).card) +
        (∑ x ∈ U, (H.neighborFinset x \ U).card) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_inter_add_card_sdiff (H.neighborFinset x) U).symm
  have hsum_UU : ∑ x ∈ U, (H.neighborFinset x ∩ U).card = 2 * E_UU.card := by
    rw [hUU_eq, ← SimpleGraph.sum_degrees_eq_twice_card_edges (H.induce (U : Set V))]
    rw [← Finset.sum_coe_sort U]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => ⟨y, (Finset.mem_inter.mp (by assumption)).2⟩) ?_ ?_ ?_
    · intro y hy
      have hy' := Finset.mem_inter.mp hy
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj]
      exact (H.mem_neighborFinset x.1 y).mp hy'.1
    · intro y₁ _ y₂ _ heq
      exact congrArg Subtype.val heq
    · intro y hy
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] at hy
      exact ⟨y.1, Finset.mem_inter.mpr ⟨(H.mem_neighborFinset x.1 y.1).mpr hy, y.2⟩,
        Subtype.ext rfl⟩
  have hsum_UI : ∑ x ∈ U, (H.neighborFinset x \ U).card = E_UI.card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hadj, hyU⟩ := Finset.mem_sdiff.mp hp2
      have hadj' : H.Adj p.1 p.2 := (H.mem_neighborFinset p.1 p.2).mp hadj
      simp only [E_UI, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact ⟨hadj', ⟨p.1, Sym2.mem_mk_left _ _, hp1⟩, ⟨p.2, Sym2.mem_mk_right _ _, hyU⟩⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨hp₁_1, hp₁_2⟩ := Finset.mem_sigma.mp hp₁
      obtain ⟨hp₂_1, hp₂_2⟩ := Finset.mem_sigma.mp hp₂
      have hy₁U := (Finset.mem_sdiff.mp hp₁_2).2
      have hy₂U := (Finset.mem_sdiff.mp hp₂_2).2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Sigma.ext h1 (heq_of_eq h2)
      · exact absurd (h1 ▸ hp₁_1) hy₂U
    · intro e he
      obtain ⟨heH, ⟨x, hx, hxU⟩, ⟨y, hy, hyU⟩⟩ := Finset.mem_filter.mp he
      have hadj : H.Adj x y := by
        induction e using Sym2.ind with
        | _ a b =>
          have hmem := H.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp heH)
          rw [Sym2.mem_iff] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact absurd hxU hyU
          · exact hmem
          · exact hmem.symm
          · exact absurd hxU hyU
      have he_eq : s(x, y) = e := by
        induction e using Sym2.ind with
        | _ a b =>
          rw [Sym2.mem_iff] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact absurd hxU hyU
          · rfl
          · exact Sym2.eq_swap
          · exact absurd hxU hyU
      refine ⟨⟨x, y⟩, Finset.mem_sigma.mpr ⟨hxU, Finset.mem_sdiff.mpr
        ⟨(H.mem_neighborFinset x y).mpr hadj, hyU⟩⟩, he_eq⟩
  omega

lemma card_edgeFinset_le_sum_deg_add_del {V : Type*} [Fintype V] (H : SimpleGraph V) (U : Finset V) :
    H.edgeFinset.card ≤ (∑ x ∈ U, H.degree x) + (delGraph H U).edgeFinset.card := by
  have h := card_edgeFinset_add_induce_eq H U
  omega

end LD3
