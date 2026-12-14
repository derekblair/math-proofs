/-
  `LD7/Sanity_K4K4.lean`: Sharpness/non-vacuity witness S5 (`k4dotK4_nonvacuity_d7` on `Fin 7`)
  for `CaseU2_K4K4.c6free_extR3_le7_ge12_is_K4dotK4` inside isolated `section ClassicalSanity`.
-/

import LD7.CaseU2_K4K4

namespace LD7

open SimpleGraph CCKP43 LD3 LD8

def k4dotK4Witness7Adj (u v : Fin 7) : Bool :=
  u != v && ((u.1 <= 3 && v.1 <= 3) || ((u.1 == 0 || 4 <= u.1) && (v.1 == 0 || 4 <= v.1)))

def k4dotK4Witness7 : SimpleGraph (Fin 7) where
  Adj u v := k4dotK4Witness7Adj u v = true
  symm := ⟨fun u v h => by revert u v h; decide⟩
  loopless := ⟨fun u h => by revert u h; decide⟩

instance : DecidableRel k4dotK4Witness7.Adj :=
  fun u v => inferInstanceAs (Decidable (k4dotK4Witness7Adj u v = true))

private lemma k4dotK4Witness7_edges_card : k4dotK4Witness7.edgeFinset.card = 12 := by decide
private lemma k4dotK4Witness7_maxDegree : k4dotK4Witness7.maxDegree ≤ 7 := by decide

private lemma k4dotK4Witness7_same_side :
    ∀ x y : Fin 7, x ≠ 0 → y ≠ 0 → k4dotK4Witness7.Adj x y → (x.1 ≤ 3 ↔ y.1 ≤ 3) := by
  decide

private lemma k4dotK4Witness7_adj_cases :
    ∀ x y : Fin 7, k4dotK4Witness7.Adj x y →
      (x.1 ≤ 3 ∧ y.1 ≤ 3) ∨ ((x.1 = 0 ∨ 4 ≤ x.1) ∧ (y.1 = 0 ∨ 4 ≤ y.1)) := by
  decide

private lemma choose2_add_le7_d7 :
    ∀ a ∈ Finset.range 5, ∀ b ∈ Finset.range 5, a + b ≤ 6 → a.choose 2 + b.choose 2 ≤ 7 := by
  decide

private lemma k1_mem_of_le3 :
    ∀ z : Fin 7, z.1 ≤ 3 → z ∈ ({0, 1, 2, 3} : Finset (Fin 7)) := by
  decide

private lemma k2_mem_of_ge4 :
    ∀ z : Fin 7, z.1 = 0 ∨ 4 ≤ z.1 → z ∈ ({0, 4, 5, 6} : Finset (Fin 7)) := by
  decide

private lemma no_four_same_side {x₁ x₂ x₃ x₄ : Fin 7}
    (hx1 : x₁ ≠ 0) (hx2 : x₂ ≠ 0) (hx3 : x₃ ≠ 0) (hx4 : x₄ ≠ 0)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄) (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄)
    (s12 : x₁.1 ≤ 3 ↔ x₂.1 ≤ 3) (s23 : x₂.1 ≤ 3 ↔ x₃.1 ≤ 3) (s34 : x₃.1 ≤ 3 ↔ x₄.1 ≤ 3) : False := by
  have v1 : x₁.1 ≠ 0 := fun h => hx1 (Fin.ext h)
  have v2 : x₂.1 ≠ 0 := fun h => hx2 (Fin.ext h)
  have v3 : x₃.1 ≠ 0 := fun h => hx3 (Fin.ext h)
  have v4 : x₄.1 ≠ 0 := fun h => hx4 (Fin.ext h)
  have n12 : x₁.1 ≠ x₂.1 := fun h => h12 (Fin.ext h)
  have n13 : x₁.1 ≠ x₃.1 := fun h => h13 (Fin.ext h)
  have n14 : x₁.1 ≠ x₄.1 := fun h => h14 (Fin.ext h)
  have n23 : x₂.1 ≠ x₃.1 := fun h => h23 (Fin.ext h)
  have n24 : x₂.1 ≠ x₄.1 := fun h => h24 (Fin.ext h)
  have n34 : x₃.1 ≠ x₄.1 := fun h => h34 (Fin.ext h)
  by_cases hle : x₁.1 ≤ 3 <;> omega

private lemma no_p4_nonzero {x₁ x₂ x₃ x₄ : Fin 7}
    (hx1 : x₁ ≠ 0) (hx2 : x₂ ≠ 0) (hx3 : x₃ ≠ 0) (hx4 : x₄ ≠ 0)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄) (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄)
    (e12 : k4dotK4Witness7.Adj x₁ x₂) (e23 : k4dotK4Witness7.Adj x₂ x₃)
    (e34 : k4dotK4Witness7.Adj x₃ x₄) : False :=
  no_four_same_side hx1 hx2 hx3 hx4 h12 h13 h14 h23 h24 h34
    (k4dotK4Witness7_same_side x₁ x₂ hx1 hx2 e12)
    (k4dotK4Witness7_same_side x₂ x₃ hx2 hx3 e23)
    (k4dotK4Witness7_same_side x₃ x₄ hx3 hx4 e34)

private lemma no_deg4_nonzero {a b c d e : Fin 7} (ha : a ≠ 0)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (eab : k4dotK4Witness7.Adj a b) (eac : k4dotK4Witness7.Adj a c)
    (ead : k4dotK4Witness7.Adj a d) (eae : k4dotK4Witness7.Adj a e) : False := by
  have hb := k4dotK4Witness7_adj_cases a b eab
  have hc := k4dotK4Witness7_adj_cases a c eac
  have hd := k4dotK4Witness7_adj_cases a d ead
  have he := k4dotK4Witness7_adj_cases a e eae
  have hab : a.1 ≠ b.1 := fun h => k4dotK4Witness7.ne_of_adj eab (Fin.ext h)
  have hac : a.1 ≠ c.1 := fun h => k4dotK4Witness7.ne_of_adj eac (Fin.ext h)
  have had : a.1 ≠ d.1 := fun h => k4dotK4Witness7.ne_of_adj ead (Fin.ext h)
  have hae : a.1 ≠ e.1 := fun h => k4dotK4Witness7.ne_of_adj eae (Fin.ext h)
  have nbc : b.1 ≠ c.1 := fun h => hbc (Fin.ext h)
  have nbd : b.1 ≠ d.1 := fun h => hbd (Fin.ext h)
  have nbe : b.1 ≠ e.1 := fun h => hbe (Fin.ext h)
  have ncd : c.1 ≠ d.1 := fun h => hcd (Fin.ext h)
  have nce : c.1 ≠ e.1 := fun h => hce (Fin.ext h)
  have nde : d.1 ≠ e.1 := fun h => hde (Fin.ext h)
  have ha0 : a.1 ≠ 0 := fun h => ha (Fin.ext h)
  omega

private lemma cycle6_verts {V : Type*} {F : SimpleGraph V} {u : V} (p : F.Walk u u)
    (hp : p.IsCycle) (hlen : p.length = 6) :
    ∃ v₁ v₂ v₃ v₄ v₅ : V,
      u ≠ v₁ ∧ u ≠ v₂ ∧ u ≠ v₃ ∧ u ≠ v₄ ∧ u ≠ v₅ ∧
      v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₁ ≠ v₄ ∧ v₁ ≠ v₅ ∧
      v₂ ≠ v₃ ∧ v₂ ≠ v₄ ∧ v₂ ≠ v₅ ∧ v₃ ≠ v₄ ∧ v₃ ≠ v₅ ∧ v₄ ≠ v₅ ∧
      F.Adj u v₁ ∧ F.Adj v₁ v₂ ∧ F.Adj v₂ v₃ ∧ F.Adj v₃ v₄ ∧ F.Adj v₄ v₅ ∧ F.Adj v₅ u := by
  cases p with
  | nil => simp at hlen
  | cons h01 p1 =>
    cases p1 with
    | nil => simp at hlen
    | cons h12 p2 =>
      cases p2 with
      | nil => simp at hlen
      | cons h23 p3 =>
        cases p3 with
        | nil => simp at hlen
        | cons h34 p4 =>
          cases p4 with
          | nil => simp at hlen
          | cons h45 p5 =>
            cases p5 with
            | nil => simp at hlen
            | cons h50 p6 =>
              cases p6 with
              | cons _ _ => simp at hlen
              | nil =>
                have hnd := hp.support_nodup
                simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
                  List.mem_cons, List.mem_nil_iff, not_false_eq_true, not_or, List.nodup_nil,
                  and_true] at hnd
                rcases hnd with ⟨⟨h12n, h13n, h14n, h15n, h10n⟩,
                  ⟨h23n, h24n, h25n, h20n⟩, ⟨h34n, h35n, h30n⟩, ⟨h45n, h40n⟩, h50n⟩
                exact ⟨_, _, _, _, _, fun h => h10n h.symm, fun h => h20n h.symm,
                  fun h => h30n h.symm, fun h => h40n h.symm, fun h => h50n h.symm,
                  h12n, h13n, h14n, h15n, h23n, h24n, h25n, h34n, h35n, h45n,
                  h01, h12, h23, h34, h45, h50⟩

private lemma k4dotK4Witness7_c6free : IsC6Free k4dotK4Witness7 := by
  rintro ⟨u, p, hp, hlen⟩
  obtain ⟨v₁, v₂, v₃, v₄, v₅, h01n, h02n, h03n, h04n, h05n, h12n, h13n, h14n, h15n,
    h23n, h24n, h25n, h34n, h35n, h45n, e01, e12, e23, e34, e45, e50⟩ := cycle6_verts p hp hlen
  by_cases hu0 : u = 0
  · exact no_p4_nonzero (hu0 ▸ h01n.symm) (hu0 ▸ h02n.symm) (hu0 ▸ h03n.symm) (hu0 ▸ h04n.symm)
      h12n h13n h14n h23n h24n h34n e12 e23 e34
  · by_cases hv1 : v₁ = 0
    · exact no_p4_nonzero (hv1 ▸ h12n.symm) (hv1 ▸ h13n.symm) (hv1 ▸ h14n.symm) (hv1 ▸ h15n.symm)
        h23n h24n h25n h34n h35n h45n e23 e34 e45
    · by_cases hv2 : v₂ = 0
      · exact no_p4_nonzero (hv2 ▸ h23n.symm) (hv2 ▸ h24n.symm) (hv2 ▸ h25n.symm) (hv2 ▸ h02n)
          h34n h35n h03n.symm h45n h04n.symm h05n.symm e34 e45 e50
      · by_cases hv3 : v₃ = 0
        · exact no_p4_nonzero (hv3 ▸ h34n.symm) (hv3 ▸ h35n.symm) (hv3 ▸ h03n) (hv3 ▸ h13n)
            h45n h04n.symm h14n.symm h05n.symm h15n.symm h01n e45 e50 e01
        · exact no_p4_nonzero hu0 hv1 hv2 hv3 h01n h02n h03n h12n h13n h23n e01 e12 e23

section ClassicalSanity

open scoped Classical

private lemma k4dotK4Witness7_extR3Free : IsExtR3Free k4dotK4Witness7 := by
  intro C₀ hC₀
  refine ⟨?_, ?_, ?_⟩
  · suffices h : ∀ inst : Fintype ↑(k4dotK4Witness7.induce (C₀ : Set (Fin 7))).edgeSet,
        @Finset.card _ (@SimpleGraph.edgeFinset _ (k4dotK4Witness7.induce (C₀ : Set (Fin 7))) inst) ≤ 7 by
      exact h _
    intro inst
    let K₁ : Finset (Fin 7) := {0, 1, 2, 3}
    let K₂ : Finset (Fin 7) := {0, 4, 5, 6}
    let E := @SimpleGraph.edgeFinset _ (k4dotK4Witness7.induce (C₀ : Set (Fin 7))) inst
    let imgE := E.image (Sym2.map (Subtype.val : C₀ → Fin 7))
    let img1 := ((⊤ : SimpleGraph ↑(C₀ ∩ K₁)).edgeFinset).image
      (Sym2.map (Subtype.val : ↑(C₀ ∩ K₁) → Fin 7))
    let img2 := ((⊤ : SimpleGraph ↑(C₀ ∩ K₂)).edgeFinset).image
      (Sym2.map (Subtype.val : ↑(C₀ ∩ K₂) → Fin 7))
    have himgE : imgE.card = E.card :=
      Finset.card_image_of_injective E (Sym2.map.injective Subtype.val_injective)
    have himg1 : img1.card ≤ (C₀ ∩ K₁).card.choose 2 := by
      have hi := Finset.card_image_of_injective
        ((⊤ : SimpleGraph ↑(C₀ ∩ K₁)).edgeFinset) (Sym2.map.injective Subtype.val_injective)
      have hc := (⊤ : SimpleGraph ↑(C₀ ∩ K₁)).card_edgeFinset_le_card_choose_two
      rw [Fintype.card_coe] at hc
      change img1.card = ((⊤ : SimpleGraph ↑(C₀ ∩ K₁)).edgeFinset).card at hi
      omega
    have himg2 : img2.card ≤ (C₀ ∩ K₂).card.choose 2 := by
      have hi := Finset.card_image_of_injective
        ((⊤ : SimpleGraph ↑(C₀ ∩ K₂)).edgeFinset) (Sym2.map.injective Subtype.val_injective)
      have hc := (⊤ : SimpleGraph ↑(C₀ ∩ K₂)).card_edgeFinset_le_card_choose_two
      rw [Fintype.card_coe] at hc
      change img2.card = ((⊤ : SimpleGraph ↑(C₀ ∩ K₂)).edgeFinset).card at hi
      omega
    have hsub : imgE ⊆ img1 ∪ img2 := fun e he => by
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
      induction e₀ using Sym2.ind with | _ x y =>
      have hadj : k4dotK4Witness7.Adj x.1 y.1 := by
        simpa [E, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] using he₀
      have hne : x.1 ≠ y.1 := k4dotK4Witness7.ne_of_adj hadj
      rcases k4dotK4Witness7_adj_cases x.1 y.1 hadj with ⟨hx3, hy3⟩ | ⟨hx4, hy4⟩
      · have hxK : x.1 ∈ C₀ ∩ K₁ := Finset.mem_inter.mpr ⟨x.2, k1_mem_of_le3 x.1 hx3⟩
        have hyK : y.1 ∈ C₀ ∩ K₁ := Finset.mem_inter.mpr ⟨y.2, k1_mem_of_le3 y.1 hy3⟩
        refine Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨s(⟨x.1, hxK⟩, ⟨y.1, hyK⟩), ?_, by simp⟩)
        simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using fun h => hne (congrArg Subtype.val h)
      · have hxK : x.1 ∈ C₀ ∩ K₂ := Finset.mem_inter.mpr ⟨x.2, k2_mem_of_ge4 x.1 hx4⟩
        have hyK : y.1 ∈ C₀ ∩ K₂ := Finset.mem_inter.mpr ⟨y.2, k2_mem_of_ge4 y.1 hy4⟩
        refine Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨s(⟨x.1, hxK⟩, ⟨y.1, hyK⟩), ?_, by simp⟩)
        simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using fun h => hne (congrArg Subtype.val h)
    have hK1 : (C₀ ∩ K₁).card ≤ 4 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
    have hK2 : (C₀ ∩ K₂).card ≤ 4 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
    have hsum6 : (C₀ ∩ K₁).card + (C₀ ∩ K₂).card ≤ 6 := by
      have hu := Finset.card_union_add_card_inter (C₀ ∩ K₁) (C₀ ∩ K₂)
      have h1 : (C₀ ∩ K₁) ∪ (C₀ ∩ K₂) ⊆ C₀ := Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
      have h2 : (C₀ ∩ K₁) ∩ (C₀ ∩ K₂) ⊆ ({0} : Finset (Fin 7)) := fun z hz => by
        have hz1 := (Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).2
        have hz2 := (Finset.mem_inter.mp (Finset.mem_inter.mp hz).2).2
        simp only [K₁, K₂, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2 ⊢
        rcases hz1 with rfl | rfl | rfl | rfl <;> rcases hz2 with h | h | h | h
        all_goals first | rfl | exact False.elim (by cases h)
      have hc1 := Finset.card_le_card h1; have hc2 := Finset.card_le_card h2
      simp only [Finset.card_singleton] at hc2
      omega
    have hch := choose2_add_le7_d7 (C₀ ∩ K₁).card (Finset.mem_range.mpr (by omega))
      (C₀ ∩ K₂).card (Finset.mem_range.mpr (by omega)) hsum6
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le img1 img2)
    change E.card ≤ 7
    omega
  · rintro ⟨a, _, b, _, c, _, d, _, e, _, hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde,
      eab, eac, ead, eae, ebc, ecd, ede⟩
    by_cases ha0 : a = 0
    · exact no_p4_nonzero (ha0 ▸ hab.symm) (ha0 ▸ hac.symm) (ha0 ▸ had.symm) (ha0 ▸ hae.symm)
        hbc hbd hbe hcd hce hde ebc ecd ede
    · exact no_deg4_nonzero ha0 hbc hbd hbe hcd hce hde eab eac ead eae
  · rintro ⟨a, _, b, _, c, _, d, _, e, _, hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde,
      eac, ead, eae, ebc, ebd, ebe, ecd⟩
    have ss := k4dotK4Witness7_same_side
    by_cases ha0 : a = 0
    · exact no_four_same_side (ha0 ▸ hab.symm) (ha0 ▸ hac.symm) (ha0 ▸ had.symm) (ha0 ▸ hae.symm)
        hbc hbd hbe hcd hce hde (ss b c (ha0 ▸ hab.symm) (ha0 ▸ hac.symm) ebc)
        ((ss b c (ha0 ▸ hab.symm) (ha0 ▸ hac.symm) ebc).symm.trans (ss b d (ha0 ▸ hab.symm) (ha0 ▸ had.symm) ebd))
        ((ss b d (ha0 ▸ hab.symm) (ha0 ▸ had.symm) ebd).symm.trans (ss b e (ha0 ▸ hab.symm) (ha0 ▸ hae.symm) ebe))
    · by_cases hb0 : b = 0
      · exact no_four_same_side (hb0 ▸ hab) (hb0 ▸ hbc.symm) (hb0 ▸ hbd.symm) (hb0 ▸ hbe.symm)
          hac had hae hcd hce hde (ss a c (hb0 ▸ hab) (hb0 ▸ hbc.symm) eac)
          ((ss a c (hb0 ▸ hab) (hb0 ▸ hbc.symm) eac).symm.trans (ss a d (hb0 ▸ hab) (hb0 ▸ hbd.symm) ead))
          ((ss a d (hb0 ▸ hab) (hb0 ▸ hbd.symm) ead).symm.trans (ss a e (hb0 ▸ hab) (hb0 ▸ hbe.symm) eae))
      · by_cases hc0 : c = 0
        · exact no_four_same_side ha0 hb0 (fun h => hcd (hc0.trans h.symm)) (fun h => hce (hc0.trans h.symm))
            hab had hae hbd hbe hde
            ((ss a d ha0 (fun h => hcd (hc0.trans h.symm)) ead).trans
              (ss b d hb0 (fun h => hcd (hc0.trans h.symm)) ebd).symm)
            (ss b d hb0 (fun h => hcd (hc0.trans h.symm)) ebd)
            ((ss b d hb0 (fun h => hcd (hc0.trans h.symm)) ebd).symm.trans
              (ss b e hb0 (fun h => hce (hc0.trans h.symm)) ebe))
        · by_cases hd0 : d = 0
          · exact no_four_same_side ha0 hb0 hc0 (fun h => hde (hd0.trans h.symm))
              hab hac hae hbc hbe hce
              ((ss a c ha0 hc0 eac).trans (ss b c hb0 hc0 ebc).symm)
              (ss b c hb0 hc0 ebc)
              ((ss b c hb0 hc0 ebc).symm.trans (ss b e hb0 (fun h => hde (hd0.trans h.symm)) ebe))
          · exact no_four_same_side ha0 hb0 hc0 hd0 hab hac had hbc hbd hcd
              ((ss a c ha0 hc0 eac).trans (ss b c hb0 hc0 ebc).symm)
              (ss b c hb0 hc0 ebc) (ss c d hc0 hd0 ecd)

/-- Non-vacuity witness S5 (`k4dotK4_nonvacuity_d7` on `Fin 7`): `k4dotK4Witness7` is
    `C₆`-free, `ExtR3`-free, has `7` vertices, `12` edges, `maxDegree ≤ 7`, and satisfies
    `IsK4DotK4` as well as triggering `c6free_extR3_le7_ge12_is_K4dotK4`. -/
theorem k4dotK4_nonvacuity_d7 :
    Fintype.card (Fin 7) = 7 ∧ k4dotK4Witness7.maxDegree ≤ 7 ∧
      IsC6Free k4dotK4Witness7 ∧ IsExtR3Free k4dotK4Witness7 ∧
      k4dotK4Witness7.edgeFinset.card = 12 ∧ IsK4DotK4 k4dotK4Witness7 := by
  have hcard : k4dotK4Witness7.edgeFinset.card = 12 := by
    convert k4dotK4Witness7_edges_card
  have h12_all : ∀ inst : Fintype ↑k4dotK4Witness7.edgeSet,
      12 ≤ @Finset.card _ (@SimpleGraph.edgeFinset (Fin 7) k4dotK4Witness7 inst) := fun inst => by
    have heq : @Finset.card _ (@SimpleGraph.edgeFinset (Fin 7) k4dotK4Witness7 inst) = 12 := by
      convert k4dotK4Witness7_edges_card
    omega
  have ⟨hw7, hk4⟩ := c6free_extR3_le7_ge12_is_K4dotK4 k4dotK4Witness7
    k4dotK4Witness7_c6free k4dotK4Witness7_extR3Free (by decide) (h12_all _)
  exact ⟨hw7, k4dotK4Witness7_maxDegree, k4dotK4Witness7_c6free,
    k4dotK4Witness7_extR3Free, hcard, hk4⟩

end ClassicalSanity

end LD7

#print axioms LD7.k4dotK4_nonvacuity_d7