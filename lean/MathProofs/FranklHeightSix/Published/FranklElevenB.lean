import MathProofs.FranklHeightSix.Published.FranklElevenA

/-!
# Bošnjak–Marković (2008), Lemmas 3.6–3.11 and Theorem 3.1 (`n ≤ 11`)

This file completes the formalization of the Bošnjak–Marković eleven-element theorem
(`FranklEleven`): every union-closed family on at most eleven elements containing a nonempty set
has an element belonging to at least half of its members.

## Main results

* `BM11.BM11Ctx.no_two_triples`: Lemma 3.6 — no two distinct 3-element sets;
* `BM11.BM11Ctx.no_triple_subset_quad`: Lemma 3.7 — no 3-set contained in a 4-set;
* `BM11.BM11Ctx.no_triple_disjoint_quad`: Lemma 3.8 — no disjoint 3-set and 4-set;
* `BM11.BM11Ctx.no_triple`: Lemma 3.9 — no 3-element set;
* `BM11.BM11Ctx.no_quad_subset_five`: Lemma 3.10 — no 4-set contained in a 5-set;
* `BM11.BM11Ctx.no_quad`: Lemma 3.11 — no 4-element set;
* `BM11.BM11Ctx.absurd`: Theorem 3.1 — no 11-element counterexample exists;
* `FranklEleven`, `franklEleven`: unconditional proof of Frankl's conjecture for `n ≤ 11`;
* `Counterexample.twelve_le_ground`: every counterexample has universe size at least 12.
-/

open scoped BigOperators

namespace FranklHeightSix

open Finset Poonen VaughanCert BM11Cert

namespace BM11

/-! ### 1. Helpers for Lemma 3.6 (`{a,b,c}, {d,e,f}`, `|S| = 6`) -/

/-- Bipartite and level-closure bounds on a slice of `S = A₁ ∪ A₂` with disjoint 3-sets `A₁, A₂`,
closed under union with `A₁` and `A₂`. -/
private theorem lemma36_slice_bounds {A₁ A₂ S : Finset ℕ} {B : Finset (Finset ℕ)}
    (hc₁ : A₁.card = 3) (hc₂ : A₂.card = 3) (hdisj : Disjoint A₁ A₂) (hS : S = A₁ ∪ A₂)
    (hBsub : B ⊆ S.powerset) (hBuc : UnionClosed B)
    (hcl1 : ∀ X ∈ B, X ∪ A₁ ∈ B) (hcl2 : ∀ X ∈ B, X ∪ A₂ ∈ B) :
    let p := fun i => (B.filter (·.card = i)).card
    let Q := (B.filter (·.card = 2)).filter (fun X => (X ∩ A₁).card = 1)
    let R := (B.filter (·.card = 2)).filter (fun X => ¬ (X ∩ A₁).card = 1)
    p 1 ≤ p 4 ∧ (∅ ∈ B → 2 ≤ p 3) ∧ R.card ≤ p 5 ∧
      ∃ m n : ℕ, m ≤ 3 ∧ n ≤ 3 ∧ Q.card ≤ m * n ∧ m + n ≤ p 4 ∧
        m.choose 2 + n.choose 2 ≤ p 5 := by
  intro p Q R
  have h12 : A₁ ≠ A₂ := fun h => by
    have : A₁.card = 0 := by
      have h0 : A₁ ∩ A₂ = ∅ := disjoint_iff_inter_eq_empty.1 hdisj
      rw [← h, inter_self] at h0; rw [h0, card_empty]
    omega
  have hp1_le_p4 : p 1 ≤ p 4 := by
    let f4 : Finset ℕ → Finset ℕ := fun X => if X ⊆ A₁ then X ∪ A₂ else X ∪ A₁
    have hmem : ∀ X ∈ B.filter (·.card = 1), f4 X ∈ B.filter (·.card = 4) := fun X hX => by
      obtain ⟨hXB, hXc⟩ := mem_filter.1 hX
      obtain ⟨x, rfl⟩ := card_eq_one.1 hXc
      have hxS : x ∈ A₁ ∪ A₂ := hS ▸ mem_powerset.1 (hBsub hXB) (mem_singleton_self x)
      by_cases hx1 : x ∈ A₁
      · have hsub1 : ({x} : Finset ℕ) ⊆ A₁ := singleton_subset_iff.2 hx1
        have hdx : Disjoint ({x} : Finset ℕ) A₂ := hdisj.mono_left hsub1
        simp only [f4, hsub1, ↓reduceIte]
        exact mem_filter.2 ⟨hcl2 _ hXB, by rw [card_union_of_disjoint hdx, card_singleton, hc₂]⟩
      · have hx2 : x ∈ A₂ := (mem_union.1 hxS).resolve_left hx1
        have hnsub : ¬ ({x} : Finset ℕ) ⊆ A₁ := fun h => hx1 (h (mem_singleton_self x))
        have hdx : Disjoint ({x} : Finset ℕ) A₁ :=
          hdisj.symm.mono_left (singleton_subset_iff.2 hx2)
        simp only [f4, hnsub, ↓reduceIte]
        exact mem_filter.2 ⟨hcl1 _ hXB, by rw [card_union_of_disjoint hdx, card_singleton, hc₁]⟩
    have hinj : Set.InjOn f4 (B.filter (·.card = 1)) := fun X hX Y hY hXY => by
      obtain ⟨hXB, hXc⟩ := mem_filter.1 hX; obtain ⟨hYB, hYc⟩ := mem_filter.1 hY
      obtain ⟨x, rfl⟩ := card_eq_one.1 hXc; obtain ⟨y, rfl⟩ := card_eq_one.1 hYc
      have hxS : x ∈ A₁ ∪ A₂ := hS ▸ mem_powerset.1 (hBsub hXB) (mem_singleton_self x)
      have hyS : y ∈ A₁ ∪ A₂ := hS ▸ mem_powerset.1 (hBsub hYB) (mem_singleton_self y)
      by_cases hx1 : x ∈ A₁ <;> by_cases hy1 : y ∈ A₁
      · have hs1 : ({x} : Finset ℕ) ⊆ A₁ := singleton_subset_iff.2 hx1
        have hs2 : ({y} : Finset ℕ) ⊆ A₁ := singleton_subset_iff.2 hy1
        simp only [f4, hs1, hs2, ↓reduceIte] at hXY
        have := congrArg (· \ A₂) hXY
        rw [union_sdiff_cancel_right (hdisj.mono_left hs1),
          union_sdiff_cancel_right (hdisj.mono_left hs2)] at this
        exact this
      · have hs1 : ({x} : Finset ℕ) ⊆ A₁ := singleton_subset_iff.2 hx1
        have hns2 : ¬ ({y} : Finset ℕ) ⊆ A₁ := fun h => hy1 (h (mem_singleton_self y))
        simp only [f4, hs1, hns2, ↓reduceIte] at hXY
        have hA1sub : A₁ ⊆ ({x} : Finset ℕ) ∪ A₂ := hXY ▸ subset_union_right
        have hA1le : A₁.card ≤ 1 := by
          have hsub : A₁ ⊆ {x} := fun t ht =>
            (mem_union.1 (hA1sub ht)).resolve_right (disjoint_left.1 hdisj ht)
          exact (card_le_card hsub).trans (by simp)
        omega
      · have hns1 : ¬ ({x} : Finset ℕ) ⊆ A₁ := fun h => hx1 (h (mem_singleton_self x))
        have hs2 : ({y} : Finset ℕ) ⊆ A₁ := singleton_subset_iff.2 hy1
        simp only [f4, hns1, hs2, ↓reduceIte] at hXY
        have hA1sub : A₁ ⊆ ({y} : Finset ℕ) ∪ A₂ := hXY.symm ▸ subset_union_right
        have hA1le : A₁.card ≤ 1 := by
          have hsub : A₁ ⊆ {y} := fun t ht =>
            (mem_union.1 (hA1sub ht)).resolve_right (disjoint_left.1 hdisj ht)
          exact (card_le_card hsub).trans (by simp)
        omega
      · have hx2 : x ∈ A₂ := (mem_union.1 hxS).resolve_left hx1
        have hy2 : y ∈ A₂ := (mem_union.1 hyS).resolve_left hy1
        have hns1 : ¬ ({x} : Finset ℕ) ⊆ A₁ := fun h => hx1 (h (mem_singleton_self x))
        have hns2 : ¬ ({y} : Finset ℕ) ⊆ A₁ := fun h => hy1 (h (mem_singleton_self y))
        simp only [f4, hns1, hns2, ↓reduceIte] at hXY
        have := congrArg (· \ A₁) hXY
        rw [union_sdiff_cancel_right (hdisj.symm.mono_left (singleton_subset_iff.2 hx2)),
          union_sdiff_cancel_right (hdisj.symm.mono_left (singleton_subset_iff.2 hy2))] at this
        exact this
    calc
      p 1 = ((B.filter (·.card = 1)).image f4).card := (card_image_of_injOn hinj).symm
      _ ≤ p 4 := card_le_card (image_subset_iff.2 hmem)
  have h0_p3 : ∅ ∈ B → 2 ≤ p 3 := fun h0 => by
    have h1m : A₁ ∈ B := by simpa using hcl1 ∅ h0
    have h2m : A₂ ∈ B := by simpa using hcl2 ∅ h0
    have hsub : ({A₁, A₂} : Finset (Finset ℕ)) ⊆ B.filter (·.card = 3) := fun X hX => by
      simp only [mem_insert, mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact mem_filter.2 ⟨h1m, hc₁⟩
      · exact mem_filter.2 ⟨h2m, hc₂⟩
    exact (by rw [card_pair h12] : 2 ≤ ({A₁, A₂} : Finset (Finset ℕ)).card).trans
      (card_le_card hsub)
  have hR_sub_or : ∀ X ∈ R, X ⊆ A₁ ∨ X ⊆ A₂ := fun X hX => by
    obtain ⟨hX2, hne1⟩ := mem_filter.1 hX
    obtain ⟨hXB, hXc⟩ := mem_filter.1 hX2
    have hXS : X ⊆ A₁ ∪ A₂ := hS ▸ mem_powerset.1 (hBsub hXB)
    have hle2 : (X ∩ A₁).card ≤ 2 := (card_le_card inter_subset_left).trans hXc.le
    rcases (show (X ∩ A₁).card = 0 ∨ (X ∩ A₁).card = 2 by omega) with h0 | h2
    · right
      have h0e : X ∩ A₁ = ∅ := card_eq_zero.1 h0
      exact fun t ht => (mem_union.1 (hXS ht)).resolve_left fun ht1 =>
        notMem_empty t (h0e ▸ mem_inter.2 ⟨ht, ht1⟩)
    · left
      have hEq : X ∩ A₁ = X := eq_of_subset_of_card_le inter_subset_left (by omega)
      exact hEq ▸ inter_subset_right
  have hR_le_p5 : R.card ≤ p 5 := by
    let f5 : Finset ℕ → Finset ℕ := fun X => if X ⊆ A₁ then X ∪ A₂ else X ∪ A₁
    have hmem : ∀ X ∈ R, f5 X ∈ B.filter (·.card = 5) := fun X hX => by
      have hXB := (mem_filter.1 (mem_filter.1 hX).1).1
      have hXc := (mem_filter.1 (mem_filter.1 hX).1).2
      rcases hR_sub_or X hX with h1 | h2
      · simp only [f5, h1, ↓reduceIte]
        exact mem_filter.2 ⟨hcl2 X hXB,
          by rw [card_union_of_disjoint (hdisj.mono_left h1), hXc, hc₂]⟩
      · have hn1 : ¬ X ⊆ A₁ := fun h1 => by
          have : X.card = 0 := by
            have h0 : X ⊆ A₁ ∩ A₂ := subset_inter h1 h2
            rw [disjoint_iff_inter_eq_empty.1 hdisj] at h0
            rw [subset_empty.1 h0, card_empty]
          omega
        simp only [f5, hn1, ↓reduceIte]
        exact mem_filter.2 ⟨hcl1 X hXB,
          by rw [card_union_of_disjoint (hdisj.symm.mono_left h2), hXc, hc₁]⟩
    have hinj : Set.InjOn f5 R := fun X hX Y hY hXY => by
      have hXc := (mem_filter.1 (mem_filter.1 hX).1).2
      have hYc := (mem_filter.1 (mem_filter.1 hY).1).2
      rcases hR_sub_or X hX with hX1 | hX2 <;> rcases hR_sub_or Y hY with hY1 | hY2
      · simp only [f5, hX1, hY1, ↓reduceIte] at hXY
        have := congrArg (· \ A₂) hXY
        simpa [union_sdiff_cancel_right (hdisj.mono_left hX1),
          union_sdiff_cancel_right (hdisj.mono_left hY1)] using this
      · have hYn1 : ¬ Y ⊆ A₁ := fun h => by
          have h0 : Y ⊆ A₁ ∩ A₂ := subset_inter h hY2
          rw [disjoint_iff_inter_eq_empty.1 hdisj] at h0; rw [subset_empty.1 h0] at hYc; simp at hYc
        simp only [f5, hX1, hYn1, ↓reduceIte] at hXY
        have hA1sub : A₁ ⊆ X ∪ A₂ := hXY ▸ subset_union_right
        have hA1le : A₁.card ≤ 2 := by
          have hsub : A₁ ⊆ X := fun t ht =>
            (mem_union.1 (hA1sub ht)).resolve_right (disjoint_left.1 hdisj ht)
          exact (card_le_card hsub).trans hXc.le
        omega
      · have hXn1 : ¬ X ⊆ A₁ := fun h => by
          have h0 : X ⊆ A₁ ∩ A₂ := subset_inter h hX2
          rw [disjoint_iff_inter_eq_empty.1 hdisj] at h0; rw [subset_empty.1 h0] at hXc; simp at hXc
        simp only [f5, hXn1, hY1, ↓reduceIte] at hXY
        have hA1sub : A₁ ⊆ Y ∪ A₂ := hXY.symm ▸ subset_union_right
        have hA1le : A₁.card ≤ 2 := by
          have hsub : A₁ ⊆ Y := fun t ht =>
            (mem_union.1 (hA1sub ht)).resolve_right (disjoint_left.1 hdisj ht)
          exact (card_le_card hsub).trans hYc.le
        omega
      · have hXn1 : ¬ X ⊆ A₁ := fun h => by
          have h0 : X ⊆ A₁ ∩ A₂ := subset_inter h hX2
          rw [disjoint_iff_inter_eq_empty.1 hdisj] at h0; rw [subset_empty.1 h0] at hXc; simp at hXc
        have hYn1 : ¬ Y ⊆ A₁ := fun h => by
          have h0 : Y ⊆ A₁ ∩ A₂ := subset_inter h hY2
          rw [disjoint_iff_inter_eq_empty.1 hdisj] at h0; rw [subset_empty.1 h0] at hYc; simp at hYc
        simp only [f5, hXn1, hYn1, ↓reduceIte] at hXY
        have := congrArg (· \ A₁) hXY
        simpa [union_sdiff_cancel_right (hdisj.symm.mono_left hX2),
          union_sdiff_cancel_right (hdisj.symm.mono_left hY2)] using this
    calc
      R.card = (R.image f5).card := (card_image_of_injOn hinj).symm
      _ ≤ p 5 := card_le_card (image_subset_iff.2 hmem)
  set M := A₁.filter (fun x => ∃ y ∈ A₂, ({x, y} : Finset ℕ) ∈ Q)
  set N := A₂.filter (fun y => ∃ x ∈ A₁, ({x, y} : Finset ℕ) ∈ Q)
  have hQle : Q.card ≤ M.card * N.card := by
    have hsub : Q ⊆ (M ×ˢ N).image (fun xy => ({xy.1, xy.2} : Finset ℕ)) := fun X hX => by
      obtain ⟨hX2, hI1⟩ := mem_filter.1 hX
      obtain ⟨hXB, hXc⟩ := mem_filter.1 hX2
      have hXS : X ⊆ A₁ ∪ A₂ := hS ▸ mem_powerset.1 (hBsub hXB)
      obtain ⟨x, hxEq⟩ := card_eq_one.1 hI1
      have hxM : x ∈ X ∩ A₁ := hxEq.symm ▸ mem_singleton_self x
      have hxX : x ∈ X := (mem_inter.1 hxM).1; have hx1 : x ∈ A₁ := (mem_inter.1 hxM).2
      obtain ⟨y, hyEq⟩ := card_eq_one.1 (by rw [card_erase_of_mem hxX, hXc] : (X.erase x).card = 1)
      have hyM : y ∈ X.erase x := hyEq.symm ▸ mem_singleton_self y
      have hyx : y ≠ x := (mem_erase.1 hyM).1; have hyX : y ∈ X := (mem_erase.1 hyM).2
      have hy2 : y ∈ A₂ := (mem_union.1 (hXS hyX)).resolve_left fun hy1 =>
        hyx (mem_singleton.1 (hxEq ▸ mem_inter.2 ⟨hyX, hy1⟩))
      have hXeq : X = {x, y} := by rw [← insert_erase hxX, hyEq]
      exact mem_image.2 ⟨(x, y), mem_product.2
        ⟨mem_filter.2 ⟨hx1, y, hy2, hXeq ▸ hX⟩, mem_filter.2 ⟨hy2, x, hx1, hXeq ▸ hX⟩⟩,
        hXeq.symm⟩
    exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_product]))
  have hMN_p4 : M.card + N.card ≤ p 4 := by
    set S1 := M.image (fun x => insert x A₂)
    set S2 := N.image (fun y => insert y A₁)
    have hS1sub : S1 ⊆ B.filter (·.card = 4) := fun Y hY => by
      obtain ⟨x, hxM, rfl⟩ := mem_image.1 hY
      obtain ⟨hx1, y, hy2, hxyQ⟩ := mem_filter.1 hxM
      have hxyB := (mem_filter.1 (mem_filter.1 hxyQ).1).1
      have hU : ({x, y} : Finset ℕ) ∪ A₂ = insert x A₂ := by
        ext t; simp only [mem_union, mem_insert, mem_singleton]
        constructor
        · rintro ((rfl | rfl) | ht)
          · exact Or.inl rfl
          · exact Or.inr hy2
          · exact Or.inr ht
        · rintro (rfl | ht)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ht
      exact mem_filter.2 ⟨hU ▸ hcl2 _ hxyB,
        by rw [card_insert_of_notMem (disjoint_left.1 hdisj hx1), hc₂]⟩
    have hS2sub : S2 ⊆ B.filter (·.card = 4) := fun Y hY => by
      obtain ⟨y, hyN, rfl⟩ := mem_image.1 hY
      obtain ⟨hy2, x, hx1, hxyQ⟩ := mem_filter.1 hyN
      have hxyB := (mem_filter.1 (mem_filter.1 hxyQ).1).1
      have hU : ({x, y} : Finset ℕ) ∪ A₁ = insert y A₁ := by
        ext t; simp only [mem_union, mem_insert, mem_singleton]
        constructor
        · rintro ((rfl | rfl) | ht)
          · exact Or.inr hx1
          · exact Or.inl rfl
          · exact Or.inr ht
        · rintro (rfl | ht)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ht
      exact mem_filter.2 ⟨hU ▸ hcl1 _ hxyB,
        by rw [card_insert_of_notMem (disjoint_right.1 hdisj hy2), hc₁]⟩
    have hS1c : S1.card = M.card := card_image_of_injOn fun x hx y hy hxy => by
      have hx2 := disjoint_left.1 hdisj (mem_filter.1 hx).1
      have hy2 := disjoint_left.1 hdisj (mem_filter.1 hy).1
      have hxm : x ∈ insert y A₂ := hxy ▸ mem_insert_self x A₂
      exact (mem_insert.1 hxm).resolve_right hx2
    have hS2c : S2.card = N.card := card_image_of_injOn fun x hx y hy hxy => by
      have hx1 := disjoint_right.1 hdisj (mem_filter.1 hx).1
      have hy1 := disjoint_right.1 hdisj (mem_filter.1 hy).1
      have hxm : x ∈ insert y A₁ := hxy ▸ mem_insert_self x A₁
      exact (mem_insert.1 hxm).resolve_right hx1
    have hd12 : Disjoint S1 S2 := disjoint_left.2 fun Y h1 h2 => by
      obtain ⟨x, hxM, rfl⟩ := mem_image.1 h1; obtain ⟨y, _, heq⟩ := mem_image.1 h2
      have hA1sub : A₁ ⊆ insert x A₂ := heq ▸ subset_insert y A₁
      have hle1 : A₁.card ≤ 1 := (card_le_card fun t ht =>
        mem_singleton.2 ((mem_insert.1 (hA1sub ht)).resolve_right
          (disjoint_left.1 hdisj ht))).trans (by simp)
      omega
    calc
      M.card + N.card = (S1 ∪ S2).card := by rw [card_union_of_disjoint hd12, hS1c, hS2c]
      _ ≤ p 4 := card_le_card (union_subset hS1sub hS2sub)
  have hMN_p5 : M.card.choose 2 + N.card.choose 2 ≤ p 5 := by
    set T1 := (M.powersetCard 2).image (· ∪ A₂)
    set T2 := (N.powersetCard 2).image (· ∪ A₁)
    have hT1sub : T1 ⊆ B.filter (·.card = 5) := fun Y hY => by
      obtain ⟨P, hP, rfl⟩ := mem_image.1 hY; obtain ⟨hPM, hPc⟩ := mem_powersetCard.1 hP
      obtain ⟨x1, x2, hx12, rfl⟩ := card_eq_two.1 hPc
      obtain ⟨hx1A, y1, hy1A, h1Q⟩ := mem_filter.1 (hPM (by simp : x1 ∈ ({x1, x2} : Finset ℕ)))
      obtain ⟨hx2A, y2, hy2A, h2Q⟩ := mem_filter.1 (hPM (by simp : x2 ∈ ({x1, x2} : Finset ℕ)))
      have hB12 : ({x1, y1} : Finset ℕ) ∪ {x2, y2} ∈ B :=
        hBuc _ (mem_filter.1 (mem_filter.1 h1Q).1).1 _ (mem_filter.1 (mem_filter.1 h2Q).1).1
      have hU : (({x1, y1} : Finset ℕ) ∪ {x2, y2}) ∪ A₂ = ({x1, x2} : Finset ℕ) ∪ A₂ := by
        ext t; simp only [mem_union, mem_insert, mem_singleton]
        constructor
        · rintro (((rfl | rfl) | (rfl | rfl)) | ht)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr hy1A
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr hy2A
          · exact Or.inr ht
        · rintro ((rfl | rfl) | ht)
          · exact Or.inl (Or.inl (Or.inl rfl))
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inr ht
      have hP1 : ({x1, x2} : Finset ℕ) ⊆ A₁ := hPM.trans (filter_subset _ _)
      exact mem_filter.2 ⟨hU ▸ hcl2 _ hB12,
        by rw [card_union_of_disjoint (hdisj.mono_left hP1), card_pair hx12, hc₂]⟩
    have hT2sub : T2 ⊆ B.filter (·.card = 5) := fun Y hY => by
      obtain ⟨P, hP, rfl⟩ := mem_image.1 hY; obtain ⟨hPN, hPc⟩ := mem_powersetCard.1 hP
      obtain ⟨y1, y2, hy12, rfl⟩ := card_eq_two.1 hPc
      obtain ⟨hy1A, x1, hx1A, h1Q⟩ := mem_filter.1 (hPN (by simp : y1 ∈ ({y1, y2} : Finset ℕ)))
      obtain ⟨hy2A, x2, hx2A, h2Q⟩ := mem_filter.1 (hPN (by simp : y2 ∈ ({y1, y2} : Finset ℕ)))
      have hB12 : ({x1, y1} : Finset ℕ) ∪ {x2, y2} ∈ B :=
        hBuc _ (mem_filter.1 (mem_filter.1 h1Q).1).1 _ (mem_filter.1 (mem_filter.1 h2Q).1).1
      have hU : (({x1, y1} : Finset ℕ) ∪ {x2, y2}) ∪ A₁ = ({y1, y2} : Finset ℕ) ∪ A₁ := by
        ext t; simp only [mem_union, mem_insert, mem_singleton]
        constructor
        · rintro (((rfl | rfl) | (rfl | rfl)) | ht)
          · exact Or.inr hx1A
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr hx2A
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ht
        · rintro ((rfl | rfl) | ht)
          · exact Or.inl (Or.inl (Or.inr rfl))
          · exact Or.inl (Or.inr (Or.inr rfl))
          · exact Or.inr ht
      have hP2 : ({y1, y2} : Finset ℕ) ⊆ A₂ := hPN.trans (filter_subset _ _)
      exact mem_filter.2 ⟨hU ▸ hcl1 _ hB12,
        by rw [card_union_of_disjoint (hdisj.symm.mono_left hP2), card_pair hy12, hc₁]⟩
    have hT1c : T1.card = M.card.choose 2 := by
      rw [card_image_of_injOn, card_powersetCard]
      intro P hP Q' hQ' hPQ; dsimp only at hPQ
      have hdP := hdisj.mono_left ((mem_powersetCard.1 hP).1.trans (filter_subset _ _))
      have hdQ := hdisj.mono_left ((mem_powersetCard.1 hQ').1.trans (filter_subset _ _))
      have := congrArg (· \ A₂) hPQ
      simpa [union_sdiff_cancel_right hdP, union_sdiff_cancel_right hdQ] using this
    have hT2c : T2.card = N.card.choose 2 := by
      rw [card_image_of_injOn, card_powersetCard]
      intro P hP Q' hQ' hPQ; dsimp only at hPQ
      have hdP := hdisj.symm.mono_left ((mem_powersetCard.1 hP).1.trans (filter_subset _ _))
      have hdQ := hdisj.symm.mono_left ((mem_powersetCard.1 hQ').1.trans (filter_subset _ _))
      have := congrArg (· \ A₁) hPQ
      simpa [union_sdiff_cancel_right hdP, union_sdiff_cancel_right hdQ] using this
    have hd12 : Disjoint T1 T2 := disjoint_left.2 fun Y h1 h2 => by
      obtain ⟨P, hP, rfl⟩ := mem_image.1 h1; obtain ⟨Q', _, heq⟩ := mem_image.1 h2
      have hA1sub : A₁ ⊆ P ∪ A₂ := heq ▸ subset_union_right
      have hle2 : A₁.card ≤ 2 := (card_le_card fun t ht =>
        (mem_union.1 (hA1sub ht)).resolve_right (disjoint_left.1 hdisj ht)).trans
        (mem_powersetCard.1 hP).2.le
      omega
    calc
      M.card.choose 2 + N.card.choose 2 = (T1 ∪ T2).card := by
        rw [card_union_of_disjoint hd12, hT1c, hT2c]
      _ ≤ p 5 := card_le_card (union_subset hT1sub hT2sub)
  exact ⟨hp1_le_p4, h0_p3, hR_le_p5, M.card, N.card,
    (card_le_card (filter_subset _ _)).trans hc₁.le,
    (card_le_card (filter_subset _ _)).trans hc₂.le, hQle, hMN_p4, hMN_p5⟩

/-- Helper for Lemma 3.6 `k = 2`: mixed triples in `S = A₁ ∪ A₂` map `≤ 3`-to-1 into 5-sets. -/
private theorem lemma36_triples_le_three_mul_five {A₁ A₂ S : Finset ℕ} {B : Finset (Finset ℕ)}
    (hc₁ : A₁.card = 3) (hc₂ : A₂.card = 3) (hdisj : Disjoint A₁ A₂) (hS : S = A₁ ∪ A₂)
    (hBsub : B ⊆ S.powerset) (hcl1 : ∀ X ∈ B, X ∪ A₁ ∈ B) (hcl2 : ∀ X ∈ B, X ∪ A₂ ∈ B) :
    (B.filter (·.card = 3)).card ≤ 3 * (B.filter (·.card = 5)).card + 2 := by
  set B3 := (B.filter (·.card = 3)) \ {A₁, A₂}
  set B5 := B.filter (·.card = 5)
  have hcard3 : (B.filter (·.card = 3)).card ≤ B3.card + 2 := by
    have h1 : B.filter (·.card = 3) ⊆ B3 ∪ {A₁, A₂} := fun X hX =>
      if h : X ∈ ({A₁, A₂} : Finset (Finset ℕ)) then mem_union_right _ h
      else mem_union_left _ (mem_sdiff.2 ⟨hX, h⟩)
    exact (card_le_card h1).trans ((card_union_le _ _).trans (by
      have := card_le_two (a := A₁) (b := A₂); omega))
  let g : Finset ℕ → Finset ℕ := fun X => if (X ∩ A₁).card = 2 then X ∪ A₂ else X ∪ A₁
  have hg_mem : ∀ X ∈ B3, g X ∈ B5 := fun X hX => by
    obtain ⟨hX3, hXn12⟩ := mem_sdiff.1 hX
    obtain ⟨hXB, hXc⟩ := mem_filter.1 hX3
    have hXS : X ⊆ A₁ ∪ A₂ := hS ▸ mem_powerset.1 (hBsub hXB)
    have hEqU : X = (X ∩ A₁) ∪ (X ∩ A₂) := by
      ext t; simp only [mem_union, mem_inter]
      exact ⟨fun ht => (mem_union.1 (hXS ht)).elim (fun h => Or.inl ⟨ht, h⟩)
        (fun h => Or.inr ⟨ht, h⟩), fun h => h.elim And.left And.left⟩
    have hcsum : (X ∩ A₁).card + (X ∩ A₂).card = 3 := by
      have hd : Disjoint (X ∩ A₁) (X ∩ A₂) := hdisj.mono inter_subset_right inter_subset_right
      rw [← card_union_of_disjoint hd, ← hEqU, hXc]
    have hne3 : (X ∩ A₁).card ≠ 3 := fun h3 => hXn12 (by
      have h1 : X ∩ A₁ = X := eq_of_subset_of_card_le inter_subset_left (by omega)
      have h2 : X = A₁ := eq_of_subset_of_card_le (h1 ▸ inter_subset_right) (by omega)
      simp [h2])
    have hne0 : (X ∩ A₁).card ≠ 0 := fun h0 => hXn12 (by
      have h1 : X ∩ A₂ = X := eq_of_subset_of_card_le inter_subset_left (by omega)
      have h2 : X = A₂ := eq_of_subset_of_card_le (h1 ▸ inter_subset_right) (by omega)
      simp [h2])
    have h1or2 : (X ∩ A₁).card = 2 ∨ (X ∩ A₁).card = 1 := by omega
    rcases h1or2 with h2 | h1
    · simp only [g, h2, ↓reduceIte]
      have hUA2 : X ∪ A₂ = (X ∩ A₁) ∪ A₂ := by
        ext t; simp only [mem_union, mem_inter]
        exact ⟨fun h => h.elim (fun ht => (mem_union.1 (hXS ht)).elim
          (fun h1 => Or.inl ⟨ht, h1⟩) Or.inr) Or.inr, fun h => h.elim (Or.inl ∘ And.left) Or.inr⟩
      exact mem_filter.2 ⟨hcl2 X hXB, by
        rw [hUA2, card_union_of_disjoint (hdisj.mono_left inter_subset_right), h2, hc₂]⟩
    · have hne2 : (X ∩ A₁).card ≠ 2 := by omega
      simp only [g, hne2, ↓reduceIte]
      have hUA1 : X ∪ A₁ = (X ∩ A₂) ∪ A₁ := by
        ext t; simp only [mem_union, mem_inter]
        exact ⟨fun h => h.elim (fun ht => (mem_union.1 (hXS ht)).elim
          Or.inr (fun h2 => Or.inl ⟨ht, h2⟩)) Or.inr, fun h => h.elim (Or.inl ∘ And.left) Or.inr⟩
      exact mem_filter.2 ⟨hcl1 X hXB, by
        rw [hUA1, card_union_of_disjoint (hdisj.symm.mono_left inter_subset_right), hc₁]; omega⟩
  have hfib_le : ∀ Y ∈ B5, (B3.filter (fun X => g X = Y)).card ≤ 3 := fun Y _ => by
    by_cases hA2Y : A₂ ⊆ Y
    · have hsub : B3.filter (fun X => g X = Y) ⊆ A₂.image (fun y => insert y (Y ∩ A₁)) :=
        fun X hX => by
          obtain ⟨hXB3, hgY⟩ := mem_filter.1 hX
          obtain ⟨hX3, hXn12⟩ := mem_sdiff.1 hXB3
          obtain ⟨hXB, hXc⟩ := mem_filter.1 hX3
          have hXS : X ⊆ A₁ ∪ A₂ := hS ▸ mem_powerset.1 (hBsub hXB)
          have hEqU : X = (X ∩ A₁) ∪ (X ∩ A₂) := by
            ext t; simp only [mem_union, mem_inter]
            exact ⟨fun ht => (mem_union.1 (hXS ht)).elim (fun h => Or.inl ⟨ht, h⟩)
              (fun h => Or.inr ⟨ht, h⟩), fun h => h.elim And.left And.left⟩
          have hcsum : (X ∩ A₁).card + (X ∩ A₂).card = 3 := by
            have hd := hdisj.mono (inter_subset_right (s₁ := X)) (inter_subset_right (s₁ := X))
            rw [← card_union_of_disjoint hd, ← hEqU, hXc]
          have h2 : (X ∩ A₁).card = 2 := by
            by_contra hne2
            simp only [g, hne2, ↓reduceIte] at hgY
            have hA2sub : A₂ ⊆ X ∪ A₁ := hgY ▸ hA2Y
            have hA2X : A₂ ⊆ X := fun t ht =>
              (mem_union.1 (hA2sub ht)).resolve_right (disjoint_right.1 hdisj ht)
            exact hXn12 (by simp [eq_of_subset_of_card_le hA2X (by omega)])
          simp only [g, h2, ↓reduceIte] at hgY
          have hXA1eq : X ∩ A₁ = Y ∩ A₁ := by
            rw [← hgY]; ext t; simp only [mem_inter, mem_union]
            exact ⟨fun ⟨htX, ht1⟩ => ⟨Or.inl htX, ht1⟩,
              fun ⟨h, ht1⟩ => ⟨h.resolve_right (disjoint_left.1 hdisj ht1), ht1⟩⟩
          obtain ⟨y, hyEq⟩ := card_eq_one.1 (by omega : (X ∩ A₂).card = 1)
          have hyM : y ∈ X ∩ A₂ := hyEq.symm ▸ mem_singleton_self y
          refine mem_image.2 ⟨y, (mem_inter.1 hyM).2, ?_⟩
          rw [← hXA1eq, ← singleton_union, ← hyEq, union_comm, ← hEqU]
      exact (card_le_card hsub).trans (card_image_le.trans hc₂.le)
    · have hsub : B3.filter (fun X => g X = Y) ⊆ A₁.image (fun x => insert x (Y ∩ A₂)) :=
        fun X hX => by
          obtain ⟨hXB3, hgY⟩ := mem_filter.1 hX
          obtain ⟨hX3, hXn12⟩ := mem_sdiff.1 hXB3
          obtain ⟨hXB, hXc⟩ := mem_filter.1 hX3
          have hXS : X ⊆ A₁ ∪ A₂ := hS ▸ mem_powerset.1 (hBsub hXB)
          have hEqU : X = (X ∩ A₁) ∪ (X ∩ A₂) := by
            ext t; simp only [mem_union, mem_inter]
            exact ⟨fun ht => (mem_union.1 (hXS ht)).elim (fun h => Or.inl ⟨ht, h⟩)
              (fun h => Or.inr ⟨ht, h⟩), fun h => h.elim And.left And.left⟩
          have hcsum : (X ∩ A₁).card + (X ∩ A₂).card = 3 := by
            have hd := hdisj.mono (inter_subset_right (s₁ := X)) (inter_subset_right (s₁ := X))
            rw [← card_union_of_disjoint hd, ← hEqU, hXc]
          have hne2 : (X ∩ A₁).card ≠ 2 := fun h2 => by
            simp only [g, h2, ↓reduceIte] at hgY; exact hA2Y (hgY ▸ subset_union_right)
          simp only [g, hne2, ↓reduceIte] at hgY
          have hXA2eq : X ∩ A₂ = Y ∩ A₂ := by
            rw [← hgY]; ext t; simp only [mem_inter, mem_union]
            exact ⟨fun ⟨htX, ht2⟩ => ⟨Or.inl htX, ht2⟩,
              fun ⟨h, ht2⟩ => ⟨h.resolve_right (disjoint_right.1 hdisj ht2), ht2⟩⟩
          have hne3 : (X ∩ A₁).card ≠ 3 := fun h3 => hXn12 (by
            have h1 : X ∩ A₁ = X := eq_of_subset_of_card_le inter_subset_left (by omega)
            simp [eq_of_subset_of_card_le (h1 ▸ inter_subset_right) (by omega)])
          have hne0 : (X ∩ A₁).card ≠ 0 := fun h0 => hXn12 (by
            have h1 : X ∩ A₂ = X := eq_of_subset_of_card_le inter_subset_left (by omega)
            simp [eq_of_subset_of_card_le (h1 ▸ inter_subset_right) (by omega)])
          obtain ⟨x, hxEq⟩ := card_eq_one.1 (by omega : (X ∩ A₁).card = 1)
          have hxM : x ∈ X ∩ A₁ := hxEq.symm ▸ mem_singleton_self x
          refine mem_image.2 ⟨x, (mem_inter.1 hxM).2, ?_⟩
          rw [← hXA2eq, ← singleton_union, ← hxEq, ← hEqU]
      exact (card_le_card hsub).trans (card_image_le.trans hc₁.le)
  have hB3le : B3.card ≤ 3 * B5.card := by
    calc
      B3.card = ∑ Y ∈ B5, (B3.filter (fun X => g X = Y)).card := by
        rw [card_eq_sum_ones, ← sum_fiberwise_of_maps_to hg_mem]
        exact sum_congr rfl fun Y _ => (card_eq_sum_ones _).symm
      _ ≤ ∑ _Y ∈ B5, 3 := sum_le_sum hfib_le
      _ = 3 * B5.card := by rw [sum_const, smul_eq_mul, mul_comm]
  omega

namespace BM11Ctx

/-! ### 2. Lemma 3.6: No two distinct 3-element sets -/

/-- **Bošnjak–Marković Lemma 3.6.** An 11-element counterexample contains no two distinct
3-element sets. -/
theorem no_two_triples (ctx : BM11Ctx) {A₁ A₂ : Finset ℕ}
    (hA₁ : A₁ ∈ ctx.F) (hA₂ : A₂ ∈ ctx.F) (h12 : A₁ ≠ A₂)
    (hc₁ : A₁.card = 3) (hc₂ : A₂.card = 3) : False := by
  have hdisj : Disjoint A₁ A₂ := by
    rw [disjoint_iff_inter_eq_empty]
    by_contra hne
    exact ctx.no_two_triples_inter hA₁ hA₂ h12 hc₁ hc₂ (nonempty_iff_ne_empty.2 hne)
  set S := A₁ ∪ A₂
  have hS : S.card = 6 := by rw [card_union_of_disjoint hdisj, hc₁, hc₂]
  have hSF : S ∈ ctx.F := ctx.closed _ hA₁ _ hA₂
  have hSU : S ⊆ ground ctx.F := subset_ground hSF
  have hUScard : (ground ctx.F \ S).card = 5 := by
    rw [card_sdiff, inter_eq_left.2 hSU, ctx.ground_card, hS]
  have hA1S : A₁ ⊆ S := subset_union_left
  have hA2S : A₂ ⊆ S := subset_union_right
  let w : ℕ → ℕ := fun x => if x ∈ S then 5 else 2
  have htotW : ∑ x ∈ ground ctx.F, w x = 40 := by
    rw [← union_sdiff_of_subset hSU, sum_union disjoint_sdiff]
    have h1 : ∑ x ∈ S, w x = 30 := by
      rw [sum_congr rfl fun x hx => show w x = 5 by simp [w, hx], sum_const, smul_eq_mul, hS]
    have h2 : ∑ x ∈ ground ctx.F \ S, w x = 10 := by
      rw [sum_congr rfl fun x hx => show w x = 2 by simp [w, (mem_sdiff.1 hx).2], sum_const,
        smul_eq_mul, hUScard]
    omega
  have hwt_pos : 0 < ∑ x ∈ ground ctx.F, w x := by omega
  have hshare : ∀ {K}, K ⊆ ground ctx.F \ S →
      let p := fun i => ((slice ctx.F S K).filter (·.card = i)).card
      ctx.sliceShare S w K =
        2 * ((p 0 : ℤ) * (2 * (K.card : ℤ) - 20) + (p 1 : ℤ) * (2 * (K.card : ℤ) - 15) +
          (p 2 : ℤ) * (2 * (K.card : ℤ) - 10) + (p 3 : ℤ) * (2 * (K.card : ℤ) - 5) +
          (p 4 : ℤ) * (2 * (K.card : ℤ)) + (p 5 : ℤ) * (2 * (K.card : ℤ) + 5) +
          (p 6 : ℤ) * (2 * (K.card : ℤ) + 10)) := by
    intro K hK; dsimp only; rw [ctx.sliceShare_eq_sum hSU w hK]
    have hterm : ∀ X ∈ slice ctx.F S K,
        (2 * ∑ x ∈ X, (w x : ℤ) + 2 * ∑ x ∈ K, (w x : ℤ) - ∑ x ∈ ground ctx.F, (w x : ℤ)) =
          2 * (5 * (X.card : ℤ) + 2 * (K.card : ℤ) - 20) := fun X hX => by
      have hXS := mem_powerset.1 (slice_subset_powerset ctx.F S K hX)
      have hXw : ∑ x ∈ X, (w x : ℤ) = 5 * (X.card : ℤ) := by
        rw [sum_congr rfl fun x hx => show (w x : ℤ) = 5 by simp [w, hXS hx], sum_const,
          nsmul_eq_mul]; ring
      have hKw : ∑ x ∈ K, (w x : ℤ) = 2 * (K.card : ℤ) := by
        rw [sum_congr rfl fun x hx => show (w x : ℤ) = 2 by simp [w, (mem_sdiff.1 (hK hx)).2],
          sum_const, nsmul_eq_mul]; ring
      have hUw : ∑ x ∈ ground ctx.F, (w x : ℤ) = 40 := by rw [← Nat.cast_sum, htotW]; rfl
      rw [hXw, hKw, hUw]; ring
    rw [sum_congr rfl hterm, ← mul_sum]
    congr 1
    have hlt : ∀ X ∈ slice ctx.F S K, X.card ∈ range 7 := fun X hX => mem_range.2
      (by have := card_le_card (mem_powerset.1 (slice_subset_powerset ctx.F S K hX)); omega)
    rw [← sum_fiberwise_of_maps_to hlt]
    have hfib : ∀ i ∈ range 7, ∑ X ∈ (slice ctx.F S K).filter (·.card = i),
        (5 * (X.card : ℤ) + 2 * (K.card : ℤ) - 20) =
        (((slice ctx.F S K).filter (·.card = i)).card : ℤ) *
          (5 * (i : ℤ) + 2 * (K.card : ℤ) - 20) :=
      fun i _ => by
        rw [sum_congr rfl fun X hX => by rw [(mem_filter.1 hX).2], sum_const, nsmul_eq_mul]
    rw [sum_congr rfl hfib]; simp only [sum_range_succ, sum_range_zero, zero_add]; push_cast; ring
  have hp6_eq : ∀ {K}, K ∈ ctx.F.image (· \ S) →
      ((slice ctx.F S K).filter (·.card = 6)).card = 1 := fun {K} hKB => by
    have hEq : (slice ctx.F S K).filter (·.card = 6) = {S} := by
      ext X; simp only [mem_filter, mem_singleton]
      exact ⟨fun ⟨hX, hXc⟩ => eq_of_subset_of_card_le
        (mem_powerset.1 (slice_subset_powerset ctx.F S K hX)) (by omega),
        fun h => by rw [h]; exact ⟨ctx.slice_top_mem hKB hSF, hS⟩⟩
    rw [hEq, card_singleton]
  have hk0 : -40 ≤ ctx.sliceShare S w ∅ := by
    rw [hshare (empty_subset _)]
    set sl := slice ctx.F S ∅
    have hd0 : Disjoint (∅ : Finset ℕ) S := disjoint_empty_left S
    have h0m : ∅ ∈ sl := (mem_slice_iff_union hd0).2 ⟨empty_subset S, by simpa using ctx.empty_mem⟩
    have hp0 : (sl.filter (·.card = 0)).card = 1 := by
      have : sl.filter (·.card = 0) = {∅} := by
        ext X; simp only [mem_filter, card_eq_zero, mem_singleton]
        exact ⟨And.right, fun h => ⟨h ▸ h0m, h⟩⟩
      rw [this, card_singleton]
    have hp1 : (sl.filter (·.card = 1)).card = 0 := card_eq_zero.2
      (eq_empty_iff_forall_notMem.2 fun X hX => ctx.no_card_one
        (by simpa using ((mem_slice_iff_union hd0).1 (mem_filter.1 hX).1).2) (mem_filter.1 hX).2)
    have hp2 : (sl.filter (·.card = 2)).card = 0 := card_eq_zero.2
      (eq_empty_iff_forall_notMem.2 fun X hX => ctx.no_card_two
        (by simpa using ((mem_slice_iff_union hd0).1 (mem_filter.1 hX).1).2) (mem_filter.1 hX).2)
    have hp3 : (sl.filter (·.card = 3)).card ≤ 2 := by
      have hsub : sl.filter (·.card = 3) ⊆ {A₁, A₂} := fun X hX => by
        obtain ⟨hXsl, hXc⟩ := mem_filter.1 hX
        obtain ⟨hXS, hXF0⟩ := (mem_slice_iff_union hd0).1 hXsl
        have hXF : X ∈ ctx.F := by simpa using hXF0
        by_contra hne
        simp only [mem_insert, mem_singleton, not_or] at hne
        obtain ⟨x, hxX⟩ := card_pos.1 (by omega : 0 < X.card)
        rcases mem_union.1 (hXS hxX) with hx1 | hx2
        · exact ctx.no_two_triples_inter hXF hA₁ hne.1 hXc hc₁ ⟨x, mem_inter.2 ⟨hxX, hx1⟩⟩
        · exact ctx.no_two_triples_inter hXF hA₂ hne.2 hXc hc₂ ⟨x, mem_inter.2 ⟨hxX, hx2⟩⟩
      exact (card_le_card hsub).trans (by rw [card_pair h12])
    have hp6 : (sl.filter (·.card = 6)).card = 1 := hp6_eq (ctx.empty_mem_bases S)
    dsimp only; change 2 * _ ≥ _
    rw [card_empty, Nat.cast_zero, hp0, hp1, hp2, hp6]; omega
  have hk_ge : ∀ K ∈ ctx.F.image (· \ S),
      (K.card ≠ 0 → K.card ≠ 5 → 0 ≤ ctx.sliceShare S w K) ∧
      (K.card = 5 → 40 ≤ ctx.sliceShare S w K) := by
    intro K hKB
    have hKsub : K ⊆ ground ctx.F \ S := ctx.base_subset_sdiff hKB
    have hKdS : Disjoint K S := disjoint_sdiff.symm.mono_left hKsub
    have hKle5 : K.card ≤ 5 := (card_le_card hKsub).trans hUScard.le
    set sl := slice ctx.F S K
    let p := fun i => (sl.filter (·.card = i)).card
    have hslSub : sl ⊆ S.powerset := slice_subset_powerset ctx.F S K
    have hslUC : UnionClosed sl := slice_unionClosed ctx.closed S K
    have hp6 : p 6 = 1 := hp6_eq hKB
    have hsh : ctx.sliceShare S w K =
        2 * ((p 0 : ℤ) * (2 * (K.card : ℤ) - 20) + (p 1 : ℤ) * (2 * (K.card : ℤ) - 15) +
          (p 2 : ℤ) * (2 * (K.card : ℤ) - 10) + (p 3 : ℤ) * (2 * (K.card : ℤ) - 5) +
          (p 4 : ℤ) * (2 * (K.card : ℤ)) + (p 5 : ℤ) * (2 * (K.card : ℤ) + 5) +
          (p 6 : ℤ) * (2 * (K.card : ℤ) + 10)) := hshare hKsub
    obtain ⟨hp1_p4, h0_p3, hR_p5, m, n, hm3, hn3, hQmn, hMN4, hMN5⟩ :=
      lemma36_slice_bounds hc₁ hc₂ hdisj rfl hslSub hslUC
        (fun _ hX => slice_closed_with ctx.closed hA₁ hA1S hX)
        (fun _ hX => slice_closed_with ctx.closed hA₂ hA2S hX)
    have hp0_le1 : p 0 ≤ 1 := (card_le_card fun X hX =>
      mem_singleton.2 (card_eq_zero.1 (mem_filter.1 hX).2)).trans (by simp)
    have hp3_of_p0 : 2 * p 0 ≤ p 3 := by
      by_cases h0 : p 0 = 0
      · omega
      · obtain ⟨X, hX⟩ := card_pos.1 (by omega : 0 < p 0)
        have h0m : ∅ ∈ sl := card_eq_zero.1 (mem_filter.1 hX).2 ▸ (mem_filter.1 hX).1
        have := h0_p3 h0m; dsimp only [p] at *; omega
    have hp2_split :
        ((sl.filter (·.card = 2)).filter (fun X => (X ∩ A₁).card = 1)).card +
        ((sl.filter (·.card = 2)).filter (fun X => ¬ (X ∩ A₁).card = 1)).card = p 2 :=
      card_filter_add_not _ _
    refine ⟨fun hne0 hne5 => ?_, fun hc5 => ?_⟩
    · rcases (show K.card = 1 ∨ K.card = 2 ∨ K.card = 3 ∨ K.card = 4 by omega) with
        hc | hc | hc | hc
      · rw [hsh, hc, hp6]
        have hp0 : p 0 = 0 := card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun X hX => by
          obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hX).1
          exact ctx.no_card_one hXKF
            (by rw [card_union_of_disjoint (hKdS.symm.mono_left hXS), (mem_filter.1 hX).2, hc]))
        have hp1 : p 1 = 0 := card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun X hX => by
          obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hX).1
          exact ctx.no_card_two hXKF
            (by rw [card_union_of_disjoint (hKdS.symm.mono_left hXS), (mem_filter.1 hX).2, hc]))
        have hp2 : p 2 = 0 := card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun X hX => by
          obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hX).1
          have hXc := (mem_filter.1 hX).2
          have hXK3 : (X ∪ K).card = 3 := by
            rw [card_union_of_disjoint (hKdS.symm.mono_left hXS), hXc, hc]
          obtain ⟨x, hxX⟩ := card_pos.1 (by omega : 0 < X.card)
          obtain ⟨k0, hk0⟩ := card_pos.1 (by omega : 0 < K.card)
          have hk0nS : k0 ∉ S := disjoint_left.1 hKdS hk0
          rcases mem_union.1 (hXS hxX) with hx1 | hx2
          · exact ctx.no_two_triples_inter hXKF hA₁
              (fun h => hk0nS (hA1S (h ▸ mem_union_right X hk0))) hXK3 hc₁
              ⟨x, mem_inter.2 ⟨mem_union_left K hxX, hx1⟩⟩
          · exact ctx.no_two_triples_inter hXKF hA₂
              (fun h => hk0nS (hA2S (h ▸ mem_union_right X hk0))) hXK3 hc₂
              ⟨x, mem_inter.2 ⟨mem_union_left K hxX, hx2⟩⟩)
        have hp3le4 : p 3 ≤ 4 := by
          set B3 := sl.filter (·.card = 3)
          have hinter1 : ∀ X ∈ B3, ∀ Y ∈ B3, X ≠ Y → (X ∩ Y).card ≤ 1 := fun X hX Y hY hXY => by
            obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hX).1
            obtain ⟨hYS, hYKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hY).1
            have hdX := hKdS.symm.mono_left hXS; have hdY := hKdS.symm.mono_left hYS
            have hneq : X ∪ K ≠ Y ∪ K := fun h => hXY (by
              have := congrArg (· \ K) h
              simpa [union_sdiff_cancel_right hdX, union_sdiff_cancel_right hdY] using this)
            have hi := ctx.card_inter_quads_le_two hXKF hYKF hneq
              (by rw [card_union_of_disjoint hdX, (mem_filter.1 hX).2, hc])
              (by rw [card_union_of_disjoint hdY, (mem_filter.1 hY).2, hc])
            have hEq : (X ∪ K) ∩ (Y ∪ K) = (X ∩ Y) ∪ K := (inter_union_distrib_right X Y K).symm
            rw [hEq, card_union_of_disjoint (hdX.mono_left inter_subset_left), hc] at hi; omega
          have hdeg2 : ∀ x ∈ S, (B3.filter (x ∈ ·)).card ≤ 2 := fun x hxS => by
            have hdisjE : (((B3.filter (x ∈ ·)).image (fun A : Finset ℕ => A.erase x)) :
                Set (Finset ℕ)).PairwiseDisjoint id := by
              intro P hP Q hQ hPQ
              obtain ⟨X, hX, rfl⟩ := mem_image.1 (mem_coe.1 hP)
              obtain ⟨Y, hY, rfl⟩ := mem_image.1 (mem_coe.1 hQ)
              have hXY : X ≠ Y := fun h => hPQ (congrArg (fun A : Finset ℕ => A.erase x) h)
              rw [Function.onFun, disjoint_iff_inter_eq_empty]
              by_contra hne; obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 hne
              dsimp only [id] at hy
              have hyX := mem_erase.1 (mem_inter.1 hy).1
              have hyY := mem_erase.1 (mem_inter.1 hy).2
              have h2 : 2 ≤ (X ∩ Y).card := (by rw [card_pair hyX.1.symm] :
                2 ≤ ({x, y} : Finset ℕ).card).trans (card_le_card fun t ht => by
                simp only [mem_insert, mem_singleton] at ht
                rcases ht with rfl | rfl
                · exact mem_inter.2 ⟨(mem_filter.1 hX).2, (mem_filter.1 hY).2⟩
                · exact mem_inter.2 ⟨hyX.2, hyY.2⟩)
              have := hinter1 X (mem_filter.1 hX).1 Y (mem_filter.1 hY).1 hXY; omega
            have hsumE : ∑ P ∈ (B3.filter (x ∈ ·)).image (fun A : Finset ℕ => A.erase x),
                P.card ≤ (S.erase x).card :=
              sum_card_le_of_pairwiseDisjoint hdisjE fun P hP => by
                obtain ⟨X, hX, rfl⟩ := mem_image.1 hP
                exact fun t ht => mem_erase.2 ⟨(mem_erase.1 ht).1,
                  mem_powerset.1 (hslSub (mem_filter.1 (mem_filter.1 hX).1).1) (mem_erase.1 ht).2⟩
            have hinjE : Set.InjOn (fun A : Finset ℕ => A.erase x) (B3.filter (x ∈ ·)) :=
              fun X hX Y hY hXY => by
                have := congrArg (insert x ·) hXY
                simpa [insert_erase (mem_filter.1 hX).2,
                  insert_erase (mem_filter.1 hY).2] using this
            have h2c : ∀ P ∈ (B3.filter (x ∈ ·)).image (fun A : Finset ℕ => A.erase x),
                P.card = 2 := fun P hP => by
              obtain ⟨X, hX, rfl⟩ := mem_image.1 hP
              rw [card_erase_of_mem (mem_filter.1 hX).2, (mem_filter.1 (mem_filter.1 hX).1).2]
            rw [sum_congr rfl h2c, sum_const, smul_eq_mul, card_image_of_injOn hinjE,
              card_erase_of_mem hxS, hS] at hsumE
            omega
          have hdouble : 3 * p 3 = ∑ x ∈ S, (B3.filter (x ∈ ·)).card := by
            have h1 : ∑ x ∈ S, (B3.filter (x ∈ ·)).card = ∑ X ∈ B3, (S.filter (· ∈ X)).card := by
              simp_rw [card_eq_sum_ones, sum_filter]
              exact sum_comm
            have h2 : ∀ X ∈ B3, (S.filter (· ∈ X)).card = 3 := fun X hX => by
              have hXS := mem_powerset.1 (hslSub (mem_filter.1 hX).1)
              have : S.filter (· ∈ X) = X := by
                ext t; simp only [mem_filter]; exact ⟨And.right, fun h => ⟨hXS h, h⟩⟩
              rw [this, (mem_filter.1 hX).2]
            rw [h1, sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
          have hle12 : ∑ x ∈ S, (B3.filter (x ∈ ·)).card ≤ 12 :=
            (sum_le_sum hdeg2).trans (by rw [sum_const, smul_eq_mul, hS])
          omega
        rw [hp0, hp1, hp2]; dsimp only [p] at *; omega
      · rw [hsh, hc, hp6]
        have hp0 : p 0 = 0 := card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun X hX => by
          obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hX).1
          exact ctx.no_card_two hXKF
            (by rw [card_union_of_disjoint (hKdS.symm.mono_left hXS), (mem_filter.1 hX).2, hc]))
        have hp1 : p 1 = 0 := card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun X hX => by
          obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hX).1
          have hXc := (mem_filter.1 hX).2
          have hXK3 : (X ∪ K).card = 3 := by
            rw [card_union_of_disjoint (hKdS.symm.mono_left hXS), hXc, hc]
          obtain ⟨x, hxX⟩ := card_pos.1 (by omega : 0 < X.card)
          obtain ⟨k0, hk0⟩ := card_pos.1 (by omega : 0 < K.card)
          have hk0nS : k0 ∉ S := disjoint_left.1 hKdS hk0
          rcases mem_union.1 (hXS hxX) with hx1 | hx2
          · exact ctx.no_two_triples_inter hXKF hA₁
              (fun h => hk0nS (hA1S (h ▸ mem_union_right X hk0))) hXK3 hc₁
              ⟨x, mem_inter.2 ⟨mem_union_left K hxX, hx1⟩⟩
          · exact ctx.no_two_triples_inter hXKF hA₂
              (fun h => hk0nS (hA2S (h ▸ mem_union_right X hk0))) hXK3 hc₂
              ⟨x, mem_inter.2 ⟨mem_union_left K hxX, hx2⟩⟩)
        have h3le := lemma36_triples_le_three_mul_five hc₁ hc₂ hdisj rfl hslSub
          (fun _ hX => slice_closed_with ctx.closed hA₁ hA1S hX)
          (fun _ hX => slice_closed_with ctx.closed hA₂ hA2S hX)
        have hB2disj : ((sl.filter (·.card = 2)) : Set (Finset ℕ)).PairwiseDisjoint id := by
          intro X hX Y hY hXY
          rw [Function.onFun, disjoint_iff_inter_eq_empty]
          by_contra hne; obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.2 hne
          dsimp only [id] at hu
          have hX' := mem_filter.1 hX; have hY' := mem_filter.1 hY
          obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 hX'.1
          obtain ⟨hYS, hYKF⟩ := (mem_slice_iff_union hKdS).1 hY'.1
          have hdX := hKdS.symm.mono_left hXS; have hdY := hKdS.symm.mono_left hYS
          have hneq : X ∪ K ≠ Y ∪ K := fun h => hXY (by
            have := congrArg (· \ K) h
            simpa [union_sdiff_cancel_right hdX, union_sdiff_cancel_right hdY] using this)
          have hge3 : 3 ≤ ((X ∪ K) ∩ (Y ∪ K)).card := by
            have hEq : (X ∪ K) ∩ (Y ∪ K) = (X ∩ Y) ∪ K := (inter_union_distrib_right X Y K).symm
            rw [hEq, card_union_of_disjoint (hdX.mono_left inter_subset_left), hc]
            have := card_pos.2 ⟨u, hu⟩; omega
          exact absurd (ctx.card_inter_quads_le_two hXKF hYKF hneq
            (by rw [card_union_of_disjoint hdX, hX'.2, hc])
            (by rw [card_union_of_disjoint hdY, hY'.2, hc])) (by omega)
        have hp2le3 : p 2 ≤ 3 := by
          have hsum2 : ∑ X ∈ sl.filter (·.card = 2), X.card ≤ S.card :=
            sum_card_le_of_pairwiseDisjoint hB2disj fun X hX =>
              mem_powerset.1 (hslSub (mem_filter.1 hX).1)
          have hl : ∑ X ∈ sl.filter (·.card = 2), X.card = 2 * p 2 := by
            rw [sum_congr rfl fun X hX => (mem_filter.1 hX).2, sum_const, smul_eq_mul, mul_comm]
          omega
        by_cases hp2_3 : p 2 = 3
        · obtain ⟨X, Y, Z, hXY, hXZ, hYZ, hEq3⟩ := card_eq_three.1 hp2_3
          have hXm : X ∈ sl.filter (·.card = 2) := hEq3 ▸ by simp
          have hYm : Y ∈ sl.filter (·.card = 2) := hEq3 ▸ by simp
          have hZm : Z ∈ sl.filter (·.card = 2) := hEq3 ▸ by simp
          have hdXY : Disjoint X Y := hB2disj hXm hYm hXY
          have hdXZ : Disjoint X Z := hB2disj hXm hZm hXZ
          have hdYZ : Disjoint Y Z := hB2disj hYm hZm hYZ
          have hXY_ne_XZ : X ∪ Y ≠ X ∪ Z := fun h => by
            have hYsub : Y ⊆ Z := fun t ht =>
              (mem_union.1 (h ▸ mem_union_right X ht)).resolve_left (disjoint_right.1 hdXY ht)
            exact hYZ (eq_of_subset_of_card_le hYsub (by
              have := (mem_filter.1 hYm).2; have := (mem_filter.1 hZm).2; omega))
          have hXY_ne_YZ : X ∪ Y ≠ Y ∪ Z := fun h => by
            have hXsub : X ⊆ Z := fun t ht =>
              (mem_union.1 (h ▸ mem_union_left Y ht)).resolve_left (disjoint_left.1 hdXY ht)
            exact hXZ (eq_of_subset_of_card_le hXsub (by
              have := (mem_filter.1 hXm).2; have := (mem_filter.1 hZm).2; omega))
          have hXZ_ne_YZ : X ∪ Z ≠ Y ∪ Z := fun h => by
            have hXsub : X ⊆ Y := fun t ht =>
              (mem_union.1 (h ▸ mem_union_left Z ht)).resolve_right (disjoint_left.1 hdXZ ht)
            exact hXY (eq_of_subset_of_card_le hXsub (by
              have := (mem_filter.1 hXm).2; have := (mem_filter.1 hYm).2; omega))
          have hsub4 : ({X ∪ Y, X ∪ Z, Y ∪ Z} : Finset (Finset ℕ)) ⊆ sl.filter (·.card = 4) :=
            fun W hW => by
              simp only [mem_insert, mem_singleton] at hW
              rcases hW with rfl | rfl | rfl
              · exact mem_filter.2 ⟨hslUC _ (mem_filter.1 hXm).1 _ (mem_filter.1 hYm).1,
                  by rw [card_union_of_disjoint hdXY, (mem_filter.1 hXm).2, (mem_filter.1 hYm).2]⟩
              · exact mem_filter.2 ⟨hslUC _ (mem_filter.1 hXm).1 _ (mem_filter.1 hZm).1,
                  by rw [card_union_of_disjoint hdXZ, (mem_filter.1 hXm).2, (mem_filter.1 hZm).2]⟩
              · exact mem_filter.2 ⟨hslUC _ (mem_filter.1 hYm).1 _ (mem_filter.1 hZm).1,
                  by rw [card_union_of_disjoint hdYZ, (mem_filter.1 hYm).2, (mem_filter.1 hZm).2]⟩
          have hp4_3 : 3 ≤ p 4 := (by
            rw [card_insert_of_notMem (by simp [hXY_ne_XZ, hXY_ne_YZ]), card_pair hXZ_ne_YZ] :
              3 ≤ ({X ∪ Y, X ∪ Z, Y ∪ Z} : Finset (Finset ℕ)).card).trans (card_le_card hsub4)
          rw [hp0, hp1]; dsimp only [p] at *; omega
        · rw [hp0, hp1]; dsimp only [p] at *; omega
      · rw [hsh, hc, hp6]
        have hp1le1 : p 1 ≤ 1 := by
          by_contra hgt
          obtain ⟨X, hX, Y, hY, hXY⟩ := one_lt_card.1 (by omega : 1 < p 1)
          obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hX).1
          obtain ⟨hYS, hYKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hY).1
          have hdX := hKdS.symm.mono_left hXS; have hdY := hKdS.symm.mono_left hYS
          have hneq : X ∪ K ≠ Y ∪ K := fun h => hXY (by
            have := congrArg (· \ K) h
            simpa [union_sdiff_cancel_right hdX, union_sdiff_cancel_right hdY] using this)
          have hge3 : 3 ≤ ((X ∪ K) ∩ (Y ∪ K)).card :=
            (by omega : 3 ≤ K.card).trans
              (card_le_card (subset_inter subset_union_right subset_union_right))
          exact absurd (ctx.card_inter_quads_le_two hXKF hYKF hneq
            (by rw [card_union_of_disjoint hdX, (mem_filter.1 hX).2, hc])
            (by rw [card_union_of_disjoint hdY, (mem_filter.1 hY).2, hc])) (by omega)
        have hpoly2 : m * n = 0 ∨
            4 * (m * n) + 5 ≤ 6 * (m + n) + 7 * (m.choose 2 + n.choose 2) := by
          rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl | rfl <;>
            rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl <;>
            decide
        dsimp only [p] at *; rcases hpoly2 with h0 | hle <;> omega
      · rw [hsh, hc, hp6]
        have hpoly : 2 * (m * n) ≤ 1 * (m + n) + 11 * (m.choose 2 + n.choose 2) + 12 := by
          rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl | rfl <;>
            rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl <;>
            decide
        dsimp only [p] at *; omega
    · rw [hsh, hc5, hp6]; dsimp only [p] at *; omega
  have hTop : 40 ≤ ctx.sliceShare S w (ground ctx.F \ S) :=
    (hk_ge (ground ctx.F \ S) (ctx.top_mem_bases S)).2 hUScard
  have hRest : ∀ K ∈ ctx.F.image (· \ S), K ≠ ∅ → K ≠ ground ctx.F \ S →
      K ∉ (∅ : Finset (Finset ℕ)) → 0 ≤ ctx.sliceShare S w K := fun K hKB hne0 hneT _ => by
    have hKsub := ctx.base_subset_sdiff hKB
    exact (hk_ge K hKB).1 (fun h => hne0 (card_eq_zero.1 h))
      (fun h => hneT (eq_of_subset_of_card_le hKsub (by omega)))
  have hsum := ctx.sum_bases_ge_of_partition hSU (by omega) w ∅ (cBad := 0) (by simp) hk0 hTop
    (by simp) hRest
  exact ctx.absurd_of_sliceShare_sum_nonneg hSU hwt_pos (by simp at hsum; omega)

/-! ### 3. Lemma 3.7: No 3-element set contained in a 4-element set -/

/-- **Bošnjak–Marković Lemma 3.7.** An 11-element counterexample contains no 3-element set
contained in a 4-element set. -/
theorem no_triple_subset_quad (ctx : BM11Ctx) {A₁ A₂ : Finset ℕ}
    (hA₁ : A₁ ∈ ctx.F) (hA₂ : A₂ ∈ ctx.F) (hc₁ : A₁.card = 3) (hc₂ : A₂.card = 4)
    (hsub : A₁ ⊆ A₂) : False := by
  obtain ⟨a, b, c, hab, hac, hbc, hA1eq⟩ := card_eq_three.1 hc₁
  obtain ⟨d, hd⟩ := card_eq_one.1
    (by rw [card_sdiff, inter_eq_left.2 hsub, hc₂, hc₁] : (A₂ \ A₁).card = 1)
  have hdM : d ∈ A₂ \ A₁ := hd.symm ▸ mem_singleton_self d
  have hd2 : d ∈ A₂ := (mem_sdiff.1 hdM).1
  have hdn1 : d ∉ A₁ := (mem_sdiff.1 hdM).2
  have hda : d ≠ a := fun h => hdn1 (h ▸ hA1eq ▸ by simp)
  have hdb : d ≠ b := fun h => hdn1 (h ▸ hA1eq ▸ by simp)
  have hdc : d ≠ c := fun h => hdn1 (h ▸ hA1eq ▸ by simp)
  have hA2eq : A₂ = {a, b, c, d} := by
    have hU := union_sdiff_of_subset hsub; rw [hd, hA1eq] at hU
    ext x; rw [← hU]; simp only [mem_union, mem_insert, mem_singleton]
    exact ⟨fun h => by rcases h with (rfl | rfl | rfl) | rfl <;> simp,
      fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
  let e : Fin 4 → ℕ := ![a, b, c, d]
  have he : Function.Injective e := by
    intro i j hij; fin_cases i <;> fin_cases j <;> dsimp [e] at hij <;>
      first | rfl | exact absurd hij (by tauto)
  set S : Finset ℕ := univ.image e
  have hSeq : S = A₂ := by
    rw [hA2eq]; ext x; simp only [S, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [e]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  have hS : S.card = 4 := by rw [hSeq, hc₂]
  have hSF : S ∈ ctx.F := hSeq ▸ hA₂
  have hA1S : A₁ ⊆ S := hSeq ▸ hsub
  have hSU : S ⊆ ground ctx.F := subset_ground hSF
  have hUScard : (ground ctx.F \ S).card = 7 := by
    rw [card_sdiff, inter_eq_left.2 hSU, ctx.ground_card, hS]
  let wS : Fin 4 → ℕ := ![3, 3, 3, 2]
  let w := mkWeight e wS 1
  have hwt : ∀ s : Finset (Fin 4), wt_l37 (encFin s) = ∑ i ∈ s, wS i :=
    Vaughan.sum_fin_eq_wt4 3 3 3 2
  have htotW : (∑ i : Fin 4, wS i) + (11 - 4) * 1 = 18 := by decide
  have hwt_pos : 0 < ∑ x ∈ ground ctx.F, w x := by
    rw [ctx.sum_mkWeight_ground he hSU wS 1, htotW]; omega
  have hcode1 : encFin (pullFin e A₁) = 7 := by
    have : A₁ = ({0, 1, 2} : Finset (Fin 4)).image e := by rw [hA1eq]; ext x; simp [e]
    rw [this, encFin_pullFin_image he]; decide
  have hcode2 : encFin (pullFin e S) = 15 := by
    have : S = (univ : Finset (Fin 4)).image e := rfl
    rw [this, encFin_pullFin_image he]; decide
  have hcl7 : ∀ K, ∀ x ∈ ctx.sliceCodes e K, Nat.lor x 7 ∈ ctx.sliceCodes e K := fun K =>
    hcode1 ▸ ctx.sliceCodes_closed_of_mem e K hA₁ hA1S
  have hcl15 : ∀ K, ∀ x ∈ ctx.sliceCodes e K, Nat.lor x 15 ∈ ctx.sliceCodes e K := fun K =>
    hcode2 ▸ ctx.sliceCodes_closed_of_mem e K hSF subset_rfl
  have hshare : ∀ {K}, K ⊆ ground ctx.F \ S →
      ctx.sliceShare S w K =
        2 * ∑ x ∈ ctx.sliceCodes e K, ((wt_l37 x : ℤ) - (9 - (K.card : ℤ))) := by
    intro K hK
    rw [ctx.sliceShare_eq_codes_sum he hSU wS 1 hK hwt, htotW]
    conv_rhs => rw [mul_sum]
    exact sum_congr rfl fun x _ => by push_cast; ring
  have hshareX : ∀ {K}, K ⊆ ground ctx.F \ S →
      ctx.sliceShare S w K =
        2 * ∑ X ∈ slice ctx.F S K,
          ((3 * (X.card : ℤ) - if d ∈ X then 1 else 0) + (K.card : ℤ) - 9) := by
    intro K hK
    rw [ctx.sliceShare_eq_sum hSU w hK]
    conv_rhs => rw [mul_sum]
    have htot := ctx.sum_mkWeight_ground he hSU wS 1; rw [htotW] at htot
    refine sum_congr rfl fun X hX => ?_
    have hXS := mem_powerset.1 (slice_subset_powerset ctx.F S K hX)
    have hXsum : ∑ x ∈ X, (w x : ℤ) = 3 * (X.card : ℤ) - if d ∈ X then 1 else 0 := by
      have hterm : ∀ x ∈ X, (w x : ℤ) = 3 - if x = d then 1 else 0 := fun x hx => by
        obtain ⟨i, -, rfl⟩ := mem_image.1 (hXS hx)
        simp only [w, mkWeight_apply he wS 1 i, wS]
        fin_cases i <;> simp [e, hda.symm, hdb.symm, hdc.symm]
      rw [sum_congr rfl hterm, sum_sub_distrib, sum_const, nsmul_eq_mul, sum_ite_eq']
      ring
    have hKsum : ∑ x ∈ K, (w x : ℤ) = (K.card : ℤ) := by
      have h1 : ∀ x ∈ K, (w x : ℤ) = 1 := fun x hx => by
        have hxn : x ∉ univ.image e := (mem_sdiff.1 (hK hx)).2
        simp [w, mkWeight_outside wS 1 hxn]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]; ring
    have hUsum : ∑ x ∈ ground ctx.F, (w x : ℤ) = 18 := by rw [← Nat.cast_sum, htot]; rfl
    rw [hXsum, hKsum, hUsum]; ring
  have hk0 : -14 ≤ ctx.sliceShare S w ∅ := by
    rw [hshareX (empty_subset _)]
    have hd0 : Disjoint (∅ : Finset ℕ) S := disjoint_empty_left S
    have hEq : slice ctx.F S ∅ = {∅, A₁, S} := by
      ext X; rw [mem_slice_iff_union hd0]; simp only [mem_insert, mem_singleton, union_empty]
      constructor
      · rintro ⟨hXS, hXF⟩
        by_cases h0 : X = ∅
        · exact Or.inl h0
        · have hge3 := ctx.three_le_card hXF h0
          have hle4 : X.card ≤ 4 := (card_le_card hXS).trans hS.le
          rcases (show X.card = 3 ∨ X.card = 4 by omega) with h3 | h4
          · right; left; by_contra hne
            exact ctx.no_two_triples hXF hA₁ hne h3 hc₁
          · right; right; exact eq_of_subset_of_card_le hXS (by omega)
      · rintro (rfl | rfl | rfl)
        · exact ⟨empty_subset S, ctx.empty_mem⟩
        · exact ⟨hA1S, hA₁⟩
        · exact ⟨subset_rfl, hSF⟩
    have h0n1 : (∅ : Finset ℕ) ≠ A₁ := fun h => by rw [← h] at hc₁; simp at hc₁
    have h0nS : (∅ : Finset ℕ) ≠ S := fun h => by rw [← h] at hS; simp at hS
    have h1nS : A₁ ≠ S := fun h => by rw [h, hS] at hc₁; omega
    have hdS : d ∈ S := hSeq ▸ hd2
    rw [hEq, sum_insert (by simp [h0n1, h0nS]), sum_pair h1nS]
    simp [hc₁, hS, hdn1, hdS]
  have hk_ge : ∀ K ∈ ctx.F.image (· \ S),
      (K.card ≠ 0 → K.card ≠ 7 → 0 ≤ ctx.sliceShare S w K) ∧
      (K.card = 7 → 14 ≤ ctx.sliceShare S w K) := by
    intro K hKB
    have hKsub := ctx.base_subset_sdiff hKB
    have hKdS : Disjoint K S := disjoint_sdiff.symm.mono_left hKsub
    have hKle7 : K.card ≤ 7 := (card_le_card hKsub).trans hUScard.le
    have hBlt := ctx.sliceCodes_lt e K; have hBne := ctx.sliceCodes_nonempty e hKB
    have hBuc := ctx.sliceCodes_unionClosed e K; have h7K := hcl7 K; have h15K := hcl15 K
    have hdS : d ∈ S := hSeq ▸ hd2
    refine ⟨fun hne0 hne7 => ?_, fun hc7 => ?_⟩
    · rcases (show K.card = 1 ∨ K.card = 2 ∨ K.card = 3 ∨ K.card = 4 ∨ K.card = 5 ∨ K.card = 6
        by omega) with hc | hc | hc | hc | hc | hc
      · rw [hshareX hKsub]; refine mul_nonneg (by norm_num) (sum_nonneg fun X hX => ?_)
        obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 hX
        have hcU : (X ∪ K).card = X.card + 1 := by
          rw [card_union_of_disjoint (hKdS.symm.mono_left hXS), hc]
        have hXK3 := ctx.three_le_card hXKF (fun h => by
          have := congrArg Finset.card h; rw [hcU, card_empty] at this; omega)
        have hXc : 3 ≤ X.card := by
          by_contra hlt
          have h2 : X.card = 2 := by omega
          obtain ⟨k0, hk0⟩ := card_pos.1 (by omega : 0 < K.card)
          exact ctx.no_two_triples hXKF hA₁
            (fun h => disjoint_left.1 hKdS hk0 (hA1S (h ▸ mem_union_right X hk0)))
            (by omega) hc₁
        rw [hc]; split_ifs <;> omega
      · rw [hshareX hKsub]
        set sl := slice ctx.F S K
        have hXge2 : ∀ X ∈ sl, 2 ≤ X.card := fun X hX => by
          obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 hX
          have hcU : (X ∪ K).card = X.card + 2 := by
            rw [card_union_of_disjoint (hKdS.symm.mono_left hXS), hc]
          have hXK3 := ctx.three_le_card hXKF (fun h => by
            have := congrArg Finset.card h; rw [hcU, card_empty] at this; omega)
          by_contra hlt
          obtain ⟨k0, hk0⟩ := card_pos.1 (by omega : 0 < K.card)
          exact ctx.no_two_triples hXKF hA₁
            (fun h => disjoint_left.1 hKdS hk0 (hA1S (h ▸ mem_union_right X hk0)))
            (by omega) hc₁
        have hB2disj : ((sl.filter (·.card = 2)) : Set (Finset ℕ)).PairwiseDisjoint id := by
          intro X hX Y hY hXY
          rw [Function.onFun, disjoint_iff_inter_eq_empty]
          by_contra hne; obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.2 hne
          dsimp only [id] at hu
          obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hX).1
          obtain ⟨hYS, hYKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hY).1
          have hdX := hKdS.symm.mono_left hXS; have hdY := hKdS.symm.mono_left hYS
          have hneq : X ∪ K ≠ Y ∪ K := fun h => hXY (by
            have := congrArg (· \ K) h
            simpa [union_sdiff_cancel_right hdX, union_sdiff_cancel_right hdY] using this)
          have hge3 : 3 ≤ ((X ∪ K) ∩ (Y ∪ K)).card := by
            have hEq : (X ∪ K) ∩ (Y ∪ K) = (X ∩ Y) ∪ K := (inter_union_distrib_right X Y K).symm
            rw [hEq, card_union_of_disjoint (hdX.mono_left inter_subset_left), hc]
            have := card_pos.2 ⟨u, hu⟩; omega
          exact absurd (ctx.card_inter_quads_le_two hXKF hYKF hneq
            (by rw [card_union_of_disjoint hdX, (mem_filter.1 hX).2, hc])
            (by rw [card_union_of_disjoint hdY, (mem_filter.1 hY).2, hc])) (by omega)
        have hp2le2 : (sl.filter (·.card = 2)).card ≤ 2 := by
          have hsum2 : ∑ X ∈ sl.filter (·.card = 2), X.card ≤ S.card :=
            sum_card_le_of_pairwiseDisjoint hB2disj fun X hX =>
              mem_powerset.1 (slice_subset_powerset ctx.F S K (mem_filter.1 hX).1)
          have hl : ∑ X ∈ sl.filter (·.card = 2), X.card = 2 * (sl.filter (·.card = 2)).card := by
            rw [sum_congr rfl fun X hX => (mem_filter.1 hX).2, sum_const, smul_eq_mul, mul_comm]
          omega
        let f : Finset ℕ → ℤ := fun X => (3 * (X.card : ℤ) - if d ∈ X then 1 else 0) +
          (K.card : ℤ) - 9
        have hSmem : S ∈ sl := ctx.slice_top_mem hKB hSF
        have hSge : f S = 4 := by simp [f, hS, hc, hdS]
        have hsplit : ∑ X ∈ sl, f X = ∑ X ∈ sl.filter (·.card = 2), f X +
            ∑ X ∈ sl.filter (fun X => ¬ X.card = 2), f X :=
          (sum_filter_add_sum_filter_not sl (·.card = 2) f).symm
        have hneg : -2 * ((sl.filter (·.card = 2)).card : ℤ) ≤
            ∑ X ∈ sl.filter (·.card = 2), f X := by
          calc
            -2 * ((sl.filter (·.card = 2)).card : ℤ) =
                ∑ _X ∈ sl.filter (·.card = 2), (-2 : ℤ) := by
              rw [sum_const, nsmul_eq_mul]; ring
            _ ≤ ∑ X ∈ sl.filter (·.card = 2), f X := sum_le_sum fun X hX => by
              simp only [f, (mem_filter.1 hX).2, hc]; split_ifs <;> omega
        have hpos : 4 ≤ ∑ X ∈ sl.filter (fun X => ¬ X.card = 2), f X := by
          have hSm : S ∈ sl.filter (fun X => ¬ X.card = 2) := mem_filter.2 ⟨hSmem, by omega⟩
          rw [← insert_erase hSm, sum_insert (notMem_erase _ _)]
          have hr : 0 ≤ ∑ X ∈ (sl.filter (fun X => ¬ X.card = 2)).erase S, f X :=
            sum_nonneg fun X hX => by
              obtain ⟨hXsl, hne2⟩ := mem_filter.1 (mem_of_mem_erase hX)
              have := hXge2 X hXsl; simp only [f, hc]; split_ifs <;> omega
          omega
        have hp2z : ((sl.filter (·.card = 2)).card : ℤ) ≤ 2 := by exact_mod_cast hp2le2
        change 0 ≤ 2 * ∑ X ∈ sl, f X; linarith
      · rw [hshareX hKsub]
        set sl := slice ctx.F S K
        let f : Finset ℕ → ℤ := fun X => (3 * (X.card : ℤ) - if d ∈ X then 1 else 0) +
          (K.card : ℤ) - 9
        have h0nsl : ∅ ∉ sl := fun h => by
          obtain ⟨k0, hk0⟩ := card_pos.1 (by omega : 0 < K.card)
          exact ctx.no_two_triples (by simpa using ((mem_slice_iff_union hKdS).1 h).2) hA₁
            (fun heq => disjoint_left.1 hKdS hk0 (hA1S (heq ▸ hk0))) hc hc₁
        have hp1le1 : (sl.filter (·.card = 1)).card ≤ 1 := by
          by_contra hgt
          obtain ⟨X, hX, Y, hY, hXY⟩ := one_lt_card.1 (by omega : 1 < (sl.filter (·.card = 1)).card)
          obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hX).1
          obtain ⟨hYS, hYKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hY).1
          have hdX := hKdS.symm.mono_left hXS; have hdY := hKdS.symm.mono_left hYS
          have hneq : X ∪ K ≠ Y ∪ K := fun h => hXY (by
            have := congrArg (· \ K) h
            simpa [union_sdiff_cancel_right hdX, union_sdiff_cancel_right hdY] using this)
          have hge3 : 3 ≤ ((X ∪ K) ∩ (Y ∪ K)).card :=
            (by omega : 3 ≤ K.card).trans
              (card_le_card (subset_inter subset_union_right subset_union_right))
          exact absurd (ctx.card_inter_quads_le_two hXKF hYKF hneq
            (by rw [card_union_of_disjoint hdX, (mem_filter.1 hX).2, hc])
            (by rw [card_union_of_disjoint hdY, (mem_filter.1 hY).2, hc])) (by omega)
        set N1 := sl.filter (·.card = 1)
        set N2d := sl.filter (fun X => X.card = 2 ∧ d ∈ X)
        have hN2dle3 : N2d.card ≤ 3 := by
          have hsub : N2d ⊆ (S.erase d).image (fun x => ({d, x} : Finset ℕ)) := fun X hX => by
            obtain ⟨hXsl, hXc, hdX⟩ := mem_filter.1 hX
            obtain ⟨x, hx⟩ := card_eq_one.1
              (by rw [card_erase_of_mem hdX, hXc] : (X.erase d).card = 1)
            have hxM : x ∈ X.erase d := hx.symm ▸ mem_singleton_self x
            exact mem_image.2 ⟨x, mem_erase.2 ⟨(mem_erase.1 hxM).1,
              mem_powerset.1 (slice_subset_powerset ctx.F S K hXsl) (mem_erase.1 hxM).2⟩,
              by rw [← hx, insert_erase hdX]⟩
          exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_erase_of_mem hdS, hS]))
        have hSmem : S ∈ sl := ctx.slice_top_mem hKB hSF
        have hSf : f S = 5 := by simp [f, hS, hc, hdS]
        set Neg := sl.filter (fun X => f X < 0)
        set Pos := sl.filter (fun X => 0 ≤ f X)
        have hsplit : ∑ X ∈ sl, f X = ∑ X ∈ Pos, f X + ∑ X ∈ Neg, f X := by
          have : Neg = sl.filter (fun X => ¬ 0 ≤ f X) := by ext X; simp [Neg]
          rw [this, sum_filter_add_sum_filter_not]
        have hNegEq : Neg = N1 ∪ N2d := by
          ext X; simp only [Neg, N1, N2d, mem_filter, mem_union]
          constructor
          · rintro ⟨hX, hf⟩
            have hpos : 1 ≤ X.card := card_pos.2 (nonempty_iff_ne_empty.2 fun h => h0nsl (h ▸ hX))
            simp only [f, hc] at hf
            by_cases h1 : X.card = 1
            · exact Or.inl ⟨hX, h1⟩
            · right; refine ⟨hX, ?_, ?_⟩
              · split_ifs at hf <;> omega
              · by_contra hnd; simp only [hnd, ↓reduceIte] at hf; omega
          · rintro (⟨hX, h1⟩ | ⟨hX, h2, hdX⟩)
            · exact ⟨hX, by simp only [f, hc, h1]; split_ifs <;> omega⟩
            · exact ⟨hX, by simp [f, hc, h2, hdX]⟩
        have hd12 : Disjoint N1 N2d := disjoint_left.2 fun X h1 h2 => by
          have := (mem_filter.1 h1).2; have := (mem_filter.1 h2).2.1; omega
        have hNegGe : -4 * (N1.card : ℤ) - (N2d.card : ℤ) ≤ ∑ X ∈ Neg, f X := by
          rw [hNegEq, sum_union hd12]
          have h1 : -4 * (N1.card : ℤ) ≤ ∑ X ∈ N1, f X := by
            calc
              -4 * (N1.card : ℤ) = ∑ _X ∈ N1, (-4 : ℤ) := by rw [sum_const, nsmul_eq_mul]; ring
              _ ≤ ∑ X ∈ N1, f X := sum_le_sum fun X hX => by
                simp only [f, hc, (mem_filter.1 hX).2]; split_ifs <;> omega
          have h2 : -(N2d.card : ℤ) = ∑ X ∈ N2d, f X := by
            rw [sum_congr rfl fun X hX => show f X = -1 by
              have := (mem_filter.1 hX).2; simp [f, hc, this.1, this.2],
              sum_const, nsmul_eq_mul]; ring
          linarith
        have hPos_ge : ∀ T ⊆ Pos, ∑ X ∈ T, f X ≤ ∑ X ∈ Pos, f X := fun T hT => by
          rw [← union_sdiff_of_subset hT, sum_union disjoint_sdiff]
          have : 0 ≤ ∑ X ∈ Pos \ T, f X :=
            sum_nonneg fun X hX => (mem_filter.1 (mem_sdiff.1 hX).1).2
          linarith
        change 0 ≤ 2 * ∑ X ∈ sl, f X
        by_cases h2ge : 2 ≤ N2d.card
        · obtain ⟨X, hX, Y, hY, hXY⟩ := one_lt_card.1 (by omega : 1 < N2d.card)
          obtain ⟨hXsl, hXc, hdX⟩ := mem_filter.1 hX
          obtain ⟨hYsl, hYc, hdY⟩ := mem_filter.1 hY
          have hXY3 : (X ∪ Y).card = 3 := by
            have hi1 : (X ∩ Y).card = 1 := by
              have hpos : 1 ≤ (X ∩ Y).card := card_pos.2 ⟨d, mem_inter.2 ⟨hdX, hdY⟩⟩
              have hle : (X ∩ Y).card ≤ 1 := by
                by_contra hgt
                have hEq : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left (by omega)
                exact hXY (eq_of_subset_of_card_le (hEq ▸ inter_subset_right) (by omega))
              omega
            have := card_union_add_card_inter X Y; omega
          have hXYP : X ∪ Y ∈ Pos := mem_filter.2
            ⟨slice_unionClosed ctx.closed S K X hXsl Y hYsl,
              by simp [f, hc, hXY3, mem_union_left Y hdX]⟩
          have hXYf : f (X ∪ Y) = 2 := by simp [f, hc, hXY3, mem_union_left Y hdX]
          have hneS : S ≠ X ∪ Y := fun h => by rw [h, hXY3] at hS; omega
          have hPos7 : 7 ≤ ∑ Z ∈ Pos, f Z := by
            have hle := hPos_ge {S, X ∪ Y} (fun Z hZ => by
              simp only [mem_insert, mem_singleton] at hZ
              rcases hZ with rfl | rfl; exact mem_filter.2 ⟨hSmem, by omega⟩; exact hXYP)
            rw [sum_pair hneS] at hle; linarith
          linarith
        · have hPos5 : 5 ≤ ∑ Z ∈ Pos, f Z := by
            have hle := hPos_ge {S} (singleton_subset_iff.2 (mem_filter.2 ⟨hSmem, by omega⟩))
            rw [sum_singleton] at hle; linarith
          have hN2d1 : N2d.card ≤ 1 := by omega
          linarith
      · rw [hshare hKsub, hc, show (9 : ℤ) - ((4 : ℕ) : ℤ) = 5 by norm_num]
        linarith [l37_k4 hBlt hBne hBuc h7K h15K]
      · rw [hshare hKsub, hc, show (9 : ℤ) - ((5 : ℕ) : ℤ) = 4 by norm_num]
        linarith [l37_k5 hBlt hBne hBuc h7K h15K]
      · rw [hshare hKsub, hc, show (9 : ℤ) - ((6 : ℕ) : ℤ) = 3 by norm_num]
        linarith [l37_k6 hBlt hBne hBuc h7K h15K]
    · rw [hshare hKsub, hc7, show (9 : ℤ) - ((7 : ℕ) : ℤ) = 2 by norm_num]
      linarith [l37_k7 hBlt hBne hBuc h7K h15K]
  have hTop : 14 ≤ ctx.sliceShare S w (ground ctx.F \ S) :=
    (hk_ge (ground ctx.F \ S) (ctx.top_mem_bases S)).2 hUScard
  have hRest : ∀ K ∈ ctx.F.image (· \ S), K ≠ ∅ → K ≠ ground ctx.F \ S →
      K ∉ (∅ : Finset (Finset ℕ)) → 0 ≤ ctx.sliceShare S w K := fun K hKB hne0 hneT _ => by
    have hKsub := ctx.base_subset_sdiff hKB
    exact (hk_ge K hKB).1 (fun h => hne0 (card_eq_zero.1 h))
      (fun h => hneT (eq_of_subset_of_card_le hKsub (by omega)))
  have hsum := ctx.sum_bases_ge_of_partition hSU (by omega) w ∅ (cBad := 0) (by simp) hk0 hTop
    (by simp) hRest
  exact ctx.absurd_of_sliceShare_sum_nonneg hSU hwt_pos (by simp at hsum; omega)

/-! ### 4. Lemma 3.8: No disjoint 3-element set and 4-element set -/

/-- Helper for Lemma 3.8 `k = 4`: slice share on `S = A₁ ∪ A₂` (sizes 3, 4) is at least `+16`. -/
private theorem lemma38_k4_ge (ctx : BM11Ctx) {A₁ A₂ S K : Finset ℕ}
    (hc₁ : A₁.card = 3) (hc₂ : A₂.card = 4) (hdisj : Disjoint A₁ A₂) (hS : S = A₁ ∪ A₂)
    (hSc : S.card = 7) (hA₁ : A₁ ∈ ctx.F) (hA₂ : A₂ ∈ ctx.F) (hSF : S ∈ ctx.F)
    (hKB : K ∈ ctx.F.image (· \ S)) :
    8 ≤ ∑ X ∈ slice ctx.F S K, (2 * (X.card : ℤ) - 5) := by
  set sl := slice ctx.F S K
  have hA1S : A₁ ⊆ S := hS ▸ subset_union_left
  have hA2S : A₂ ⊆ S := hS ▸ subset_union_right
  have hslSub : sl ⊆ S.powerset := slice_subset_powerset ctx.F S K
  have hslUC : UnionClosed sl := slice_unionClosed ctx.closed S K
  have hcl1 : ∀ X ∈ sl, X ∪ A₁ ∈ sl := fun _ hX => slice_closed_with ctx.closed hA₁ hA1S hX
  have hcl2 : ∀ X ∈ sl, X ∪ A₂ ∈ sl := fun _ hX => slice_closed_with ctx.closed hA₂ hA2S hX
  set C0 : Finset (Finset ℕ) := {∅, A₁, A₂, S}
  have h0n1 : (∅ : Finset ℕ) ≠ A₁ := fun h => by rw [← h] at hc₁; simp at hc₁
  have h0n2 : (∅ : Finset ℕ) ≠ A₂ := fun h => by rw [← h] at hc₂; simp at hc₂
  have h0nS : (∅ : Finset ℕ) ≠ S := fun h => by rw [← h] at hSc; simp at hSc
  have h1n2 : A₁ ≠ A₂ := fun h => by rw [h, hc₂] at hc₁; omega
  have h1nS : A₁ ≠ S := fun h => by rw [h, hSc] at hc₁; omega
  have h2nS : A₂ ≠ S := fun h => by rw [h, hSc] at hc₂; omega
  have hSmem : S ∈ sl := ctx.slice_top_mem hKB hSF
  have hsplit : ∑ X ∈ sl, (2 * (X.card : ℤ) - 5) =
      ∑ X ∈ sl ∩ C0, (2 * (X.card : ℤ) - 5) + ∑ X ∈ sl \ C0, (2 * (X.card : ℤ) - 5) := by
    have hd : Disjoint (sl ∩ C0) (sl \ C0) :=
      disjoint_left.2 fun X h1 h2 => (mem_sdiff.1 h2).2 (mem_inter.1 h1).2
    have hU : (sl ∩ C0) ∪ (sl \ C0) = sl := by
      ext t; simp only [mem_union, mem_inter, mem_sdiff]
      by_cases ht : t ∈ C0 <;> simp [ht]
    rw [← sum_union hd, hU]
  have hCore8 : 8 ≤ ∑ X ∈ sl ∩ C0, (2 * (X.card : ℤ) - 5) := by
    by_cases h0 : ∅ ∈ sl
    · have hEq : sl ∩ C0 = C0 := inter_eq_right.2 fun X hX => by
        simp only [C0, mem_insert, mem_singleton] at hX
        rcases hX with rfl | rfl | rfl | rfl
        · exact h0
        · simpa using hcl1 ∅ h0
        · simpa using hcl2 ∅ h0
        · exact hSmem
      rw [hEq, sum_insert (by simp [h0n1, h0n2, h0nS]), sum_insert (by simp [h1n2, h1nS]),
        sum_insert (by simp [h2nS]), sum_singleton]
      simp [hc₁, hc₂, hSc]
    · have hSm : S ∈ sl ∩ C0 := mem_inter.2 ⟨hSmem, by simp [C0]⟩
      rw [← insert_erase hSm, sum_insert (notMem_erase _ _)]
      have hrest : 0 ≤ ∑ X ∈ (sl ∩ C0).erase S, (2 * (X.card : ℤ) - 5) :=
        sum_nonneg fun X hX => by
          have h1 := mem_inter.1 (mem_of_mem_erase hX)
          have hC := h1.2; simp only [C0, mem_insert, mem_singleton] at hC
          rcases hC with rfl | rfl | rfl | rfl
          · exact absurd h1.1 h0
          · simp [hc₁]
          · simp [hc₂]
          · simp [hSc]
      rw [hSc]; norm_num at *; linarith
  set sl' := sl \ C0
  let q := fun i => (sl'.filter (·.card = i)).card
  have hRestSum : ∑ X ∈ sl', (2 * (X.card : ℤ) - 5) =
      -3 * (q 1 : ℤ) - (q 2 : ℤ) + (q 3 : ℤ) + 3 * (q 4 : ℤ) + 5 * (q 5 : ℤ) + 7 * (q 6 : ℤ) := by
    have hlt : ∀ X ∈ sl', X.card ∈ range 8 := fun X hX => mem_range.2
      (by have := card_le_card (mem_powerset.1 (hslSub (mem_sdiff.1 hX).1)); omega)
    rw [← sum_fiberwise_of_maps_to hlt]
    have hfib : ∀ i ∈ range 8, ∑ X ∈ sl'.filter (·.card = i), (2 * (X.card : ℤ) - 5) =
        ((sl'.filter (·.card = i)).card : ℤ) * (2 * (i : ℤ) - 5) := fun i _ => by
      rw [sum_congr rfl fun X hX => by rw [(mem_filter.1 hX).2], sum_const, nsmul_eq_mul]
    rw [sum_congr rfl hfib]; simp only [sum_range_succ, sum_range_zero, zero_add]
    have hq0 : q 0 = 0 := card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun X hX => by
      have h0 := card_eq_zero.1 (mem_filter.1 hX).2
      exact (mem_sdiff.1 (mem_filter.1 hX).1).2 (h0 ▸ by simp [C0]))
    have hq7 : q 7 = 0 := card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun X hX => by
      have h7 := eq_of_subset_of_card_le
        (mem_powerset.1 (hslSub (mem_sdiff.1 (mem_filter.1 hX).1).1))
        (by rw [(mem_filter.1 hX).2, hSc])
      exact (mem_sdiff.1 (mem_filter.1 hX).1).2 (h7 ▸ by simp [C0]))
    change _ = -3 * (q 1 : ℤ) - (q 2 : ℤ) + (q 3 : ℤ) + 3 * (q 4 : ℤ) + 5 * (q 5 : ℤ) +
      7 * (q 6 : ℤ)
    dsimp only [q] at hq0 hq7 ⊢; rw [hq0, hq7]; push_cast; ring
  have hmem_sl' : ∀ {X}, X ∈ sl → X.card ≠ 0 → X ≠ A₁ → X ≠ A₂ → X.card ≠ 7 → X ∈ sl' :=
    fun hX h0 h1 h2 h7 => mem_sdiff.2 ⟨hX, fun hC => by
      simp only [C0, mem_insert, mem_singleton] at hC
      rcases hC with rfl | rfl | rfl | rfl
      · exact h0 rfl
      · exact h1 rfl
      · exact h2 rfl
      · exact h7 hSc⟩
  set Q1 := (sl'.filter (·.card = 1)).filter (fun X => X ⊆ A₂)
  set R1 := (sl'.filter (·.card = 1)).filter (fun X => ¬ X ⊆ A₂)
  have h1sum : Q1.card + R1.card = q 1 := card_filter_add_not _ _
  have hQ1_le : Q1.card ≤ q 4 := by
    have hsub : Q1.image (· ∪ A₁) ⊆ sl'.filter (·.card = 4) := fun Y hY => by
      obtain ⟨X, hX, rfl⟩ := mem_image.1 hY
      obtain ⟨hX1, hX2⟩ := mem_filter.1 hX
      obtain ⟨hXsl', hXc⟩ := mem_filter.1 hX1
      have h4 : (X ∪ A₁).card = 4 := by
        rw [card_union_of_disjoint (hdisj.symm.mono_left hX2), hXc, hc₁]
      refine mem_filter.2 ⟨hmem_sl' (hcl1 X (mem_sdiff.1 hXsl').1) (by omega)
        (fun h => by rw [h, hc₁] at h4; omega) (fun h => by
          have : A₁ ⊆ A₂ := h ▸ subset_union_right
          have h0 : A₁ ⊆ A₁ ∩ A₂ := subset_inter subset_rfl this
          rw [disjoint_iff_inter_eq_empty.1 hdisj] at h0; rw [subset_empty.1 h0] at hc₁
          simp at hc₁) (by omega), h4⟩
    have hinj : Set.InjOn (· ∪ A₁) Q1 := fun X hX Y hY hXY => by
      have hdX := hdisj.symm.mono_left (mem_filter.1 hX).2
      have hdY := hdisj.symm.mono_left (mem_filter.1 hY).2
      have := congrArg (· \ A₁) hXY
      simpa [union_sdiff_cancel_right hdX, union_sdiff_cancel_right hdY] using this
    exact (card_image_of_injOn hinj).symm ▸ card_le_card hsub
  set Q2 := (sl'.filter (·.card = 2)).filter (fun X => (X ∩ A₁).card = 0)
  set R2 := (sl'.filter (·.card = 2)).filter (fun X => (X ∩ A₁).card = 1)
  set S2 := (sl'.filter (·.card = 2)).filter (fun X => (X ∩ A₁).card = 2)
  have h2sum : Q2.card + R2.card + S2.card = q 2 := by
    have hU : sl'.filter (·.card = 2) = Q2 ∪ (R2 ∪ S2) := by
      ext X; simp only [Q2, R2, S2, mem_union, mem_filter]
      constructor
      · intro hX
        have hle2 : (X ∩ A₁).card ≤ 2 := (card_le_card inter_subset_left).trans hX.2.le
        rcases (show (X ∩ A₁).card = 0 ∨ (X ∩ A₁).card = 1 ∨ (X ∩ A₁).card = 2 by omega) with
          h | h | h
        · exact Or.inl ⟨hX, h⟩
        · exact Or.inr (Or.inl ⟨hX, h⟩)
        · exact Or.inr (Or.inr ⟨hX, h⟩)
      · rintro (⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩) <;> exact hX
    have hd1 : Disjoint Q2 (R2 ∪ S2) := disjoint_left.2 fun X h1 h2 => by
      simp only [Q2, R2, S2, mem_filter, mem_union] at h1 h2; omega
    have hd2 : Disjoint R2 S2 := disjoint_left.2 fun X h1 h2 => by
      simp only [R2, S2, mem_filter] at h1 h2; omega
    dsimp only [q]; rw [hU, card_union_of_disjoint hd1, card_union_of_disjoint hd2]; omega
  have hS2_le : S2.card ≤ q 6 := by
    have hsub : S2.image (· ∪ A₂) ⊆ sl'.filter (·.card = 6) := fun Y hY => by
      obtain ⟨X, hX, rfl⟩ := mem_image.1 hY
      obtain ⟨hX2, hI2⟩ := mem_filter.1 hX
      obtain ⟨hXsl', hXc⟩ := mem_filter.1 hX2
      have hX1 : X ⊆ A₁ := (eq_of_subset_of_card_le (inter_subset_left (s₁ := X) (s₂ := A₁))
        (by omega)) ▸ inter_subset_right
      have h6 : (X ∪ A₂).card = 6 := by
        rw [card_union_of_disjoint (hdisj.mono_left hX1), hXc, hc₂]
      exact mem_filter.2 ⟨hmem_sl' (hcl2 X (mem_sdiff.1 hXsl').1) (by omega)
        (fun h => by rw [h, hc₁] at h6; omega) (fun h => by rw [h, hc₂] at h6; omega)
        (by omega), h6⟩
    have hinj : Set.InjOn (· ∪ A₂) S2 := fun X hX Y hY hXY => by
      have hXc := (mem_filter.1 (mem_filter.1 hX).1).2; have hXI := (mem_filter.1 hX).2
      have hYc := (mem_filter.1 (mem_filter.1 hY).1).2; have hYI := (mem_filter.1 hY).2
      have hX1 : X ⊆ A₁ := (eq_of_subset_of_card_le (inter_subset_left (s₁ := X) (s₂ := A₁))
        (by omega)) ▸ inter_subset_right
      have hY1 : Y ⊆ A₁ := (eq_of_subset_of_card_le (inter_subset_left (s₁ := Y) (s₂ := A₁))
        (by omega)) ▸ inter_subset_right
      have := congrArg (· \ A₂) hXY
      simpa [union_sdiff_cancel_right (hdisj.mono_left hX1),
        union_sdiff_cancel_right (hdisj.mono_left hY1)] using this
    exact (card_image_of_injOn hinj).symm ▸ card_le_card hsub
  set P5_1 := (sl'.filter (·.card = 5)).filter (fun Y => A₁ ⊆ Y)
  set P5_2 := (sl'.filter (·.card = 5)).filter (fun Y => A₂ ⊆ Y)
  have hP5sum : P5_1.card + P5_2.card ≤ q 5 := by
    have hd : Disjoint P5_1 P5_2 := disjoint_left.2 fun Y h1 h2 => by
      have hSsub : S ⊆ Y := hS ▸ union_subset (mem_filter.1 h1).2 (mem_filter.1 h2).2
      have := card_le_card hSsub; have := (mem_filter.1 (mem_filter.1 h1).1).2; omega
    rw [← card_union_of_disjoint hd]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hQ2_le : Q2.card ≤ P5_1.card := by
    have hsub : Q2.image (· ∪ A₁) ⊆ P5_1 := fun Y hY => by
      obtain ⟨X, hX, rfl⟩ := mem_image.1 hY
      obtain ⟨hX2, hI0⟩ := mem_filter.1 hX
      obtain ⟨hXsl', hXc⟩ := mem_filter.1 hX2
      have hXsub2 : X ⊆ A₂ := fun t ht => (mem_union.1
        (hS ▸ mem_powerset.1 (hslSub (mem_sdiff.1 hXsl').1) ht)).resolve_left fun ht1 =>
          notMem_empty t ((card_eq_zero.1 hI0) ▸ mem_inter.2 ⟨ht, ht1⟩)
      have h5 : (X ∪ A₁).card = 5 := by
        rw [card_union_of_disjoint (hdisj.symm.mono_left hXsub2), hXc, hc₁]
      exact mem_filter.2 ⟨mem_filter.2 ⟨hmem_sl' (hcl1 X (mem_sdiff.1 hXsl').1) (by omega)
        (fun h => by rw [h, hc₁] at h5; omega) (fun h => by rw [h, hc₂] at h5; omega)
        (by omega), h5⟩, subset_union_right⟩
    have hinj : Set.InjOn (· ∪ A₁) Q2 := fun X hX Y hY hXY => by
      have hX2 : X ⊆ A₂ := fun t ht => (mem_union.1 (hS ▸ mem_powerset.1
        (hslSub (mem_sdiff.1 (mem_filter.1 (mem_filter.1 hX).1).1).1) ht)).resolve_left
        fun ht1 => notMem_empty t ((card_eq_zero.1 (mem_filter.1 hX).2) ▸ mem_inter.2 ⟨ht, ht1⟩)
      have hY2 : Y ⊆ A₂ := fun t ht => (mem_union.1 (hS ▸ mem_powerset.1
        (hslSub (mem_sdiff.1 (mem_filter.1 (mem_filter.1 hY).1).1).1) ht)).resolve_left
        fun ht1 => notMem_empty t ((card_eq_zero.1 (mem_filter.1 hY).2) ▸ mem_inter.2 ⟨ht, ht1⟩)
      have := congrArg (· \ A₁) hXY
      simpa [union_sdiff_cancel_right (hdisj.symm.mono_left hX2),
        union_sdiff_cancel_right (hdisj.symm.mono_left hY2)] using this
    exact (card_image_of_injOn hinj).symm ▸ card_le_card hsub
  have hMain : 3 * R1.card + R2.card ≤ q 3 + 5 * P5_2.card := by
    let r1x : ℕ → ℕ := fun x => if ({x} : Finset ℕ) ∈ sl then 1 else 0
    let Yx : ℕ → Finset ℕ := fun x => A₂.filter (fun y => ({x, y} : Finset ℕ) ∈ sl)
    let p3x : ℕ → ℕ := fun x =>
      ((sl'.filter (·.card = 3)).filter (fun X => X ∩ A₁ = {x})).card
    let p5x : ℕ → ℕ := fun x => if insert x A₂ ∈ P5_2 then 1 else 0
    have hR1_eq : R1.card = ∑ x ∈ A₁, r1x x := by
      have hbij : R1 = (A₁.filter (fun x => ({x} : Finset ℕ) ∈ sl)).image
          (fun x => ({x} : Finset ℕ)) := by
        ext X; simp only [R1, mem_filter, mem_image]
        constructor
        · rintro ⟨⟨hXsl', hXc⟩, hXn2⟩
          obtain ⟨x, rfl⟩ := card_eq_one.1 hXc
          have hxS : x ∈ A₁ ∪ A₂ := hS ▸ mem_powerset.1 (hslSub (mem_sdiff.1 hXsl').1) (by simp)
          have hx1 : x ∈ A₁ := (mem_union.1 hxS).resolve_right fun hx2 =>
            hXn2 (singleton_subset_iff.2 hx2)
          exact ⟨x, ⟨hx1, (mem_sdiff.1 hXsl').1⟩, rfl⟩
        · rintro ⟨x, ⟨hx1, hxB⟩, rfl⟩
          exact ⟨⟨hmem_sl' hxB (by simp) (fun h => by rw [← h] at hc₁; simp at hc₁)
            (fun h => by rw [← h] at hc₂; simp at hc₂) (by simp), card_singleton x⟩,
            fun h => disjoint_left.1 hdisj hx1 (h (mem_singleton_self x))⟩
      rw [hbij, card_image_of_injective _ singleton_injective, card_filter]
    have hR2_eq : R2.card = ∑ x ∈ A₁, (Yx x).card := by
      have hmaps : ∀ X ∈ R2, ∃ x ∈ A₁, X ∩ A₁ = {x} := fun X hX => by
        obtain ⟨x, hx⟩ := card_eq_one.1 (mem_filter.1 hX).2
        exact ⟨x, (mem_inter.1 (hx.symm ▸ mem_singleton_self x)).2, hx⟩
      have hU : R2 = A₁.biUnion (fun x => (Yx x).image (fun y => ({x, y} : Finset ℕ))) := by
        ext X; simp only [mem_biUnion, mem_image, Yx, mem_filter]
        constructor
        · intro hX
          obtain ⟨x, hx1, hxEq⟩ := hmaps X hX
          have hXsl' := (mem_filter.1 (mem_filter.1 hX).1).1
          have hXc := (mem_filter.1 (mem_filter.1 hX).1).2
          have hxX : x ∈ X := (mem_inter.1 (hxEq.symm ▸ mem_singleton_self x)).1
          obtain ⟨y, hyEq⟩ := card_eq_one.1
            (by rw [card_erase_of_mem hxX, hXc] : (X.erase x).card = 1)
          have hyM : y ∈ X.erase x := hyEq.symm ▸ mem_singleton_self y
          have hy2 : y ∈ A₂ := (mem_union.1 (hS ▸ mem_powerset.1
            (hslSub (mem_sdiff.1 hXsl').1) (mem_erase.1 hyM).2)).resolve_left fun hy1 =>
              (mem_erase.1 hyM).1 (mem_singleton.1 (hxEq ▸ mem_inter.2 ⟨(mem_erase.1 hyM).2, hy1⟩))
          have hXeq : X = {x, y} := by rw [← insert_erase hxX, hyEq]
          exact ⟨x, hx1, y, ⟨hy2, hXeq ▸ (mem_sdiff.1 hXsl').1⟩, hXeq.symm⟩
        · rintro ⟨x, hx1, y, ⟨hy2, hxyB⟩, rfl⟩
          have hxy : x ≠ y := fun h => disjoint_left.1 hdisj hx1 (h ▸ hy2)
          have hI1 : ({x, y} : Finset ℕ) ∩ A₁ = {x} := by
            ext t; simp only [mem_inter, mem_insert, mem_singleton]
            exact ⟨fun ⟨h, ht1⟩ => h.resolve_right fun hty =>
              disjoint_right.1 hdisj hy2 (hty ▸ ht1), fun h => ⟨Or.inl h, h ▸ hx1⟩⟩
          exact mem_filter.2 ⟨mem_filter.2 ⟨hmem_sl' hxyB (by simp)
            (fun h => by rw [← h, card_pair hxy] at hc₁; omega)
            (fun h => by rw [← h, card_pair hxy] at hc₂; omega)
            (by rw [card_pair hxy]; omega), card_pair hxy⟩, by rw [hI1, card_singleton]⟩
      rw [hU, card_biUnion]
      · refine sum_congr rfl fun x hx1 => card_image_of_injOn fun y1 hy1 y2 hy2 heq => ?_
        have hy1m : y1 ∈ ({x, y2} : Finset ℕ) := heq ▸ (by simp : y1 ∈ ({x, y1} : Finset ℕ))
        exact mem_singleton.1 ((mem_insert.1 hy1m).resolve_left (fun h =>
          disjoint_left.1 hdisj hx1 (h ▸ (mem_filter.1 hy1).1)))
      · intro x1 hx1 x2 hx2 h12
        rw [Function.onFun, disjoint_left]
        intro X hX1 hX2
        obtain ⟨y1, hy1, rfl⟩ := mem_image.1 hX1; obtain ⟨y2, hy2, heq⟩ := mem_image.1 hX2
        have hx1m : x1 ∈ ({x2, y2} : Finset ℕ) := heq ▸ (by simp : x1 ∈ ({x1, y1} : Finset ℕ))
        rcases mem_insert.1 hx1m with h | h
        · exact h12 h
        · exact disjoint_left.1 hdisj hx1 ((mem_singleton.1 h) ▸ (mem_filter.1 hy2).1)
    have hP3_ge : ∑ x ∈ A₁, p3x x ≤ q 3 := by
      have hdisjP : (A₁ : Set ℕ).PairwiseDisjoint
          (fun x => (sl'.filter (·.card = 3)).filter (fun X => X ∩ A₁ = {x})) := by
        intro x1 _ x2 _ h12; rw [Function.onFun, disjoint_left]
        intro X h1 h2
        have heq : ({x1} : Finset ℕ) = {x2} := (mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2
        exact h12 (singleton_injective heq)
      rw [← card_biUnion hdisjP]
      exact card_le_card (biUnion_subset.2 fun _ _ => filter_subset _ _)
    have hP5_ge : ∑ x ∈ A₁, p5x x ≤ P5_2.card := by
      have hsub : (A₁.filter (fun x => insert x A₂ ∈ P5_2)).image (fun x => insert x A₂) ⊆ P5_2 :=
        fun Y hY => by obtain ⟨x, hx, rfl⟩ := mem_image.1 hY; exact (mem_filter.1 hx).2
      have hinj : Set.InjOn (fun x => insert x A₂) (A₁.filter (fun x => insert x A₂ ∈ P5_2)) := by
        intro x hx y _ hxy
        dsimp only at hxy
        have hxm : x ∈ insert y A₂ := hxy ▸ mem_insert_self x A₂
        exact (mem_insert.1 hxm).resolve_right (disjoint_left.1 hdisj (mem_filter.1 hx).1)
      rw [← card_filter]
      exact (card_image_of_injOn hinj).symm ▸ card_le_card hsub
    have hpt : ∀ x ∈ A₁, 3 * r1x x + (Yx x).card ≤ p3x x + 5 * p5x x := fun x hx1 => by
      have hYx_le4 : (Yx x).card ≤ 4 := (card_le_card (filter_subset _ _)).trans hc₂.le
      have hp3_ge_c2 : (Yx x).card.choose 2 ≤ p3x x := by
        have hsub : ((Yx x).powersetCard 2).image (insert x ·) ⊆
            (sl'.filter (·.card = 3)).filter (fun X => X ∩ A₁ = {x}) := fun X hX => by
          obtain ⟨T, hT, rfl⟩ := mem_image.1 hX; obtain ⟨hTY, hTc⟩ := mem_powersetCard.1 hT
          obtain ⟨y1, y2, hy12, rfl⟩ := card_eq_two.1 hTc
          have h1 := mem_filter.1 (hTY (by simp : y1 ∈ ({y1, y2} : Finset ℕ)))
          have h2 := mem_filter.1 (hTY (by simp : y2 ∈ ({y1, y2} : Finset ℕ)))
          have hU : ({x, y1} : Finset ℕ) ∪ {x, y2} = insert x {y1, y2} := by
            ext t; simp only [mem_union, mem_insert, mem_singleton]
            exact ⟨fun h => by rcases h with (rfl | rfl) | (rfl | rfl) <;> simp,
              fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
          have hmem : insert x {y1, y2} ∈ sl := hU ▸ hslUC _ h1.2 _ h2.2
          have hxny : x ∉ ({y1, y2} : Finset ℕ) := fun h => by
            simp only [mem_insert, mem_singleton] at h
            rcases h with rfl | rfl
            · exact disjoint_left.1 hdisj hx1 h1.1
            · exact disjoint_left.1 hdisj hx1 h2.1
          have hc3 : (insert x ({y1, y2} : Finset ℕ)).card = 3 := by
            rw [card_insert_of_notMem hxny, card_pair hy12]
          have hI1 : insert x ({y1, y2} : Finset ℕ) ∩ A₁ = {x} := by
            ext t; simp only [mem_inter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨(rfl | rfl | rfl), ht1⟩
              · rfl
              · exact absurd ht1 (disjoint_right.1 hdisj h1.1)
              · exact absurd ht1 (disjoint_right.1 hdisj h2.1)
            · rintro rfl; exact ⟨Or.inl rfl, hx1⟩
          exact mem_filter.2 ⟨mem_filter.2 ⟨hmem_sl' hmem (by omega)
            (fun h => by rw [h, inter_self] at hI1; rw [hI1] at hc₁; simp at hc₁)
            (fun h => by rw [h, hc₂] at hc3; omega) (by omega), hc3⟩, hI1⟩
        have hinj : Set.InjOn (insert x ·) ((Yx x).powersetCard 2 : Set (Finset ℕ)) := by
          intro T1 h1 T2 h2 heq
          have hx1' : x ∉ T1 := fun h => by
            have := (mem_powersetCard.1 (mem_coe.1 h1)).1 h; simp only [Yx, mem_filter] at this
            exact disjoint_left.1 hdisj hx1 this.1
          have hx2' : x ∉ T2 := fun h => by
            have := (mem_powersetCard.1 (mem_coe.1 h2)).1 h; simp only [Yx, mem_filter] at this
            exact disjoint_left.1 hdisj hx1 this.1
          have := congrArg (·.erase x) heq
          simpa [erase_insert hx1', erase_insert hx2'] using this
        rw [← card_powersetCard, ← card_image_of_injOn hinj]
        exact card_le_card hsub
      have hp5_of : r1x x = 1 ∨ 0 < (Yx x).card → p5x x = 1 := fun hor => by
        have hmem5 : insert x A₂ ∈ sl := by
          rcases hor with h1 | hpos
          · have hxs : ({x} : Finset ℕ) ∈ sl := by
              by_contra hn; simp [r1x, hn] at h1
            have hU : ({x} : Finset ℕ) ∪ A₂ = insert x A₂ := by rw [singleton_union]
            exact hU ▸ hcl2 _ hxs
          · obtain ⟨y, hy⟩ := card_pos.1 hpos
            have hy' := mem_filter.1 hy
            have hU : ({x, y} : Finset ℕ) ∪ A₂ = insert x A₂ := by
              ext t; simp only [mem_union, mem_insert, mem_singleton]
              constructor
              · rintro ((rfl | rfl) | ht)
                · exact Or.inl rfl
                · exact Or.inr hy'.1
                · exact Or.inr ht
              · rintro (rfl | ht)
                · exact Or.inl (Or.inl rfl)
                · exact Or.inr ht
            exact hU ▸ hcl2 _ hy'.2
        have hc5 : (insert x A₂).card = 5 := by
          rw [card_insert_of_notMem (disjoint_left.1 hdisj hx1), hc₂]
        have hP5 : insert x A₂ ∈ P5_2 := mem_filter.2 ⟨mem_filter.2
          ⟨hmem_sl' hmem5 (by omega) (fun h => by rw [h, hc₁] at hc5; omega)
            (fun h => by rw [h, hc₂] at hc5; omega) (by omega), hc5⟩, subset_insert x A₂⟩
        simp [p5x, hP5]
      have hchoose : ∀ k ≤ 4, k ≤ k.choose 2 + 2 := fun k hk => by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with
          rfl | rfl | rfl | rfl | rfl <;> decide
      have hr1le1 : r1x x ≤ 1 := by simp only [r1x]; split_ifs <;> omega
      by_cases h0 : r1x x = 0 ∧ (Yx x).card = 0
      · omega
      · have hp51 : p5x x = 1 := hp5_of (by omega)
        have := hchoose (Yx x).card hYx_le4; omega
    calc
      3 * R1.card + R2.card = ∑ x ∈ A₁, (3 * r1x x + (Yx x).card) := by
        rw [hR1_eq, hR2_eq, sum_add_distrib, mul_sum]
      _ ≤ ∑ x ∈ A₁, (p3x x + 5 * p5x x) := sum_le_sum hpt
      _ = ∑ x ∈ A₁, p3x x + 5 * ∑ x ∈ A₁, p5x x := by rw [sum_add_distrib, mul_sum]
      _ ≤ q 3 + 5 * P5_2.card := by omega
  linarith

/-- **Bošnjak–Marković Lemma 3.8.** An 11-element counterexample contains no disjoint
3-element set and 4-element set. -/
theorem no_triple_disjoint_quad (ctx : BM11Ctx) {A₁ A₂ : Finset ℕ}
    (hA₁ : A₁ ∈ ctx.F) (hA₂ : A₂ ∈ ctx.F) (hc₁ : A₁.card = 3) (hc₂ : A₂.card = 4)
    (hdisj : Disjoint A₁ A₂) : False := by
  set S := A₁ ∪ A₂
  have hS : S.card = 7 := by rw [card_union_of_disjoint hdisj, hc₁, hc₂]
  have hSF : S ∈ ctx.F := ctx.closed _ hA₁ _ hA₂
  have hSU : S ⊆ ground ctx.F := subset_ground hSF
  have hUScard : (ground ctx.F \ S).card = 4 := by
    rw [card_sdiff, inter_eq_left.2 hSU, ctx.ground_card, hS]
  have hA1S : A₁ ⊆ S := subset_union_left
  have hA2S : A₂ ⊆ S := subset_union_right
  let w : ℕ → ℕ := fun x => if x ∈ S then 2 else 1
  have htotW : ∑ x ∈ ground ctx.F, w x = 18 := by
    rw [← union_sdiff_of_subset hSU, sum_union disjoint_sdiff]
    have h1 : ∑ x ∈ S, w x = 14 := by
      rw [sum_congr rfl fun x hx => show w x = 2 by simp [w, hx], sum_const, smul_eq_mul, hS]
    have h2 : ∑ x ∈ ground ctx.F \ S, w x = 4 := by
      rw [sum_congr rfl fun x hx => show w x = 1 by simp [w, (mem_sdiff.1 hx).2], sum_const,
        smul_eq_mul, hUScard]
    omega
  have hwt_pos : 0 < ∑ x ∈ ground ctx.F, w x := by omega
  have hshareSum : ∀ {K}, K ⊆ ground ctx.F \ S →
      ctx.sliceShare S w K =
        2 * ∑ X ∈ slice ctx.F S K, (2 * (X.card : ℤ) + (K.card : ℤ) - 9) := by
    intro K hK; rw [ctx.sliceShare_eq_sum hSU w hK]
    conv_rhs => rw [mul_sum]
    refine sum_congr rfl fun X hX => ?_
    have hXS := mem_powerset.1 (slice_subset_powerset ctx.F S K hX)
    have hXw : ∑ x ∈ X, (w x : ℤ) = 2 * (X.card : ℤ) := by
      rw [sum_congr rfl fun x hx => show (w x : ℤ) = 2 by simp [w, hXS hx], sum_const,
        nsmul_eq_mul]; ring
    have hKw : ∑ x ∈ K, (w x : ℤ) = (K.card : ℤ) := by
      rw [sum_congr rfl fun x hx => show (w x : ℤ) = 1 by simp [w, (mem_sdiff.1 (hK hx)).2],
        sum_const, nsmul_eq_mul]; ring
    have hUw : ∑ x ∈ ground ctx.F, (w x : ℤ) = 18 := by rw [← Nat.cast_sum, htotW]; rfl
    rw [hXw, hKw, hUw]; ring
  have hshare : ∀ {K}, K ⊆ ground ctx.F \ S →
      let p := fun i => ((slice ctx.F S K).filter (·.card = i)).card
      ctx.sliceShare S w K =
        2 * ((p 0 : ℤ) * ((K.card : ℤ) - 9) + (p 1 : ℤ) * ((K.card : ℤ) - 7) +
          (p 2 : ℤ) * ((K.card : ℤ) - 5) + (p 3 : ℤ) * ((K.card : ℤ) - 3) +
          (p 4 : ℤ) * ((K.card : ℤ) - 1) + (p 5 : ℤ) * ((K.card : ℤ) + 1) +
          (p 6 : ℤ) * ((K.card : ℤ) + 3) + (p 7 : ℤ) * ((K.card : ℤ) + 5)) := by
    intro K hK; dsimp only; rw [hshareSum hK]; congr 1
    have hlt : ∀ X ∈ slice ctx.F S K, X.card ∈ range 8 := fun X hX => mem_range.2
      (by have := card_le_card (mem_powerset.1 (slice_subset_powerset ctx.F S K hX)); omega)
    rw [← sum_fiberwise_of_maps_to hlt]
    have hfib : ∀ i ∈ range 8, ∑ X ∈ (slice ctx.F S K).filter (·.card = i),
        (2 * (X.card : ℤ) + (K.card : ℤ) - 9) =
        (((slice ctx.F S K).filter (·.card = i)).card : ℤ) *
          (2 * (i : ℤ) + (K.card : ℤ) - 9) := fun i _ => by
      rw [sum_congr rfl fun X hX => by rw [(mem_filter.1 hX).2], sum_const, nsmul_eq_mul]
    rw [sum_congr rfl hfib]; simp only [sum_range_succ, sum_range_zero, zero_add]; push_cast; ring
  have hp7_eq : ∀ {K}, K ∈ ctx.F.image (· \ S) →
      ((slice ctx.F S K).filter (·.card = 7)).card = 1 := fun {K} hKB => by
    have hEq : (slice ctx.F S K).filter (·.card = 7) = {S} := by
      ext X; simp only [mem_filter, mem_singleton]
      exact ⟨fun ⟨hX, hXc⟩ => eq_of_subset_of_card_le
        (mem_powerset.1 (slice_subset_powerset ctx.F S K hX)) (by omega),
        fun h => by rw [h]; exact ⟨ctx.slice_top_mem hKB hSF, hS⟩⟩
    rw [hEq, card_singleton]
  have hk0 : -16 ≤ ctx.sliceShare S w ∅ := by
    rw [hshare (empty_subset _)]
    set sl := slice ctx.F S ∅
    have hd0 : Disjoint (∅ : Finset ℕ) S := disjoint_empty_left S
    have h0m : ∅ ∈ sl := (mem_slice_iff_union hd0).2 ⟨empty_subset S, by simpa using ctx.empty_mem⟩
    have hp0 : (sl.filter (·.card = 0)).card = 1 := by
      have : sl.filter (·.card = 0) = {∅} := by
        ext X; simp only [mem_filter, card_eq_zero, mem_singleton]
        exact ⟨And.right, fun h => ⟨h ▸ h0m, h⟩⟩
      rw [this, card_singleton]
    have hp1 : (sl.filter (·.card = 1)).card = 0 := card_eq_zero.2
      (eq_empty_iff_forall_notMem.2 fun X hX => ctx.no_card_one
        (by simpa using ((mem_slice_iff_union hd0).1 (mem_filter.1 hX).1).2) (mem_filter.1 hX).2)
    have hp2 : (sl.filter (·.card = 2)).card = 0 := card_eq_zero.2
      (eq_empty_iff_forall_notMem.2 fun X hX => ctx.no_card_two
        (by simpa using ((mem_slice_iff_union hd0).1 (mem_filter.1 hX).1).2) (mem_filter.1 hX).2)
    have hp3 : (sl.filter (·.card = 3)).card ≤ 1 := by
      have hsub : sl.filter (·.card = 3) ⊆ {A₁} := fun X hX => by
        obtain ⟨hXsl, hXc⟩ := mem_filter.1 hX
        have hXF : X ∈ ctx.F := by simpa using ((mem_slice_iff_union hd0).1 hXsl).2
        rw [mem_singleton]; by_contra hne; exact ctx.no_two_triples hXF hA₁ hne hXc hc₁
      exact (card_le_card hsub).trans (by simp)
    have hp4_le : (sl.filter (·.card = 4)).card ≤ (sl.filter (·.card = 5)).card + 1 := by
      set B4 := (sl.filter (·.card = 4)).erase A₂
      have hB4inter : ∀ X ∈ B4, (X ∩ A₁).card = 2 ∧ (X ∩ A₂).card = 2 := fun X hX => by
        obtain ⟨hne2, hX4⟩ := mem_erase.1 hX
        obtain ⟨hXsl, hXc⟩ := mem_filter.1 hX4
        obtain ⟨hXS, hXF0⟩ := (mem_slice_iff_union hd0).1 hXsl
        have hXF : X ∈ ctx.F := by simpa using hXF0
        have hEqU : X = (X ∩ A₁) ∪ (X ∩ A₂) := by
          ext t; simp only [mem_union, mem_inter]
          exact ⟨fun ht => (mem_union.1 (hXS ht)).elim (fun h => Or.inl ⟨ht, h⟩)
            (fun h => Or.inr ⟨ht, h⟩), fun h => h.elim And.left And.left⟩
        have hcsum : (X ∩ A₁).card + (X ∩ A₂).card = 4 := by
          have hd := hdisj.mono (inter_subset_right (s₁ := X)) (inter_subset_right (s₁ := X))
          rw [← card_union_of_disjoint hd, ← hEqU, hXc]
        have hle2 : (X ∩ A₂).card ≤ 2 := ctx.card_inter_quads_le_two hXF hA₂ hne2 hXc hc₂
        have hle3 : (X ∩ A₁).card ≤ 3 := (card_le_card inter_subset_right).trans hc₁.le
        have hne3 : (X ∩ A₁).card ≠ 3 := fun h3 => by
          have hA1X : A₁ ⊆ X :=
            (eq_of_subset_of_card_le (inter_subset_right (s₁ := X) (s₂ := A₁)) (by omega)) ▸
              inter_subset_left
          exact ctx.no_triple_subset_quad hA₁ hXF hc₁ hXc hA1X
        omega
      have hsub5 : B4.image (· ∪ A₁) ⊆ sl.filter (·.card = 5) := fun Y hY => by
        obtain ⟨X, hX, rfl⟩ := mem_image.1 hY
        have hXsl := (mem_filter.1 (mem_erase.1 hX).2).1
        have hXc := (mem_filter.1 (mem_erase.1 hX).2).2
        have hi := hB4inter X hX
        have h5 : (X ∪ A₁).card = 5 := by have := card_union_add_card_inter X A₁; omega
        exact mem_filter.2 ⟨slice_closed_with ctx.closed hA₁ hA1S hXsl, h5⟩
      have hinj : Set.InjOn (· ∪ A₁) B4 := fun X hX Y hY hXY => by
        by_contra hne
        have hX4 := mem_filter.1 (mem_erase.1 hX).2
        have hY4 := mem_filter.1 (mem_erase.1 hY).2
        have hXF : X ∈ ctx.F := by simpa using ((mem_slice_iff_union hd0).1 hX4.1).2
        have hYF : Y ∈ ctx.F := by simpa using ((mem_slice_iff_union hd0).1 hY4.1).2
        have hXi := hB4inter X hX; have hYi := hB4inter Y hY
        have h2eq : X ∩ A₂ = Y ∩ A₂ := by
          have := congrArg (· ∩ A₂) hXY
          ext t; simp only [mem_inter]
          have ht := Finset.ext_iff.1 this t
          simp only [mem_inter, mem_union] at ht
          exact ⟨fun ⟨h1, h2⟩ => ⟨(ht.1 ⟨Or.inl h1, h2⟩).1.resolve_right
            (disjoint_right.1 hdisj h2), h2⟩,
            fun ⟨h1, h2⟩ => ⟨(ht.2 ⟨Or.inl h1, h2⟩).1.resolve_right
            (disjoint_right.1 hdisj h2), h2⟩⟩
        have h1pos : 1 ≤ ((X ∩ A₁) ∩ (Y ∩ A₁)).card := by
          have := card_union_add_card_inter (X ∩ A₁) (Y ∩ A₁)
          have hle3 : ((X ∩ A₁) ∪ (Y ∩ A₁)).card ≤ 3 :=
            (card_le_card (union_subset inter_subset_right inter_subset_right)).trans hc₁.le
          omega
        have hge3 : 3 ≤ (X ∩ Y).card := by
          have hd : Disjoint (X ∩ A₂) ((X ∩ A₁) ∩ (Y ∩ A₁)) :=
            hdisj.symm.mono inter_subset_right (inter_subset_left.trans inter_subset_right)
          have hsub : (X ∩ A₂) ∪ ((X ∩ A₁) ∩ (Y ∩ A₁)) ⊆ X ∩ Y := union_subset
            (fun t ht => mem_inter.2 ⟨(mem_inter.1 ht).1, (mem_inter.1 (h2eq ▸ ht)).1⟩)
            (fun t ht => mem_inter.2 ⟨(mem_inter.1 (mem_inter.1 ht).1).1,
              (mem_inter.1 (mem_inter.1 ht).2).1⟩)
          have := (card_le_card hsub).trans_eq' (card_union_of_disjoint hd); omega
        exact absurd (ctx.card_inter_quads_le_two hXF hYF hne hX4.2 hY4.2) (by omega)
      have hB4le : B4.card ≤ (sl.filter (·.card = 5)).card :=
        (card_image_of_injOn hinj).symm ▸ card_le_card hsub5
      have := card_erase_le (a := A₂) (s := sl.filter (·.card = 4))
      by_cases hA2m : A₂ ∈ sl.filter (·.card = 4)
      · dsimp only [B4] at hB4le; rw [card_erase_of_mem hA2m] at hB4le
        have := card_pos.2 ⟨A₂, hA2m⟩; omega
      · dsimp only [B4] at hB4le; rw [erase_eq_of_notMem hA2m] at hB4le; omega
    have hp7 : (sl.filter (·.card = 7)).card = 1 := hp7_eq (ctx.empty_mem_bases S)
    dsimp only; change -16 ≤ 2 * _
    rw [card_empty, Nat.cast_zero, hp0, hp1, hp2, hp7]; omega
  have hk_ge : ∀ K ∈ ctx.F.image (· \ S),
      (K.card ≠ 0 → K.card ≠ 4 → 0 ≤ ctx.sliceShare S w K) ∧
      (K.card = 4 → 16 ≤ ctx.sliceShare S w K) := by
    intro K hKB
    have hKsub := ctx.base_subset_sdiff hKB
    have hKdS : Disjoint K S := disjoint_sdiff.symm.mono_left hKsub
    have hKle4 : K.card ≤ 4 := (card_le_card hKsub).trans hUScard.le
    set sl := slice ctx.F S K
    let p := fun i => (sl.filter (·.card = i)).card
    have hslSub : sl ⊆ S.powerset := slice_subset_powerset ctx.F S K
    have hslUC : UnionClosed sl := slice_unionClosed ctx.closed S K
    have hp7 : p 7 = 1 := hp7_eq hKB
    have hsh : ctx.sliceShare S w K =
        2 * ((p 0 : ℤ) * ((K.card : ℤ) - 9) + (p 1 : ℤ) * ((K.card : ℤ) - 7) +
          (p 2 : ℤ) * ((K.card : ℤ) - 5) + (p 3 : ℤ) * ((K.card : ℤ) - 3) +
          (p 4 : ℤ) * ((K.card : ℤ) - 1) + (p 5 : ℤ) * ((K.card : ℤ) + 1) +
          (p 6 : ℤ) * ((K.card : ℤ) + 3) + (p 7 : ℤ) * ((K.card : ℤ) + 5)) := hshare hKsub
    refine ⟨fun hne0 hne4 => ?_, fun hc4 => ?_⟩
    · rcases (show K.card = 1 ∨ K.card = 2 ∨ K.card = 3 by omega) with hc | hc | hc
      · rw [hsh, hc, hp7]
        have hp0 : p 0 = 0 := card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun X hX => by
          obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hX).1
          exact ctx.no_card_one hXKF
            (by rw [card_union_of_disjoint (hKdS.symm.mono_left hXS), (mem_filter.1 hX).2, hc]))
        have hp1 : p 1 = 0 := card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun X hX => by
          obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hX).1
          exact ctx.no_card_two hXKF
            (by rw [card_union_of_disjoint (hKdS.symm.mono_left hXS), (mem_filter.1 hX).2, hc]))
        have hp2 : p 2 = 0 := card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun X hX => by
          obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hX).1
          obtain ⟨k0, hk0⟩ := card_pos.1 (by omega : 0 < K.card)
          exact ctx.no_two_triples hXKF hA₁
            (fun h => disjoint_left.1 hKdS hk0 (hA1S (h ▸ mem_union_right X hk0)))
            (by rw [card_union_of_disjoint (hKdS.symm.mono_left hXS), (mem_filter.1 hX).2, hc]) hc₁)
        set Q3 := (sl.filter (·.card = 3)).filter (fun X => (X ∩ A₁).card = 2)
        set R3 := (sl.filter (·.card = 3)).filter (fun X => (X ∩ A₁).card = 1)
        have h3eq : sl.filter (·.card = 3) = Q3 ∪ R3 := by
          ext X; simp only [Q3, R3, mem_union, mem_filter]
          constructor
          · intro hX
            obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 hX.1
            have hXK4 : (X ∪ K).card = 4 := by
              rw [card_union_of_disjoint (hKdS.symm.mono_left hXS), hX.2, hc]
            have hEqU : X = (X ∩ A₁) ∪ (X ∩ A₂) := by
              ext t; simp only [mem_union, mem_inter]
              exact ⟨fun ht => (mem_union.1 (hXS ht)).elim (fun h => Or.inl ⟨ht, h⟩)
                (fun h => Or.inr ⟨ht, h⟩), fun h => h.elim And.left And.left⟩
            have hcsum : (X ∩ A₁).card + (X ∩ A₂).card = 3 := by
              have hd := hdisj.mono (inter_subset_right (s₁ := X)) (inter_subset_right (s₁ := X))
              rw [← card_union_of_disjoint hd, ← hEqU, hX.2]
            have hne3 : (X ∩ A₁).card ≠ 3 := fun h3 => by
              have hA1X : A₁ ⊆ X ∪ K := ((eq_of_subset_of_card_le
                (inter_subset_right (s₁ := X) (s₂ := A₁)) (by omega)) ▸
                inter_subset_left).trans subset_union_left
              exact ctx.no_triple_subset_quad hA₁ hXKF hc₁ hXK4 hA1X
            have hne0 : (X ∩ A₁).card ≠ 0 := fun h0 => by
              have hX2 : X ⊆ A₂ := (eq_of_subset_of_card_le
                (inter_subset_left (s₁ := X) (s₂ := A₂)) (by omega)) ▸ inter_subset_right
              obtain ⟨k0, hk0⟩ := card_pos.1 (by omega : 0 < K.card)
              have hge3 : 3 ≤ ((X ∪ K) ∩ A₂).card := (by omega : 3 ≤ X.card).trans
                (card_le_card (subset_inter subset_union_left hX2))
              exact absurd (ctx.card_inter_quads_le_two hXKF hA₂
                (fun h => disjoint_left.1 hKdS hk0 (hA2S (h ▸ mem_union_right X hk0))) hXK4 hc₂)
                (by omega)
            rcases (show (X ∩ A₁).card = 2 ∨ (X ∩ A₁).card = 1 by omega) with h2 | h1
            · exact Or.inl ⟨hX, h2⟩
            · exact Or.inr ⟨hX, h1⟩
          · rintro (⟨hX, _⟩ | ⟨hX, _⟩) <;> exact hX
        have h3sum : Q3.card + R3.card = p 3 := by
          have hd : Disjoint Q3 R3 := disjoint_left.2 fun X h1 h2 => by
            have := (mem_filter.1 h1).2; have := (mem_filter.1 h2).2; omega
          dsimp only [p]; rw [h3eq, card_union_of_disjoint hd]
        have hQ3le : Q3.card ≤ p 6 := by
          have hsub : Q3.image (· ∪ A₂) ⊆ sl.filter (·.card = 6) := fun Y hY => by
            obtain ⟨X, hX, rfl⟩ := mem_image.1 hY
            obtain ⟨hX3', hI2⟩ := mem_filter.1 hX
            obtain ⟨hXsl, _⟩ := mem_filter.1 hX3'
            have hXS := mem_powerset.1 (hslSub hXsl)
            have hUA2 : X ∪ A₂ = (X ∩ A₁) ∪ A₂ := by
              ext t; simp only [mem_union, mem_inter]
              exact ⟨fun h => h.elim (fun ht => (mem_union.1 (hXS ht)).elim
                (fun h1 => Or.inl ⟨ht, h1⟩) Or.inr) Or.inr,
                fun h => h.elim (Or.inl ∘ And.left) Or.inr⟩
            exact mem_filter.2 ⟨slice_closed_with ctx.closed hA₂ hA2S hXsl, by
              rw [hUA2, card_union_of_disjoint (hdisj.mono_left inter_subset_right), hI2, hc₂]⟩
          have hinj : Set.InjOn (· ∪ A₂) Q3 := fun X hX Y hY hXY => by
            by_contra hne
            obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 (mem_filter.1 hX).1).1
            obtain ⟨hYS, hYKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 (mem_filter.1 hY).1).1
            have hdX := hKdS.symm.mono_left hXS; have hdY := hKdS.symm.mono_left hYS
            have hneq : X ∪ K ≠ Y ∪ K := fun h => hne (by
              have := congrArg (· \ K) h
              simpa [union_sdiff_cancel_right hdX, union_sdiff_cancel_right hdY] using this)
            have h1eq : X ∩ A₁ = Y ∩ A₁ := by
              have := congrArg (· ∩ A₁) hXY; ext t; have ht := Finset.ext_iff.1 this t
              simp only [mem_inter, mem_union] at ht ⊢
              exact ⟨fun ⟨h1, h2⟩ => ⟨(ht.1 ⟨Or.inl h1, h2⟩).1.resolve_right
                (disjoint_left.1 hdisj h2), h2⟩,
                fun ⟨h1, h2⟩ => ⟨(ht.2 ⟨Or.inl h1, h2⟩).1.resolve_right
                (disjoint_left.1 hdisj h2), h2⟩⟩
            have hge3 : 3 ≤ ((X ∪ K) ∩ (Y ∪ K)).card := by
              have hsub' : (X ∩ A₁) ∪ K ⊆ (X ∪ K) ∩ (Y ∪ K) := union_subset
                (fun t ht => mem_inter.2 ⟨mem_union_left K (mem_inter.1 ht).1,
                  mem_union_left K (mem_inter.1 (h1eq ▸ ht)).1⟩)
                (subset_inter subset_union_right subset_union_right)
              have hd' := hKdS.symm.mono_left ((inter_subset_right (s₁ := X)).trans hA1S)
              have := (card_le_card hsub').trans_eq' (card_union_of_disjoint hd')
              have := (mem_filter.1 hX).2; omega
            exact absurd (ctx.card_inter_quads_le_two hXKF hYKF hneq
              (by rw [card_union_of_disjoint hdX, (mem_filter.1 (mem_filter.1 hX).1).2, hc])
              (by rw [card_union_of_disjoint hdY, (mem_filter.1 (mem_filter.1 hY).1).2, hc]))
              (by omega)
          rw [← card_image_of_injOn hinj]; exact card_le_card hsub
        have hR3le : R3.card ≤ p 5 := by
          have hsub : R3.image (· ∪ A₁) ⊆ sl.filter (·.card = 5) := fun Y hY => by
            obtain ⟨X, hX, rfl⟩ := mem_image.1 hY
            obtain ⟨hX3', hI1⟩ := mem_filter.1 hX
            obtain ⟨hXsl, hXc⟩ := mem_filter.1 hX3'
            have h5 : (X ∪ A₁).card = 5 := by have := card_union_add_card_inter X A₁; omega
            exact mem_filter.2 ⟨slice_closed_with ctx.closed hA₁ hA1S hXsl, h5⟩
          have hinj : Set.InjOn (· ∪ A₁) R3 := fun X hX Y hY hXY => by
            by_contra hne
            obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 (mem_filter.1 hX).1).1
            obtain ⟨hYS, hYKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 (mem_filter.1 hY).1).1
            have hdX := hKdS.symm.mono_left hXS; have hdY := hKdS.symm.mono_left hYS
            have hneq : X ∪ K ≠ Y ∪ K := fun h => hne (by
              have := congrArg (· \ K) h
              simpa [union_sdiff_cancel_right hdX, union_sdiff_cancel_right hdY] using this)
            have h2eq : X ∩ A₂ = Y ∩ A₂ := by
              have := congrArg (· ∩ A₂) hXY; ext t; have ht := Finset.ext_iff.1 this t
              simp only [mem_inter, mem_union] at ht ⊢
              exact ⟨fun ⟨h1, h2⟩ => ⟨(ht.1 ⟨Or.inl h1, h2⟩).1.resolve_right
                (disjoint_right.1 hdisj h2), h2⟩,
                fun ⟨h1, h2⟩ => ⟨(ht.2 ⟨Or.inl h1, h2⟩).1.resolve_right
                (disjoint_right.1 hdisj h2), h2⟩⟩
            have hX2c : (X ∩ A₂).card = 2 := by
              have hEqU : X = (X ∩ A₁) ∪ (X ∩ A₂) := by
                ext t; simp only [mem_union, mem_inter]
                exact ⟨fun ht => (mem_union.1 (hXS ht)).elim (fun h => Or.inl ⟨ht, h⟩)
                  (fun h => Or.inr ⟨ht, h⟩), fun h => h.elim And.left And.left⟩
              have hd' := hdisj.mono (inter_subset_right (s₁ := X)) (inter_subset_right (s₁ := X))
              have h1 := (mem_filter.1 hX).2; have h3 := (mem_filter.1 (mem_filter.1 hX).1).2
              have hcu := card_union_of_disjoint hd'; rw [← hEqU, h3] at hcu; omega
            have hge3 : 3 ≤ ((X ∪ K) ∩ (Y ∪ K)).card := by
              have hsub' : (X ∩ A₂) ∪ K ⊆ (X ∪ K) ∩ (Y ∪ K) := union_subset
                (fun t ht => mem_inter.2 ⟨mem_union_left K (mem_inter.1 ht).1,
                  mem_union_left K (mem_inter.1 (h2eq ▸ ht)).1⟩)
                (subset_inter subset_union_right subset_union_right)
              have hd' := hKdS.symm.mono_left ((inter_subset_right (s₁ := X)).trans hA2S)
              have := (card_le_card hsub').trans_eq' (card_union_of_disjoint hd'); omega
            exact absurd (ctx.card_inter_quads_le_two hXKF hYKF hneq
              (by rw [card_union_of_disjoint hdX, (mem_filter.1 (mem_filter.1 hX).1).2, hc])
              (by rw [card_union_of_disjoint hdY, (mem_filter.1 (mem_filter.1 hY).1).2, hc]))
              (by omega)
          rw [← card_image_of_injOn hinj]; exact card_le_card hsub
        rw [hp0, hp1, hp2]; dsimp only [p] at *; omega
      · rw [hsh, hc, hp7]
        have hp0 : p 0 = 0 := card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun X hX => by
          obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hX).1
          exact ctx.no_card_two hXKF
            (by rw [card_union_of_disjoint (hKdS.symm.mono_left hXS), (mem_filter.1 hX).2, hc]))
        have hp1 : p 1 = 0 := card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun X hX => by
          obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hX).1
          obtain ⟨k0, hk0⟩ := card_pos.1 (by omega : 0 < K.card)
          exact ctx.no_two_triples hXKF hA₁
            (fun h => disjoint_left.1 hKdS hk0 (hA1S (h ▸ mem_union_right X hk0)))
            (by rw [card_union_of_disjoint (hKdS.symm.mono_left hXS), (mem_filter.1 hX).2, hc]) hc₁)
        set Q3 := (sl.filter (·.card = 3)).filter (fun X => (X ∩ A₁).card = 2)
        set R3 := (sl.filter (·.card = 3)).filter (fun X => (X ∩ A₁).card = 1)
        set S3 := (sl.filter (·.card = 3)).filter (fun X => (X ∩ A₁).card = 0)
        set T3 := (sl.filter (·.card = 3)).filter (fun X => (X ∩ A₁).card = 3)
        have h3sum : Q3.card + R3.card + S3.card + T3.card = p 3 := by
          have hU : sl.filter (·.card = 3) = Q3 ∪ (R3 ∪ (S3 ∪ T3)) := by
            ext X; simp only [Q3, R3, S3, T3, mem_union, mem_filter]
            constructor
            · intro hX
              have hle3 : (X ∩ A₁).card ≤ 3 := (card_le_card inter_subset_left).trans hX.2.le
              rcases (show (X ∩ A₁).card = 2 ∨ (X ∩ A₁).card = 1 ∨ (X ∩ A₁).card = 0 ∨
                  (X ∩ A₁).card = 3 by omega) with h | h | h | h
              · exact Or.inl ⟨hX, h⟩
              · exact Or.inr (Or.inl ⟨hX, h⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨hX, h⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨hX, h⟩))
            · rintro (⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩) <;> exact hX
          have hd1 : Disjoint Q3 (R3 ∪ (S3 ∪ T3)) := disjoint_left.2 fun X h1 h2 => by
            simp only [Q3, R3, S3, T3, mem_filter, mem_union] at h1 h2; omega
          have hd2 : Disjoint R3 (S3 ∪ T3) := disjoint_left.2 fun X h1 h2 => by
            simp only [R3, S3, T3, mem_filter, mem_union] at h1 h2; omega
          have hd3 : Disjoint S3 T3 := disjoint_left.2 fun X h1 h2 => by
            simp only [S3, T3, mem_filter] at h1 h2; omega
          dsimp only [p]
          rw [hU, card_union_of_disjoint hd1, card_union_of_disjoint hd2,
            card_union_of_disjoint hd3]
          omega
        have hT3le1 : T3.card ≤ 1 := (card_le_card fun X hX => by
          obtain ⟨hX3', hI3⟩ := mem_filter.1 hX
          obtain ⟨_, hXc⟩ := mem_filter.1 hX3'
          have h1 : X ∩ A₁ = X := eq_of_subset_of_card_le
            (inter_subset_left (s₁ := X) (s₂ := A₁)) (by omega)
          exact mem_singleton.2 (eq_of_subset_of_card_le (h1 ▸ inter_subset_right)
            (by omega))).trans (by simp)
        set P6_A2 := (sl.filter (·.card = 6)).filter (fun Y => A₂ ⊆ Y)
        set P6_A1 := (sl.filter (·.card = 6)).filter (fun Y => A₁ ⊆ Y)
        have hP6sum : P6_A2.card + P6_A1.card ≤ p 6 := by
          have hd : Disjoint P6_A2 P6_A1 := disjoint_left.2 fun Y h1 h2 => by
            have hSsub : S ⊆ Y := union_subset (mem_filter.1 h2).2 (mem_filter.1 h1).2
            have := card_le_card hSsub; have := (mem_filter.1 (mem_filter.1 h1).1).2; omega
          rw [← card_union_of_disjoint hd]
          exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
        have hQ3_le : Q3.card ≤ 4 * P6_A2.card := by
          have hmaps : ∀ X ∈ Q3, X ∪ A₂ ∈ P6_A2 := fun X hX => by
            obtain ⟨hX3', hI2⟩ := mem_filter.1 hX
            obtain ⟨hXsl, _⟩ := mem_filter.1 hX3'
            have hXS := mem_powerset.1 (hslSub hXsl)
            have hU : X ∪ A₂ = (X ∩ A₁) ∪ A₂ := by
              ext t; simp only [mem_union, mem_inter]
              exact ⟨fun h => h.elim (fun ht => (mem_union.1 (hXS ht)).elim
                (fun h1 => Or.inl ⟨ht, h1⟩) Or.inr) Or.inr,
                fun h => h.elim (Or.inl ∘ And.left) Or.inr⟩
            exact mem_filter.2 ⟨mem_filter.2 ⟨slice_closed_with ctx.closed hA₂ hA2S hXsl, by
              rw [hU, card_union_of_disjoint (hdisj.mono_left inter_subset_right), hI2, hc₂]⟩,
              subset_union_right⟩
          have hfib : ∀ Y ∈ P6_A2, (Q3.filter (fun X => X ∪ A₂ = Y)).card ≤ 4 := fun Y _ => by
            have hsub : Q3.filter (fun X => X ∪ A₂ = Y) ⊆ A₂.image (fun y => insert y (Y ∩ A₁)) :=
              fun X hX => by
                obtain ⟨hXQ, hXY⟩ := mem_filter.1 hX
                obtain ⟨hX3', hI2⟩ := mem_filter.1 hXQ
                obtain ⟨hXsl, hXc⟩ := mem_filter.1 hX3'
                have hXS := mem_powerset.1 (hslSub hXsl)
                have hEqU : X = (X ∩ A₁) ∪ (X ∩ A₂) := by
                  ext t; simp only [mem_union, mem_inter]
                  exact ⟨fun ht => (mem_union.1 (hXS ht)).elim (fun h => Or.inl ⟨ht, h⟩)
                    (fun h => Or.inr ⟨ht, h⟩), fun h => h.elim And.left And.left⟩
                have hd' := hdisj.mono (inter_subset_right (s₁ := X)) (inter_subset_right (s₁ := X))
                have hcsum : (X ∩ A₁).card + (X ∩ A₂).card = 3 := by
                  rw [← card_union_of_disjoint hd', ← hEqU, hXc]
                have h1eq : X ∩ A₁ = Y ∩ A₁ := by
                  rw [← hXY]; ext t; simp only [mem_inter, mem_union]
                  exact ⟨fun ⟨h1, h2⟩ => ⟨Or.inl h1, h2⟩,
                    fun ⟨h, h2⟩ => ⟨h.resolve_right (disjoint_left.1 hdisj h2), h2⟩⟩
                obtain ⟨y, hyEq⟩ := card_eq_one.1 (by omega : (X ∩ A₂).card = 1)
                have hy2 : y ∈ A₂ := (mem_inter.1 (hyEq.symm ▸ mem_singleton_self y)).2
                refine mem_image.2 ⟨y, hy2, ?_⟩
                rw [← h1eq, ← singleton_union, ← hyEq, union_comm, ← hEqU]
            exact (card_le_card hsub).trans (card_image_le.trans hc₂.le)
          calc
            Q3.card = ∑ Y ∈ P6_A2, (Q3.filter (fun X => X ∪ A₂ = Y)).card := by
              rw [card_eq_sum_ones, ← sum_fiberwise_of_maps_to hmaps]
              exact sum_congr rfl fun _ _ => (card_eq_sum_ones _).symm
            _ ≤ ∑ _Y ∈ P6_A2, 4 := sum_le_sum hfib
            _ = 4 * P6_A2.card := by rw [sum_const, smul_eq_mul, mul_comm]
        have hS3_le : S3.card ≤ P6_A1.card := by
          have hsub : S3.image (· ∪ A₁) ⊆ P6_A1 := fun Y hY => by
            obtain ⟨X, hX, rfl⟩ := mem_image.1 hY; obtain ⟨hX3', hI0⟩ := mem_filter.1 hX
            obtain ⟨hXsl, hXc⟩ := mem_filter.1 hX3'
            have hX2 : X ⊆ A₂ := fun t ht => (mem_union.1
              (mem_powerset.1 (hslSub hXsl) ht)).resolve_left fun ht1 =>
                notMem_empty t ((card_eq_zero.1 hI0) ▸ mem_inter.2 ⟨ht, ht1⟩)
            exact mem_filter.2 ⟨mem_filter.2 ⟨slice_closed_with ctx.closed hA₁ hA1S hXsl, by
              rw [card_union_of_disjoint (hdisj.symm.mono_left hX2), hXc, hc₁]⟩,
              subset_union_right⟩
          have hinj : Set.InjOn (· ∪ A₁) S3 := fun X hX Y hY hXY => by
            have hX2 : X ⊆ A₂ := fun t ht => (mem_union.1 (mem_powerset.1
              (hslSub (mem_filter.1 (mem_filter.1 hX).1).1) ht)).resolve_left fun ht1 =>
                notMem_empty t ((card_eq_zero.1 (mem_filter.1 hX).2) ▸ mem_inter.2 ⟨ht, ht1⟩)
            have hY2 : Y ⊆ A₂ := fun t ht => (mem_union.1 (mem_powerset.1
              (hslSub (mem_filter.1 (mem_filter.1 hY).1).1) ht)).resolve_left fun ht1 =>
                notMem_empty t ((card_eq_zero.1 (mem_filter.1 hY).2) ▸ mem_inter.2 ⟨ht, ht1⟩)
            have := congrArg (· \ A₁) hXY
            simpa [union_sdiff_cancel_right (hdisj.symm.mono_left hX2),
              union_sdiff_cancel_right (hdisj.symm.mono_left hY2)] using this
          exact (card_image_of_injOn hinj).symm ▸ card_le_card hsub
        have hR3_le : R3.card ≤ 3 * p 5 := by
          have hmaps : ∀ X ∈ R3, X ∪ A₁ ∈ sl.filter (·.card = 5) := fun X hX => by
            obtain ⟨hX3', hI1⟩ := mem_filter.1 hX
            obtain ⟨hXsl, hXc⟩ := mem_filter.1 hX3'
            have h5 : (X ∪ A₁).card = 5 := by have := card_union_add_card_inter X A₁; omega
            exact mem_filter.2 ⟨slice_closed_with ctx.closed hA₁ hA1S hXsl, h5⟩
          have hfib : ∀ Y ∈ sl.filter (·.card = 5), (R3.filter (fun X => X ∪ A₁ = Y)).card ≤ 3 :=
            fun Y _ => by
              have hsub : R3.filter (fun X => X ∪ A₁ = Y) ⊆
                  A₁.image (fun x => insert x (Y ∩ A₂)) := fun X hX => by
                obtain ⟨hXR, hXY⟩ := mem_filter.1 hX; obtain ⟨hX3', hI1⟩ := mem_filter.1 hXR
                obtain ⟨hXsl, _⟩ := mem_filter.1 hX3'
                have hXS := mem_powerset.1 (hslSub hXsl)
                have hEqU : X = (X ∩ A₁) ∪ (X ∩ A₂) := by
                  ext t; simp only [mem_union, mem_inter]
                  exact ⟨fun ht => (mem_union.1 (hXS ht)).elim (fun h => Or.inl ⟨ht, h⟩)
                    (fun h => Or.inr ⟨ht, h⟩), fun h => h.elim And.left And.left⟩
                have h2eq : X ∩ A₂ = Y ∩ A₂ := by
                  rw [← hXY]; ext t; simp only [mem_inter, mem_union]
                  exact ⟨fun ⟨h1, h2⟩ => ⟨Or.inl h1, h2⟩,
                    fun ⟨h, h2⟩ => ⟨h.resolve_right (disjoint_right.1 hdisj h2), h2⟩⟩
                obtain ⟨x, hxEq⟩ := card_eq_one.1 hI1
                have hx1 : x ∈ A₁ := (mem_inter.1 (hxEq.symm ▸ mem_singleton_self x)).2
                refine mem_image.2 ⟨x, hx1, ?_⟩
                rw [← h2eq, ← singleton_union, ← hxEq, ← hEqU]
              exact (card_le_card hsub).trans (card_image_le.trans hc₁.le)
          calc
            R3.card = ∑ Y ∈ sl.filter (·.card = 5), (R3.filter (fun X => X ∪ A₁ = Y)).card := by
              rw [card_eq_sum_ones, ← sum_fiberwise_of_maps_to hmaps]
              exact sum_congr rfl fun _ _ => (card_eq_sum_ones _).symm
            _ ≤ ∑ _Y ∈ sl.filter (·.card = 5), 3 := sum_le_sum hfib
            _ = 3 * p 5 := by rw [sum_const, smul_eq_mul, mul_comm]
        have hB2disj : ((sl.filter (·.card = 2)) : Set (Finset ℕ)).PairwiseDisjoint id := by
          intro X hX Y hY hXY
          rw [Function.onFun, disjoint_iff_inter_eq_empty]
          by_contra hne; obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.2 hne
          dsimp only [id] at hu
          obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hX).1
          obtain ⟨hYS, hYKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hY).1
          have hdX := hKdS.symm.mono_left hXS; have hdY := hKdS.symm.mono_left hYS
          have hneq : X ∪ K ≠ Y ∪ K := fun h => hXY (by
            have := congrArg (· \ K) h
            simpa [union_sdiff_cancel_right hdX, union_sdiff_cancel_right hdY] using this)
          have hge3 : 3 ≤ ((X ∪ K) ∩ (Y ∪ K)).card := by
            have hEq : (X ∪ K) ∩ (Y ∪ K) = (X ∩ Y) ∪ K := (inter_union_distrib_right X Y K).symm
            rw [hEq, card_union_of_disjoint (hdX.mono_left inter_subset_left), hc]
            have := card_pos.2 ⟨u, hu⟩; omega
          exact absurd (ctx.card_inter_quads_le_two hXKF hYKF hneq
            (by rw [card_union_of_disjoint hdX, (mem_filter.1 hX).2, hc])
            (by rw [card_union_of_disjoint hdY, (mem_filter.1 hY).2, hc])) (by omega)
        have hp2le3 : p 2 ≤ 3 := by
          have hsum2 : ∑ X ∈ sl.filter (·.card = 2), X.card ≤ S.card :=
            sum_card_le_of_pairwiseDisjoint hB2disj fun X hX =>
              mem_powerset.1 (hslSub (mem_filter.1 hX).1)
          have hl : ∑ X ∈ sl.filter (·.card = 2), X.card = 2 * p 2 := by
            rw [sum_congr rfl fun X hX => (mem_filter.1 hX).2, sum_const, smul_eq_mul, mul_comm]
          omega
        by_cases hp2_3 : p 2 = 3
        · obtain ⟨X, Y, Z, hXY, hXZ, hYZ, hEq3⟩ := card_eq_three.1 hp2_3
          have hXm : X ∈ sl.filter (·.card = 2) := hEq3 ▸ by simp
          have hYm : Y ∈ sl.filter (·.card = 2) := hEq3 ▸ by simp
          have hZm : Z ∈ sl.filter (·.card = 2) := hEq3 ▸ by simp
          have hdXY : Disjoint X Y := hB2disj hXm hYm hXY
          have hdXZ : Disjoint X Z := hB2disj hXm hZm hXZ
          have hdYZ : Disjoint Y Z := hB2disj hYm hZm hYZ
          have hXY_ne_XZ : X ∪ Y ≠ X ∪ Z := fun h => by
            have hYsub : Y ⊆ Z := fun t ht =>
              (mem_union.1 (h ▸ mem_union_right X ht)).resolve_left (disjoint_right.1 hdXY ht)
            exact hYZ (eq_of_subset_of_card_le hYsub (by
              have := (mem_filter.1 hYm).2; have := (mem_filter.1 hZm).2; omega))
          have hXY_ne_YZ : X ∪ Y ≠ Y ∪ Z := fun h => by
            have hXsub : X ⊆ Z := fun t ht =>
              (mem_union.1 (h ▸ mem_union_left Y ht)).resolve_left (disjoint_left.1 hdXY ht)
            exact hXZ (eq_of_subset_of_card_le hXsub (by
              have := (mem_filter.1 hXm).2; have := (mem_filter.1 hZm).2; omega))
          have hXZ_ne_YZ : X ∪ Z ≠ Y ∪ Z := fun h => by
            have hXsub : X ⊆ Y := fun t ht =>
              (mem_union.1 (h ▸ mem_union_left Z ht)).resolve_right (disjoint_left.1 hdXZ ht)
            exact hXY (eq_of_subset_of_card_le hXsub (by
              have := (mem_filter.1 hXm).2; have := (mem_filter.1 hYm).2; omega))
          have hsub4 : ({X ∪ Y, X ∪ Z, Y ∪ Z} : Finset (Finset ℕ)) ⊆ sl.filter (·.card = 4) :=
            fun W hW => by
              simp only [mem_insert, mem_singleton] at hW
              rcases hW with rfl | rfl | rfl
              · exact mem_filter.2 ⟨hslUC _ (mem_filter.1 hXm).1 _ (mem_filter.1 hYm).1,
                  by rw [card_union_of_disjoint hdXY, (mem_filter.1 hXm).2, (mem_filter.1 hYm).2]⟩
              · exact mem_filter.2 ⟨hslUC _ (mem_filter.1 hXm).1 _ (mem_filter.1 hZm).1,
                  by rw [card_union_of_disjoint hdXZ, (mem_filter.1 hXm).2, (mem_filter.1 hZm).2]⟩
              · exact mem_filter.2 ⟨hslUC _ (mem_filter.1 hYm).1 _ (mem_filter.1 hZm).1,
                  by rw [card_union_of_disjoint hdYZ, (mem_filter.1 hYm).2, (mem_filter.1 hZm).2]⟩
          have hp4_3 : 3 ≤ p 4 := (by
            rw [card_insert_of_notMem (by simp [hXY_ne_XZ, hXY_ne_YZ]), card_pair hXZ_ne_YZ] :
              3 ≤ ({X ∪ Y, X ∪ Z, Y ∪ Z} : Finset (Finset ℕ)).card).trans (card_le_card hsub4)
          rw [hp0, hp1]; dsimp only [p] at *; omega
        · rw [hp0, hp1]; dsimp only [p] at *; omega
      · rw [hsh, hc, hp7]
        have hp0 : p 0 = 0 := card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun X hX => by
          have h0 : X = ∅ := card_eq_zero.1 (mem_filter.1 hX).2
          have hKF : K ∈ ctx.F := by
            simpa [h0] using ((mem_slice_iff_union hKdS).1 (mem_filter.1 hX).1).2
          obtain ⟨k0, hk0⟩ := card_pos.1 (by omega : 0 < K.card)
          exact ctx.no_two_triples hKF hA₁
            (fun h => disjoint_left.1 hKdS hk0 (hA1S (h ▸ hk0))) hc hc₁)
        have hp1le1 : p 1 ≤ 1 := by
          by_contra hgt
          obtain ⟨X, hX, Y, hY, hXY⟩ := one_lt_card.1 (by omega : 1 < p 1)
          obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hX).1
          obtain ⟨hYS, hYKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hY).1
          have hdX := hKdS.symm.mono_left hXS; have hdY := hKdS.symm.mono_left hYS
          have hneq : X ∪ K ≠ Y ∪ K := fun h => hXY (by
            have := congrArg (· \ K) h
            simpa [union_sdiff_cancel_right hdX, union_sdiff_cancel_right hdY] using this)
          have hge3 : 3 ≤ ((X ∪ K) ∩ (Y ∪ K)).card :=
            (by omega : 3 ≤ K.card).trans
              (card_le_card (subset_inter subset_union_right subset_union_right))
          exact absurd (ctx.card_inter_quads_le_two hXKF hYKF hneq
            (by rw [card_union_of_disjoint hdX, (mem_filter.1 hX).2, hc])
            (by rw [card_union_of_disjoint hdY, (mem_filter.1 hY).2, hc])) (by omega)
        set Q2 := (sl.filter (·.card = 2)).filter (fun X => (X ∩ A₁).card = 0)
        set R2 := (sl.filter (·.card = 2)).filter (fun X => (X ∩ A₁).card = 1)
        set S2 := (sl.filter (·.card = 2)).filter (fun X => (X ∩ A₁).card = 2)
        have h2sum : Q2.card + R2.card + S2.card = p 2 := by
          have hU : sl.filter (·.card = 2) = Q2 ∪ (R2 ∪ S2) := by
            ext X; simp only [Q2, R2, S2, mem_union, mem_filter]
            constructor
            · intro hX
              have hle2 : (X ∩ A₁).card ≤ 2 := (card_le_card inter_subset_left).trans hX.2.le
              rcases (show (X ∩ A₁).card = 0 ∨ (X ∩ A₁).card = 1 ∨ (X ∩ A₁).card = 2 by omega) with
                h | h | h
              · exact Or.inl ⟨hX, h⟩
              · exact Or.inr (Or.inl ⟨hX, h⟩)
              · exact Or.inr (Or.inr ⟨hX, h⟩)
            · rintro (⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩) <;> exact hX
          have hd1 : Disjoint Q2 (R2 ∪ S2) := disjoint_left.2 fun X h1 h2 => by
            simp only [Q2, R2, S2, mem_filter, mem_union] at h1 h2; omega
          have hd2 : Disjoint R2 S2 := disjoint_left.2 fun X h1 h2 => by
            simp only [R2, S2, mem_filter] at h1 h2; omega
          dsimp only [p]; rw [hU, card_union_of_disjoint hd1, card_union_of_disjoint hd2]; omega
        have hR2le12 : R2.card ≤ 12 := by
          have hsub : R2 ⊆ (A₁ ×ˢ A₂).image (fun xy => ({xy.1, xy.2} : Finset ℕ)) := fun X hX => by
            obtain ⟨hX2', hI1⟩ := mem_filter.1 hX
            obtain ⟨hXsl, hXc⟩ := mem_filter.1 hX2'
            obtain ⟨x, hxEq⟩ := card_eq_one.1 hI1
            have hxM := hxEq.symm ▸ mem_singleton_self x
            have hxX := (mem_inter.1 hxM).1; have hx1 := (mem_inter.1 hxM).2
            obtain ⟨y, hyEq⟩ := card_eq_one.1
              (by rw [card_erase_of_mem hxX, hXc] : (X.erase x).card = 1)
            have hyM := hyEq.symm ▸ mem_singleton_self y
            have hy2 : y ∈ A₂ := (mem_union.1
              (mem_powerset.1 (hslSub hXsl) (mem_erase.1 hyM).2)).resolve_left fun hy1 =>
                (mem_erase.1 hyM).1 (mem_singleton.1
                  (hxEq ▸ mem_inter.2 ⟨(mem_erase.1 hyM).2, hy1⟩))
            exact mem_image.2 ⟨(x, y), mem_product.2 ⟨hx1, hy2⟩, by rw [← hyEq, insert_erase hxX]⟩
          exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_product, hc₁, hc₂]))
        set P5_1 := (sl.filter (·.card = 5)).filter (fun Y => A₁ ⊆ Y)
        set P5_2 := (sl.filter (·.card = 5)).filter (fun Y => A₂ ⊆ Y)
        have hP5sum : P5_1.card + P5_2.card ≤ p 5 := by
          have hd : Disjoint P5_1 P5_2 := disjoint_left.2 fun Y h1 h2 => by
            have hSsub : S ⊆ Y := union_subset (mem_filter.1 h1).2 (mem_filter.1 h2).2
            have := card_le_card hSsub; have := (mem_filter.1 (mem_filter.1 h1).1).2; omega
          rw [← card_union_of_disjoint hd]
          exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
        have hQ2_le : Q2.card ≤ P5_1.card := by
          have hsub : Q2.image (· ∪ A₁) ⊆ P5_1 := fun Y hY => by
            obtain ⟨X, hX, rfl⟩ := mem_image.1 hY; obtain ⟨hX2', hI0⟩ := mem_filter.1 hX
            obtain ⟨hXsl, hXc⟩ := mem_filter.1 hX2'
            have hX2s : X ⊆ A₂ := fun t ht => (mem_union.1
              (mem_powerset.1 (hslSub hXsl) ht)).resolve_left fun ht1 =>
                notMem_empty t ((card_eq_zero.1 hI0) ▸ mem_inter.2 ⟨ht, ht1⟩)
            exact mem_filter.2 ⟨mem_filter.2 ⟨slice_closed_with ctx.closed hA₁ hA1S hXsl,
              by rw [card_union_of_disjoint (hdisj.symm.mono_left hX2s), hXc, hc₁]⟩,
              subset_union_right⟩
          have hinj : Set.InjOn (· ∪ A₁) Q2 := fun X hX Y hY hXY => by
            have hX2s : X ⊆ A₂ := fun t ht => (mem_union.1 (mem_powerset.1
              (hslSub (mem_filter.1 (mem_filter.1 hX).1).1) ht)).resolve_left fun ht1 =>
                notMem_empty t ((card_eq_zero.1 (mem_filter.1 hX).2) ▸ mem_inter.2 ⟨ht, ht1⟩)
            have hY2s : Y ⊆ A₂ := fun t ht => (mem_union.1 (mem_powerset.1
              (hslSub (mem_filter.1 (mem_filter.1 hY).1).1) ht)).resolve_left fun ht1 =>
                notMem_empty t ((card_eq_zero.1 (mem_filter.1 hY).2) ▸ mem_inter.2 ⟨ht, ht1⟩)
            have := congrArg (· \ A₁) hXY
            simpa [union_sdiff_cancel_right (hdisj.symm.mono_left hX2s),
              union_sdiff_cancel_right (hdisj.symm.mono_left hY2s)] using this
          exact (card_image_of_injOn hinj).symm ▸ card_le_card hsub
        have hR2_p5 : R2.card ≤ 4 * P5_2.card := by
          have hmaps : ∀ X ∈ R2, X ∪ A₂ ∈ P5_2 := fun X hX => by
            obtain ⟨hX2', hI1⟩ := mem_filter.1 hX
            obtain ⟨hXsl, _⟩ := mem_filter.1 hX2'
            have hXS := mem_powerset.1 (hslSub hXsl)
            have hU : X ∪ A₂ = (X ∩ A₁) ∪ A₂ := by
              ext t; simp only [mem_union, mem_inter]
              exact ⟨fun h => h.elim (fun ht => (mem_union.1 (hXS ht)).elim
                (fun h1 => Or.inl ⟨ht, h1⟩) Or.inr) Or.inr,
                fun h => h.elim (Or.inl ∘ And.left) Or.inr⟩
            exact mem_filter.2 ⟨mem_filter.2 ⟨slice_closed_with ctx.closed hA₂ hA2S hXsl,
              by rw [hU, card_union_of_disjoint (hdisj.mono_left inter_subset_right), hI1, hc₂]⟩,
              subset_union_right⟩
          have hfib : ∀ Y ∈ P5_2, (R2.filter (fun X => X ∪ A₂ = Y)).card ≤ 4 := fun Y _ => by
            have hsub : R2.filter (fun X => X ∪ A₂ = Y) ⊆ A₂.image (fun y => insert y (Y ∩ A₁)) :=
              fun X hX => by
                obtain ⟨hXR, hXY⟩ := mem_filter.1 hX; obtain ⟨hX2', hI1⟩ := mem_filter.1 hXR
                obtain ⟨hXsl, hXc⟩ := mem_filter.1 hX2'
                have hXS := mem_powerset.1 (hslSub hXsl)
                have hEqU : X = (X ∩ A₁) ∪ (X ∩ A₂) := by
                  ext t; simp only [mem_union, mem_inter]
                  exact ⟨fun ht => (mem_union.1 (hXS ht)).elim (fun h => Or.inl ⟨ht, h⟩)
                    (fun h => Or.inr ⟨ht, h⟩), fun h => h.elim And.left And.left⟩
                have hd' := hdisj.mono (inter_subset_right (s₁ := X)) (inter_subset_right (s₁ := X))
                have hcsum : (X ∩ A₁).card + (X ∩ A₂).card = 2 := by
                  rw [← card_union_of_disjoint hd', ← hEqU, hXc]
                have h1eq : X ∩ A₁ = Y ∩ A₁ := by
                  rw [← hXY]; ext t; simp only [mem_inter, mem_union]
                  exact ⟨fun ⟨h1, h2⟩ => ⟨Or.inl h1, h2⟩,
                    fun ⟨h, h2⟩ => ⟨h.resolve_right (disjoint_left.1 hdisj h2), h2⟩⟩
                obtain ⟨y, hyEq⟩ := card_eq_one.1 (by omega : (X ∩ A₂).card = 1)
                have hy2 : y ∈ A₂ := (mem_inter.1 (hyEq.symm ▸ mem_singleton_self y)).2
                refine mem_image.2 ⟨y, hy2, ?_⟩
                rw [← h1eq, ← singleton_union, ← hyEq, union_comm, ← hEqU]
            exact (card_le_card hsub).trans (card_image_le.trans hc₂.le)
          calc
            R2.card = ∑ Y ∈ P5_2, (R2.filter (fun X => X ∪ A₂ = Y)).card := by
              rw [card_eq_sum_ones, ← sum_fiberwise_of_maps_to hmaps]
              exact sum_congr rfl fun _ _ => (card_eq_sum_ones _).symm
            _ ≤ ∑ _Y ∈ P5_2, 4 := sum_le_sum hfib
            _ = 4 * P5_2.card := by rw [sum_const, smul_eq_mul, mul_comm]
        have hR2_p4 : R2.card ≤ 3 * p 4 := by
          have hmaps : ∀ X ∈ R2, X ∪ A₁ ∈ sl.filter (·.card = 4) := fun X hX => by
            obtain ⟨hX2', hI1⟩ := mem_filter.1 hX
            obtain ⟨hXsl, hXc⟩ := mem_filter.1 hX2'
            have h4 : (X ∪ A₁).card = 4 := by have := card_union_add_card_inter X A₁; omega
            exact mem_filter.2 ⟨slice_closed_with ctx.closed hA₁ hA1S hXsl, h4⟩
          have hfib : ∀ Y ∈ sl.filter (·.card = 4), (R2.filter (fun X => X ∪ A₁ = Y)).card ≤ 3 :=
            fun Y _ => by
              have hsub : R2.filter (fun X => X ∪ A₁ = Y) ⊆
                  A₁.image (fun x => insert x (Y ∩ A₂)) := fun X hX => by
                obtain ⟨hXR, hXY⟩ := mem_filter.1 hX; obtain ⟨hX2', hI1⟩ := mem_filter.1 hXR
                obtain ⟨hXsl, _⟩ := mem_filter.1 hX2'
                have hXS := mem_powerset.1 (hslSub hXsl)
                have hEqU : X = (X ∩ A₁) ∪ (X ∩ A₂) := by
                  ext t; simp only [mem_union, mem_inter]
                  exact ⟨fun ht => (mem_union.1 (hXS ht)).elim (fun h => Or.inl ⟨ht, h⟩)
                    (fun h => Or.inr ⟨ht, h⟩), fun h => h.elim And.left And.left⟩
                have h2eq : X ∩ A₂ = Y ∩ A₂ := by
                  rw [← hXY]; ext t; simp only [mem_inter, mem_union]
                  exact ⟨fun ⟨h1, h2⟩ => ⟨Or.inl h1, h2⟩,
                    fun ⟨h, h2⟩ => ⟨h.resolve_right (disjoint_right.1 hdisj h2), h2⟩⟩
                obtain ⟨x, hxEq⟩ := card_eq_one.1 hI1
                have hx1 : x ∈ A₁ := (mem_inter.1 (hxEq.symm ▸ mem_singleton_self x)).2
                refine mem_image.2 ⟨x, hx1, ?_⟩
                rw [← h2eq, ← singleton_union, ← hxEq, ← hEqU]
              exact (card_le_card hsub).trans (card_image_le.trans hc₁.le)
          calc
            R2.card = ∑ Y ∈ sl.filter (·.card = 4), (R2.filter (fun X => X ∪ A₁ = Y)).card := by
              rw [card_eq_sum_ones, ← sum_fiberwise_of_maps_to hmaps]
              exact sum_congr rfl fun _ _ => (card_eq_sum_ones _).symm
            _ ≤ ∑ _Y ∈ sl.filter (·.card = 4), 3 := sum_le_sum hfib
            _ = 3 * p 4 := by rw [sum_const, smul_eq_mul, mul_comm]
        have hS2_le : S2.card ≤ p 6 := by
          have hsub : S2.image (· ∪ A₂) ⊆ sl.filter (·.card = 6) := fun Y hY => by
            obtain ⟨X, hX, rfl⟩ := mem_image.1 hY; obtain ⟨hX2', hI2⟩ := mem_filter.1 hX
            obtain ⟨hXsl, hXc⟩ := mem_filter.1 hX2'
            have hX1 : X ⊆ A₁ := (eq_of_subset_of_card_le
              (inter_subset_left (s₁ := X) (s₂ := A₁)) (by omega)) ▸ inter_subset_right
            exact mem_filter.2 ⟨slice_closed_with ctx.closed hA₂ hA2S hXsl,
              by rw [card_union_of_disjoint (hdisj.mono_left hX1), hXc, hc₂]⟩
          have hinj : Set.InjOn (· ∪ A₂) S2 := fun X hX Y hY hXY => by
            have hX1 : X ⊆ A₁ := (eq_of_subset_of_card_le (inter_subset_left (s₁ := X) (s₂ := A₁))
              (by have := (mem_filter.1 hX).2; have := (mem_filter.1 (mem_filter.1 hX).1).2; omega))
              ▸ inter_subset_right
            have hY1 : Y ⊆ A₁ := (eq_of_subset_of_card_le (inter_subset_left (s₁ := Y) (s₂ := A₁))
              (by have := (mem_filter.1 hY).2; have := (mem_filter.1 (mem_filter.1 hY).1).2; omega))
              ▸ inter_subset_right
            have := congrArg (· \ A₂) hXY
            simpa [union_sdiff_cancel_right (hdisj.mono_left hX1),
              union_sdiff_cancel_right (hdisj.mono_left hY1)] using this
          exact (card_image_of_injOn hinj).symm ▸ card_le_card hsub
        rw [hp0]; dsimp only [p] at *; omega
    · rw [hshareSum hKsub, hc4]
      have h8 := ctx.lemma38_k4_ge hc₁ hc₂ hdisj rfl hS hA₁ hA₂ hSF hKB
      have hEq : ∑ X ∈ slice ctx.F S K, (2 * (X.card : ℤ) + ((4 : ℕ) : ℤ) - 9) =
          ∑ X ∈ slice ctx.F S K, (2 * (X.card : ℤ) - 5) :=
        sum_congr rfl fun _ _ => by norm_num; ring
      rw [hEq]; linarith
  have hTop : 16 ≤ ctx.sliceShare S w (ground ctx.F \ S) :=
    (hk_ge (ground ctx.F \ S) (ctx.top_mem_bases S)).2 hUScard
  have hRest : ∀ K ∈ ctx.F.image (· \ S), K ≠ ∅ → K ≠ ground ctx.F \ S →
      K ∉ (∅ : Finset (Finset ℕ)) → 0 ≤ ctx.sliceShare S w K := fun K hKB hne0 hneT _ => by
    have hKsub := ctx.base_subset_sdiff hKB
    exact (hk_ge K hKB).1 (fun h => hne0 (card_eq_zero.1 h))
      (fun h => hneT (eq_of_subset_of_card_le hKsub (by omega)))
  have hsum := ctx.sum_bases_ge_of_partition hSU (by omega) w ∅ (cBad := 0) (by simp) hk0 hTop
    (by simp) hRest
  exact ctx.absurd_of_sliceShare_sum_nonneg hSU hwt_pos (by simp at hsum; omega)

/-! ### 5. Lemma 3.9: No 3-element set -/

/-- **Bošnjak–Marković Lemma 3.9.** An 11-element counterexample contains no 3-element set. -/
theorem no_triple (ctx : BM11Ctx) {A : Finset ℕ} (hA : A ∈ ctx.F) (hc : A.card = 3) : False := by
  obtain ⟨a, b, c, hab, hac, hbc, hAeq⟩ := card_eq_three.1 hc
  let e : Fin 3 → ℕ := ![a, b, c]
  have he : Function.Injective e := by
    intro i j hij; fin_cases i <;> fin_cases j <;> dsimp [e] at hij <;>
      first | rfl | exact absurd hij (by tauto)
  set S : Finset ℕ := univ.image e
  have hSeq : S = A := by
    rw [hAeq]; ext x; simp only [S, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [e]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hS : S.card = 3 := hSeq ▸ hc
  have hSF : S ∈ ctx.F := hSeq ▸ hA
  have hSU : S ⊆ ground ctx.F := subset_ground hSF
  have hUScard : (ground ctx.F \ S).card = 8 := by
    rw [card_sdiff, inter_eq_left.2 hSU, ctx.ground_card, hS]
  let wS : Fin 3 → ℕ := ![4, 4, 4]
  let w := mkWeight e wS 1
  have hwt : ∀ s : Finset (Fin 3), wt_l39 (encFin s) = ∑ i ∈ s, wS i :=
    sum_fin_eq_wt3 4 4 4
  have htotW : (∑ i : Fin 3, wS i) + (11 - 3) * 1 = 20 := by decide
  have hwt_pos : 0 < ∑ x ∈ ground ctx.F, w x := by
    rw [ctx.sum_mkWeight_ground he hSU wS 1, htotW]; omega
  have hcode : encFin (pullFin e S) = 7 := by
    have : S = (univ : Finset (Fin 3)).image e := rfl
    rw [this, encFin_pullFin_image he]; decide
  have hcl7 : ∀ K, ∀ x ∈ ctx.sliceCodes e K, Nat.lor x 7 ∈ ctx.sliceCodes e K := fun K =>
    hcode ▸ ctx.sliceCodes_closed_of_mem e K hSF subset_rfl
  have hshare : ∀ {K}, K ⊆ ground ctx.F \ S →
      ctx.sliceShare S w K =
        2 * ∑ x ∈ ctx.sliceCodes e K, ((wt_l39 x : ℤ) - (10 - (K.card : ℤ))) := by
    intro K hK
    rw [ctx.sliceShare_eq_codes_sum he hSU wS 1 hK hwt, htotW]
    conv_rhs => rw [mul_sum]
    exact sum_congr rfl fun x _ => by push_cast; ring
  have hshareX : ∀ {K}, K ⊆ ground ctx.F \ S →
      ctx.sliceShare S w K =
        2 * ∑ X ∈ slice ctx.F S K, (4 * (X.card : ℤ) + (K.card : ℤ) - 10) := by
    intro K hK; rw [ctx.sliceShare_eq_sum hSU w hK]
    conv_rhs => rw [mul_sum]
    have htot := ctx.sum_mkWeight_ground he hSU wS 1; rw [htotW] at htot
    refine sum_congr rfl fun X hX => ?_
    have hXS := mem_powerset.1 (slice_subset_powerset ctx.F S K hX)
    have hXw : ∑ x ∈ X, (w x : ℤ) = 4 * (X.card : ℤ) := by
      have h4 : ∀ x ∈ X, (w x : ℤ) = 4 := fun x hx => by
        obtain ⟨i, -, rfl⟩ := mem_image.1 (hXS hx)
        simp only [w, mkWeight_apply he wS 1 i, wS]; fin_cases i <;> rfl
      rw [sum_congr rfl h4, sum_const, nsmul_eq_mul]; ring
    have hKw : ∑ x ∈ K, (w x : ℤ) = (K.card : ℤ) := by
      have h1 : ∀ x ∈ K, (w x : ℤ) = 1 := fun x hx => by
        simp [w, mkWeight_outside wS 1 (mem_sdiff.1 (hK hx)).2]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]; ring
    have hUw : ∑ x ∈ ground ctx.F, (w x : ℤ) = 20 := by rw [← Nat.cast_sum, htot]; rfl
    rw [hXw, hKw, hUw]; ring
  have hk0 : -16 ≤ ctx.sliceShare S w ∅ := by
    rw [hshareX (empty_subset _)]
    have hd0 : Disjoint (∅ : Finset ℕ) S := disjoint_empty_left S
    have hEq : slice ctx.F S ∅ = {∅, S} := by
      ext X; rw [mem_slice_iff_union hd0]; simp only [mem_insert, mem_singleton, union_empty]
      constructor
      · rintro ⟨hXS, hXF⟩
        by_cases h0 : X = ∅
        · exact Or.inl h0
        · right; exact eq_of_subset_of_card_le hXS (by have := ctx.three_le_card hXF h0; omega)
      · rintro (rfl | rfl); exact ⟨empty_subset S, ctx.empty_mem⟩; exact ⟨subset_rfl, hSF⟩
    have h0nS : (∅ : Finset ℕ) ≠ S := fun h => by rw [← h] at hS; simp at hS
    rw [hEq, sum_pair h0nS]; simp [hS]
  have hk_ge : ∀ K ∈ ctx.F.image (· \ S),
      (K.card ≠ 0 → K.card ≠ 8 → 0 ≤ ctx.sliceShare S w K) ∧
      (K.card = 8 → 16 ≤ ctx.sliceShare S w K) := by
    intro K hKB
    have hKsub := ctx.base_subset_sdiff hKB
    have hKdS : Disjoint K S := disjoint_sdiff.symm.mono_left hKsub
    have hKle8 : K.card ≤ 8 := (card_le_card hKsub).trans hUScard.le
    have hBlt := ctx.sliceCodes_lt e K; have hBne := ctx.sliceCodes_nonempty e hKB
    have hBuc := ctx.sliceCodes_unionClosed e K; have h7K := hcl7 K
    refine ⟨fun hne0 hne8 => ?_, fun hc8 => ?_⟩
    · rcases (show K.card = 1 ∨ K.card = 2 ∨ K.card = 3 ∨ K.card = 4 ∨ K.card = 5 ∨ K.card = 6 ∨
        K.card = 7 by omega) with hc | hc | hc | hc | hc | hc | hc
      · rw [hshareX hKsub]; refine mul_nonneg (by norm_num) (sum_nonneg fun X hX => ?_)
        obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 hX
        have hcU : (X ∪ K).card = X.card + 1 := by
          rw [card_union_of_disjoint (hKdS.symm.mono_left hXS), hc]
        have hXK3 := ctx.three_le_card hXKF (fun h => by
          have := congrArg Finset.card h; rw [hcU, card_empty] at this; omega)
        have h3 : 3 ≤ X.card := by
          by_contra hlt; obtain ⟨k0, hk0⟩ := card_pos.1 (by omega : 0 < K.card)
          exact ctx.no_two_triples hXKF hSF
            (fun h => disjoint_left.1 hKdS hk0 (h ▸ mem_union_right X hk0)) (by omega) hS
        rw [hc]; omega
      · rw [hshareX hKsub]; refine mul_nonneg (by norm_num) (sum_nonneg fun X hX => ?_)
        obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 hX
        have hcU : (X ∪ K).card = X.card + 2 := by
          rw [card_union_of_disjoint (hKdS.symm.mono_left hXS), hc]
        have hXK3 := ctx.three_le_card hXKF (fun h => by
          have := congrArg Finset.card h; rw [hcU, card_empty] at this; omega)
        have h2 : 2 ≤ X.card := by
          by_contra hlt; obtain ⟨k0, hk0⟩ := card_pos.1 (by omega : 0 < K.card)
          exact ctx.no_two_triples hXKF hSF
            (fun h => disjoint_left.1 hKdS hk0 (h ▸ mem_union_right X hk0)) (by omega) hS
        rw [hc]; omega
      · rw [hshareX hKsub]
        set sl := slice ctx.F S K
        have h0n : ∅ ∉ sl := fun h => by
          obtain ⟨k0, hk0⟩ := card_pos.1 (by omega : 0 < K.card)
          exact ctx.no_two_triples (by simpa using ((mem_slice_iff_union hKdS).1 h).2) hSF
            (fun heq => disjoint_left.1 hKdS hk0 (heq ▸ hk0)) hc hS
        have hp1 : (sl.filter (·.card = 1)).card ≤ 1 := by
          by_contra hgt
          obtain ⟨X, hX, Y, hY, hXY⟩ := one_lt_card.1 (by omega : 1 < (sl.filter (·.card = 1)).card)
          obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hX).1
          obtain ⟨hYS, hYKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hY).1
          have hdX := hKdS.symm.mono_left hXS; have hdY := hKdS.symm.mono_left hYS
          have hneq : X ∪ K ≠ Y ∪ K := fun h => hXY (by
            have := congrArg (· \ K) h
            simpa [union_sdiff_cancel_right hdX, union_sdiff_cancel_right hdY] using this)
          have hge3 : 3 ≤ ((X ∪ K) ∩ (Y ∪ K)).card := (by omega : 3 ≤ K.card).trans
            (card_le_card (subset_inter subset_union_right subset_union_right))
          exact absurd (ctx.card_inter_quads_le_two hXKF hYKF hneq
            (by rw [card_union_of_disjoint hdX, (mem_filter.1 hX).2, hc])
            (by rw [card_union_of_disjoint hdY, (mem_filter.1 hY).2, hc])) (by omega)
        rw [← sum_filter_add_sum_filter_not sl (·.card = 1)]
        have h1 : ∑ X ∈ sl.filter (·.card = 1), (4 * (X.card : ℤ) + (K.card : ℤ) - 10) =
            -3 * ((sl.filter (·.card = 1)).card : ℤ) := by
          rw [sum_congr rfl fun X hX => show (4 * (X.card : ℤ) + (K.card : ℤ) - 10) = -3 by
            rw [(mem_filter.1 hX).2, hc]; norm_num, sum_const, nsmul_eq_mul]; ring
        have hSm : S ∈ sl.filter (fun X => ¬ X.card = 1) :=
          mem_filter.2 ⟨ctx.slice_top_mem hKB hSF, by omega⟩
        have h2 : 5 ≤ ∑ X ∈ sl.filter (fun X => ¬ X.card = 1),
            (4 * (X.card : ℤ) + (K.card : ℤ) - 10) := by
          rw [← insert_erase hSm, sum_insert (notMem_erase _ _)]
          have hr : 0 ≤ ∑ X ∈ (sl.filter (fun X => ¬ X.card = 1)).erase S,
              (4 * (X.card : ℤ) + (K.card : ℤ) - 10) := sum_nonneg fun X hX => by
            obtain ⟨hXsl, hne1⟩ := mem_filter.1 (mem_of_mem_erase hX)
            have hpos : 1 ≤ X.card := card_pos.2 (nonempty_iff_ne_empty.2 fun h => h0n (h ▸ hXsl))
            rw [hc]; omega
          rw [hc] at hr ⊢; rw [hS]; norm_num at *; linarith
        have hp1z : ((sl.filter (·.card = 1)).card : ℤ) ≤ 1 := by exact_mod_cast hp1
        linarith
      · rw [hshareX hKsub]
        set sl := slice ctx.F S K
        have h0n : ∅ ∉ sl := fun h =>
          ctx.no_triple_disjoint_quad hSF (by simpa using ((mem_slice_iff_union hKdS).1 h).2)
            hS hc hKdS.symm
        have hp1 : (sl.filter (·.card = 1)).card ≤ 3 := (card_le_card fun X hX =>
          mem_powersetCard.2 ⟨mem_powerset.1 (slice_subset_powerset ctx.F S K
            (mem_filter.1 hX).1), (mem_filter.1 hX).2⟩).trans
          (by rw [card_powersetCard, hS]; decide)
        rw [← sum_filter_add_sum_filter_not sl (·.card = 1)]
        have h1 : ∑ X ∈ sl.filter (·.card = 1), (4 * (X.card : ℤ) + (K.card : ℤ) - 10) =
            -2 * ((sl.filter (·.card = 1)).card : ℤ) := by
          rw [sum_congr rfl fun X hX => show (4 * (X.card : ℤ) + (K.card : ℤ) - 10) = -2 by
            rw [(mem_filter.1 hX).2, hc]; norm_num, sum_const, nsmul_eq_mul]; ring
        have hSm : S ∈ sl.filter (fun X => ¬ X.card = 1) :=
          mem_filter.2 ⟨ctx.slice_top_mem hKB hSF, by omega⟩
        have h2 : 6 ≤ ∑ X ∈ sl.filter (fun X => ¬ X.card = 1),
            (4 * (X.card : ℤ) + (K.card : ℤ) - 10) := by
          rw [← insert_erase hSm, sum_insert (notMem_erase _ _)]
          have hr : 0 ≤ ∑ X ∈ (sl.filter (fun X => ¬ X.card = 1)).erase S,
              (4 * (X.card : ℤ) + (K.card : ℤ) - 10) := sum_nonneg fun X hX => by
            obtain ⟨hXsl, hne1⟩ := mem_filter.1 (mem_of_mem_erase hX)
            have hpos : 1 ≤ X.card := card_pos.2 (nonempty_iff_ne_empty.2 fun h => h0n (h ▸ hXsl))
            rw [hc]; omega
          rw [hc] at hr ⊢; rw [hS]; norm_num at *; linarith
        have hp1z : ((sl.filter (·.card = 1)).card : ℤ) ≤ 3 := by exact_mod_cast hp1
        linarith
      · rw [hshare hKsub, hc, show (10 : ℤ) - ((5 : ℕ) : ℤ) = 5 by norm_num]
        linarith [l39_k5 hBlt hBne hBuc h7K]
      · rw [hshare hKsub, hc, show (10 : ℤ) - ((6 : ℕ) : ℤ) = 4 by norm_num]
        linarith [l39_k6 hBlt hBne hBuc h7K]
      · rw [hshare hKsub, hc, show (10 : ℤ) - ((7 : ℕ) : ℤ) = 3 by norm_num]
        linarith [l39_k7 hBlt hBne hBuc h7K]
    · rw [hshare hKsub, hc8, show (10 : ℤ) - ((8 : ℕ) : ℤ) = 2 by norm_num]
      linarith [l39_k8 hBlt hBne hBuc h7K]
  have hTop : 16 ≤ ctx.sliceShare S w (ground ctx.F \ S) :=
    (hk_ge (ground ctx.F \ S) (ctx.top_mem_bases S)).2 hUScard
  have hRest : ∀ K ∈ ctx.F.image (· \ S), K ≠ ∅ → K ≠ ground ctx.F \ S →
      K ∉ (∅ : Finset (Finset ℕ)) → 0 ≤ ctx.sliceShare S w K := fun K hKB hne0 hneT _ => by
    have hKsub := ctx.base_subset_sdiff hKB
    exact (hk_ge K hKB).1 (fun h => hne0 (card_eq_zero.1 h))
      (fun h => hneT (eq_of_subset_of_card_le hKsub (by omega)))
  have hsum := ctx.sum_bases_ge_of_partition hSU (by omega) w ∅ (cBad := 0) (by simp) hk0 hTop
    (by simp) hRest
  exact ctx.absurd_of_sliceShare_sum_nonneg hSU hwt_pos (by simp at hsum; omega)

/-- Every nonempty set in an 11-element counterexample has cardinality at least 4. -/
theorem four_le_card (ctx : BM11Ctx) {A : Finset ℕ} (hA : A ∈ ctx.F) (hne : A ≠ ∅) :
    4 ≤ A.card := by
  have h3 := ctx.three_le_card hA hne
  by_contra hlt
  exact ctx.no_triple hA (by omega)

/-! ### 6. Lemma 3.10: No 4-element set contained in a 5-element set -/

/-- **Bošnjak–Marković Lemma 3.10.** An 11-element counterexample contains no 4-element set
contained in a 5-element set. -/
theorem no_quad_subset_five (ctx : BM11Ctx) {A₁ A₂ : Finset ℕ}
    (hA₁ : A₁ ∈ ctx.F) (hA₂ : A₂ ∈ ctx.F) (hc₁ : A₁.card = 4) (hc₂ : A₂.card = 5)
    (hsub : A₁ ⊆ A₂) : False := by
  obtain ⟨e₀, he₀⟩ := card_eq_one.1
    (by rw [card_sdiff, inter_eq_left.2 hsub, hc₂, hc₁] : (A₂ \ A₁).card = 1)
  have heM : e₀ ∈ A₂ \ A₁ := he₀.symm ▸ mem_singleton_self e₀
  have he2 : e₀ ∈ A₂ := (mem_sdiff.1 heM).1; have hen1 : e₀ ∉ A₁ := (mem_sdiff.1 heM).2
  obtain ⟨d, hd⟩ := card_pos.1 (by omega : 0 < A₁.card)
  obtain ⟨a, b, c, hab, hac, hbc, hA1d⟩ := card_eq_three.1
    (by rw [card_erase_of_mem hd, hc₁] : (A₁.erase d).card = 3)
  have haM : a ∈ A₁.erase d := hA1d.symm ▸ by simp
  have hbM : b ∈ A₁.erase d := hA1d.symm ▸ by simp
  have hcM : c ∈ A₁.erase d := hA1d.symm ▸ by simp
  have had : a ≠ d := (mem_erase.1 haM).1; have ha1 : a ∈ A₁ := (mem_erase.1 haM).2
  have hbd : b ≠ d := (mem_erase.1 hbM).1; have hb1 : b ∈ A₁ := (mem_erase.1 hbM).2
  have hcd : c ≠ d := (mem_erase.1 hcM).1; have hc1 : c ∈ A₁ := (mem_erase.1 hcM).2
  have hae : a ≠ e₀ := fun h => hen1 (h ▸ ha1)
  have hbe : b ≠ e₀ := fun h => hen1 (h ▸ hb1)
  have hce : c ≠ e₀ := fun h => hen1 (h ▸ hc1)
  have hde : d ≠ e₀ := fun h => hen1 (h ▸ hd)
  have hA1eq : A₁ = {a, b, c, d} := by
    have hU := insert_erase hd; rw [hA1d] at hU
    ext x; rw [← hU]; simp only [mem_insert, mem_singleton]
    exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
      fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
  have hA2eq : A₂ = {a, b, c, d, e₀} := by
    have hU := union_sdiff_of_subset hsub; rw [he₀, hA1eq] at hU
    ext x; rw [← hU]; simp only [mem_union, mem_insert, mem_singleton]
    exact ⟨fun h => by rcases h with (rfl | rfl | rfl | rfl) | rfl <;> simp,
      fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp⟩
  let e : Fin 5 → ℕ := ![a, b, c, d, e₀]
  have he : Function.Injective e := by
    intro i j hij; fin_cases i <;> fin_cases j <;> dsimp [e] at hij <;>
      first | rfl | exact absurd hij (by tauto)
  set S : Finset ℕ := univ.image e
  have hSeq : S = A₂ := by
    rw [hA2eq]; ext x; simp only [S, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [e]
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
  have hS : S.card = 5 := hSeq ▸ hc₂
  have hSF : S ∈ ctx.F := hSeq ▸ hA₂
  have hA1S : A₁ ⊆ S := hSeq ▸ hsub
  have hSU : S ⊆ ground ctx.F := subset_ground hSF
  have hUScard : (ground ctx.F \ S).card = 6 := by
    rw [card_sdiff, inter_eq_left.2 hSU, ctx.ground_card, hS]
  let wS : Fin 5 → ℕ := ![2, 2, 2, 2, 2]
  let w := mkWeight e wS 1
  have hwt : ∀ s : Finset (Fin 5), wt_l310 (encFin s) = ∑ i ∈ s, wS i :=
    Vaughan.sum_fin_eq_wt5 2 2 2 2 2
  have htotW : (∑ i : Fin 5, wS i) + (11 - 5) * 1 = 16 := by decide
  have hwt_pos : 0 < ∑ x ∈ ground ctx.F, w x := by
    rw [ctx.sum_mkWeight_ground he hSU wS 1, htotW]; omega
  have hcode1 : encFin (pullFin e A₁) = 15 := by
    have : A₁ = ({0, 1, 2, 3} : Finset (Fin 5)).image e := by rw [hA1eq]; ext x; simp [e]
    rw [this, encFin_pullFin_image he]; decide
  have hcode2 : encFin (pullFin e S) = 31 := by
    have : S = (univ : Finset (Fin 5)).image e := rfl
    rw [this, encFin_pullFin_image he]; decide
  have hcl15 : ∀ K, ∀ x ∈ ctx.sliceCodes e K, Nat.lor x 15 ∈ ctx.sliceCodes e K := fun K =>
    hcode1 ▸ ctx.sliceCodes_closed_of_mem e K hA₁ hA1S
  have hcl31 : ∀ K, ∀ x ∈ ctx.sliceCodes e K, Nat.lor x 31 ∈ ctx.sliceCodes e K := fun K =>
    hcode2 ▸ ctx.sliceCodes_closed_of_mem e K hSF subset_rfl
  have hshare : ∀ {K}, K ⊆ ground ctx.F \ S →
      ctx.sliceShare S w K =
        2 * ∑ x ∈ ctx.sliceCodes e K, ((wt_l310 x : ℤ) - (8 - (K.card : ℤ))) := by
    intro K hK
    rw [ctx.sliceShare_eq_codes_sum he hSU wS 1 hK hwt, htotW]
    conv_rhs => rw [mul_sum]
    exact sum_congr rfl fun x _ => by push_cast; ring
  have hshareX : ∀ {K}, K ⊆ ground ctx.F \ S →
      ctx.sliceShare S w K =
        2 * ∑ X ∈ slice ctx.F S K, (2 * (X.card : ℤ) + (K.card : ℤ) - 8) := by
    intro K hK; rw [ctx.sliceShare_eq_sum hSU w hK]
    conv_rhs => rw [mul_sum]
    have htot := ctx.sum_mkWeight_ground he hSU wS 1; rw [htotW] at htot
    refine sum_congr rfl fun X hX => ?_
    have hXS := mem_powerset.1 (slice_subset_powerset ctx.F S K hX)
    have hXw : ∑ x ∈ X, (w x : ℤ) = 2 * (X.card : ℤ) := by
      have h2 : ∀ x ∈ X, (w x : ℤ) = 2 := fun x hx => by
        obtain ⟨i, -, rfl⟩ := mem_image.1 (hXS hx)
        simp only [w, mkWeight_apply he wS 1 i, wS]; fin_cases i <;> rfl
      rw [sum_congr rfl h2, sum_const, nsmul_eq_mul]; ring
    have hKw : ∑ x ∈ K, (w x : ℤ) = (K.card : ℤ) := by
      have h1 : ∀ x ∈ K, (w x : ℤ) = 1 := fun x hx => by
        simp [w, mkWeight_outside wS 1 (mem_sdiff.1 (hK hx)).2]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]; ring
    have hUw : ∑ x ∈ ground ctx.F, (w x : ℤ) = 16 := by rw [← Nat.cast_sum, htot]; rfl
    rw [hXw, hKw, hUw]; ring
  have hk0 : -16 ≤ ctx.sliceShare S w ∅ := by
    rw [hshareX (empty_subset _)]
    have hd0 : Disjoint (∅ : Finset ℕ) S := disjoint_empty_left S
    have h0m : ∅ ∈ slice ctx.F S ∅ :=
      (mem_slice_iff_union hd0).2 ⟨empty_subset S, by simpa using ctx.empty_mem⟩
    rw [← insert_erase h0m, sum_insert (notMem_erase _ _)]
    have hrest : 0 ≤ ∑ X ∈ (slice ctx.F S ∅).erase ∅,
        (2 * (X.card : ℤ) + ((∅ : Finset ℕ).card : ℤ) - 8) := sum_nonneg fun X hX => by
      have hne0 := (mem_erase.1 hX).1
      have hXF : X ∈ ctx.F := by simpa using ((mem_slice_iff_union hd0).1 (mem_erase.1 hX).2).2
      have := ctx.four_le_card hXF hne0; simp; omega
    simp only [card_empty, Nat.cast_zero, add_zero] at hrest ⊢; linarith
  have hk_ge : ∀ K ∈ ctx.F.image (· \ S),
      (K.card ≠ 0 → K.card ≠ 6 → 0 ≤ ctx.sliceShare S w K) ∧
      (K.card = 6 → 16 ≤ ctx.sliceShare S w K) := by
    intro K hKB
    have hKsub := ctx.base_subset_sdiff hKB
    have hKdS : Disjoint K S := disjoint_sdiff.symm.mono_left hKsub
    have hKle6 : K.card ≤ 6 := (card_le_card hKsub).trans hUScard.le
    have hBlt := ctx.sliceCodes_lt e K; have hBne := ctx.sliceCodes_nonempty e hKB
    have hBuc := ctx.sliceCodes_unionClosed e K; have h15K := hcl15 K; have h31K := hcl31 K
    refine ⟨fun hne0 hne6 => ?_, fun hc6 => ?_⟩
    · rcases (show K.card = 1 ∨ K.card = 2 ∨ K.card = 3 ∨ K.card = 4 ∨ K.card = 5 by omega) with
        hc | hc | hc | hc | hc
      · rw [hshareX hKsub]
        set sl := slice ctx.F S K
        have hXge3 : ∀ X ∈ sl, 3 ≤ X.card := fun X hX => by
          obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 hX
          have hcU : (X ∪ K).card = X.card + 1 := by
            rw [card_union_of_disjoint (hKdS.symm.mono_left hXS), hc]
          have := ctx.four_le_card hXKF (fun h => by
            have := congrArg Finset.card h; rw [hcU, card_empty] at this; omega)
          omega
        have hp3le2 : (sl.filter (·.card = 3)).card ≤ 2 := by
          by_contra hgt
          obtain ⟨T, hTs, hTc⟩ := exists_subset_card_eq
            (by omega : 3 ≤ (sl.filter (·.card = 3)).card)
          obtain ⟨X, Y, Z, hXY, hXZ, hYZ, rfl⟩ := card_eq_three.1 hTc
          have hX := mem_filter.1 (hTs (by simp : X ∈ ({X, Y, Z} : Finset (Finset ℕ))))
          have hY := mem_filter.1 (hTs (by simp : Y ∈ ({X, Y, Z} : Finset (Finset ℕ))))
          have hZ := mem_filter.1 (hTs (by simp : Z ∈ ({X, Y, Z} : Finset (Finset ℕ))))
          have hi1 : ∀ {P Q}, P ∈ sl.filter (·.card = 3) → Q ∈ sl.filter (·.card = 3) → P ≠ Q →
              (P ∩ Q).card ≤ 1 := fun {P Q} hP hQ hPQ => by
            obtain ⟨hPS, hPKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hP).1
            obtain ⟨hQS, hQKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hQ).1
            have hdP := hKdS.symm.mono_left hPS; have hdQ := hKdS.symm.mono_left hQS
            have hneq : P ∪ K ≠ Q ∪ K := fun h => hPQ (by
              have := congrArg (· \ K) h
              simpa [union_sdiff_cancel_right hdP, union_sdiff_cancel_right hdQ] using this)
            have hi := ctx.card_inter_quads_le_two hPKF hQKF hneq
              (by rw [card_union_of_disjoint hdP, (mem_filter.1 hP).2, hc])
              (by rw [card_union_of_disjoint hdQ, (mem_filter.1 hQ).2, hc])
            have hEq : (P ∪ K) ∩ (Q ∪ K) = (P ∩ Q) ∪ K := (inter_union_distrib_right P Q K).symm
            rw [hEq, card_union_of_disjoint (hdP.mono_left inter_subset_left), hc] at hi; omega
          have hXYi := hi1 (mem_filter.2 hX) (mem_filter.2 hY) hXY
          have hXZi := hi1 (mem_filter.2 hX) (mem_filter.2 hZ) hXZ
          have hYZi := hi1 (mem_filter.2 hY) (mem_filter.2 hZ) hYZ
          have hXYU : X ∪ Y = S := eq_of_subset_of_card_le
            (union_subset (mem_powerset.1 (slice_subset_powerset ctx.F S K hX.1))
              (mem_powerset.1 (slice_subset_powerset ctx.F S K hY.1)))
            (by have := card_union_add_card_inter X Y; omega)
          have hZsub : Z ⊆ (Z ∩ X) ∪ (Z ∩ Y) := fun t ht => by
            have := hXYU ▸ mem_powerset.1 (slice_subset_powerset ctx.F S K hZ.1) ht
            rcases mem_union.1 this with h | h
            · exact mem_union_left _ (mem_inter.2 ⟨ht, h⟩)
            · exact mem_union_right _ (mem_inter.2 ⟨ht, h⟩)
          have := (card_le_card hZsub).trans (card_union_le _ _)
          rw [inter_comm Z X, inter_comm Z Y] at this; omega
        rw [← sum_filter_add_sum_filter_not sl (·.card = 3)]
        have h1 : ∑ X ∈ sl.filter (·.card = 3), (2 * (X.card : ℤ) + (K.card : ℤ) - 8) =
            -((sl.filter (·.card = 3)).card : ℤ) := by
          rw [sum_congr rfl fun X hX => show (2 * (X.card : ℤ) + (K.card : ℤ) - 8) = -1 by
            rw [(mem_filter.1 hX).2, hc]; norm_num, sum_const, nsmul_eq_mul]; ring
        have hSm : S ∈ sl.filter (fun X => ¬ X.card = 3) :=
          mem_filter.2 ⟨ctx.slice_top_mem hKB hSF, by omega⟩
        have h2 : 3 ≤ ∑ X ∈ sl.filter (fun X => ¬ X.card = 3),
            (2 * (X.card : ℤ) + (K.card : ℤ) - 8) := by
          rw [← insert_erase hSm, sum_insert (notMem_erase _ _)]
          have hr : 0 ≤ ∑ X ∈ (sl.filter (fun X => ¬ X.card = 3)).erase S,
              (2 * (X.card : ℤ) + (K.card : ℤ) - 8) := sum_nonneg fun X hX => by
            obtain ⟨hXsl, hne3⟩ := mem_filter.1 (mem_of_mem_erase hX)
            have := hXge3 X hXsl; rw [hc]; omega
          rw [hc] at hr ⊢; rw [hS]; norm_num at *; linarith
        have hp3z : ((sl.filter (·.card = 3)).card : ℤ) ≤ 2 := by exact_mod_cast hp3le2
        linarith
      · rw [hshareX hKsub]
        set sl := slice ctx.F S K
        have hXge2 : ∀ X ∈ sl, 2 ≤ X.card := fun X hX => by
          obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 hX
          have hcU : (X ∪ K).card = X.card + 2 := by
            rw [card_union_of_disjoint (hKdS.symm.mono_left hXS), hc]
          have := ctx.four_le_card hXKF (fun h => by
            have := congrArg Finset.card h; rw [hcU, card_empty] at this; omega)
          omega
        have hB2disj : ((sl.filter (·.card = 2)) : Set (Finset ℕ)).PairwiseDisjoint id := by
          intro X hX Y hY hXY
          rw [Function.onFun, disjoint_iff_inter_eq_empty]
          by_contra hne; obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.2 hne
          dsimp only [id] at hu
          obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hX).1
          obtain ⟨hYS, hYKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hY).1
          have hdX := hKdS.symm.mono_left hXS; have hdY := hKdS.symm.mono_left hYS
          have hneq : X ∪ K ≠ Y ∪ K := fun h => hXY (by
            have := congrArg (· \ K) h
            simpa [union_sdiff_cancel_right hdX, union_sdiff_cancel_right hdY] using this)
          have hge3 : 3 ≤ ((X ∪ K) ∩ (Y ∪ K)).card := by
            have hEq : (X ∪ K) ∩ (Y ∪ K) = (X ∩ Y) ∪ K := (inter_union_distrib_right X Y K).symm
            rw [hEq, card_union_of_disjoint (hdX.mono_left inter_subset_left), hc]
            have := card_pos.2 ⟨u, hu⟩; omega
          exact absurd (ctx.card_inter_quads_le_two hXKF hYKF hneq
            (by rw [card_union_of_disjoint hdX, (mem_filter.1 hX).2, hc])
            (by rw [card_union_of_disjoint hdY, (mem_filter.1 hY).2, hc])) (by omega)
        have hp2le2 : (sl.filter (·.card = 2)).card ≤ 2 := by
          have hsum2 : ∑ X ∈ sl.filter (·.card = 2), X.card ≤ S.card :=
            sum_card_le_of_pairwiseDisjoint hB2disj fun X hX =>
              mem_powerset.1 (slice_subset_powerset ctx.F S K (mem_filter.1 hX).1)
          have hl : ∑ X ∈ sl.filter (·.card = 2), X.card = 2 * (sl.filter (·.card = 2)).card := by
            rw [sum_congr rfl fun X hX => (mem_filter.1 hX).2, sum_const, smul_eq_mul, mul_comm]
          omega
        rw [← sum_filter_add_sum_filter_not sl (·.card = 2)]
        have h1 : ∑ X ∈ sl.filter (·.card = 2), (2 * (X.card : ℤ) + (K.card : ℤ) - 8) =
            -2 * ((sl.filter (·.card = 2)).card : ℤ) := by
          rw [sum_congr rfl fun X hX => show (2 * (X.card : ℤ) + (K.card : ℤ) - 8) = -2 by
            rw [(mem_filter.1 hX).2, hc]; norm_num, sum_const, nsmul_eq_mul]; ring
        have hSm : S ∈ sl.filter (fun X => ¬ X.card = 2) :=
          mem_filter.2 ⟨ctx.slice_top_mem hKB hSF, by omega⟩
        have h2 : 4 ≤ ∑ X ∈ sl.filter (fun X => ¬ X.card = 2),
            (2 * (X.card : ℤ) + (K.card : ℤ) - 8) := by
          rw [← insert_erase hSm, sum_insert (notMem_erase _ _)]
          have hr : 0 ≤ ∑ X ∈ (sl.filter (fun X => ¬ X.card = 2)).erase S,
              (2 * (X.card : ℤ) + (K.card : ℤ) - 8) := sum_nonneg fun X hX => by
            obtain ⟨hXsl, hne2⟩ := mem_filter.1 (mem_of_mem_erase hX)
            have := hXge2 X hXsl; rw [hc]; omega
          rw [hc] at hr ⊢; rw [hS]; norm_num at *; linarith
        have hp2z : ((sl.filter (·.card = 2)).card : ℤ) ≤ 2 := by exact_mod_cast hp2le2
        linarith
      · rw [hshareX hKsub]
        set sl := slice ctx.F S K
        let p := fun i => (sl.filter (·.card = i)).card
        have hslSub := slice_subset_powerset ctx.F S K
        have hslUC := slice_unionClosed ctx.closed S K
        have hsumLev : ∑ X ∈ sl, (2 * (X.card : ℤ) + (K.card : ℤ) - 8) =
            -5 * (p 0 : ℤ) - 3 * (p 1 : ℤ) - (p 2 : ℤ) + (p 3 : ℤ) + 3 * (p 4 : ℤ) +
              5 * (p 5 : ℤ) := by
          have hlt : ∀ X ∈ sl, X.card ∈ range 6 := fun X hX => mem_range.2
            (by have := card_le_card (mem_powerset.1 (hslSub hX)); omega)
          rw [← sum_fiberwise_of_maps_to hlt]
          have hfib : ∀ i ∈ range 6, ∑ X ∈ sl.filter (·.card = i),
              (2 * (X.card : ℤ) + (K.card : ℤ) - 8) =
              ((sl.filter (·.card = i)).card : ℤ) * (2 * (i : ℤ) + (K.card : ℤ) - 8) :=
            fun i _ => by
              rw [sum_congr rfl fun X hX => by rw [(mem_filter.1 hX).2], sum_const, nsmul_eq_mul]
          rw [sum_congr rfl hfib, hc]; simp only [sum_range_succ, sum_range_zero, zero_add]
          dsimp only [p]; push_cast; ring
        have hp0 : p 0 = 0 := card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun X hX => by
          have h0 : X = ∅ := card_eq_zero.1 (mem_filter.1 hX).2
          have hKF : K ∈ ctx.F := by
            simpa [h0] using ((mem_slice_iff_union hKdS).1 (mem_filter.1 hX).1).2
          exact absurd (ctx.four_le_card hKF (fun h => by rw [h] at hc; simp at hc)) (by omega))
        have hp5 : p 5 = 1 := by
          have hEq : sl.filter (·.card = 5) = {S} := by
            ext X; simp only [mem_filter, mem_singleton]
            exact ⟨fun ⟨hX, hXc⟩ => eq_of_subset_of_card_le (mem_powerset.1 (hslSub hX)) (by omega),
              fun h => by rw [h]; exact ⟨ctx.slice_top_mem hKB hSF, hS⟩⟩
          dsimp only [p]; rw [hEq, card_singleton]
        have hp1 : p 1 ≤ 1 := by
          by_contra hgt
          obtain ⟨X, hX, Y, hY, hXY⟩ := one_lt_card.1 (by omega : 1 < p 1)
          obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hX).1
          obtain ⟨hYS, hYKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hY).1
          have hdX := hKdS.symm.mono_left hXS; have hdY := hKdS.symm.mono_left hYS
          have hneq : X ∪ K ≠ Y ∪ K := fun h => hXY (by
            have := congrArg (· \ K) h
            simpa [union_sdiff_cancel_right hdX, union_sdiff_cancel_right hdY] using this)
          have hge3 : 3 ≤ ((X ∪ K) ∩ (Y ∪ K)).card := (by omega : 3 ≤ K.card).trans
            (card_le_card (subset_inter subset_union_right subset_union_right))
          exact absurd (ctx.card_inter_quads_le_two hXKF hYKF hneq
            (by rw [card_union_of_disjoint hdX, (mem_filter.1 hX).2, hc])
            (by rw [card_union_of_disjoint hdY, (mem_filter.1 hY).2, hc])) (by omega)
        have h3p2 : 3 * p 2 ≤ 2 * p 3 + 10 := by
          have h := level_succ_bound hslSub hslUC (k := 2) (by omega)
          rw [hS] at h; change (5 - 2) * p 2 ≤ 2 * p 3 + Nat.choose 5 3 at h
          rw [show Nat.choose 5 3 = 10 by rfl] at h; omega
        have hp3le10 : p 3 ≤ 10 := (card_le_card fun X hX =>
          mem_powersetCard.2 ⟨mem_powerset.1 (hslSub (mem_filter.1 hX).1),
            (mem_filter.1 hX).2⟩).trans (by rw [card_powersetCard, hS]; decide)
        rw [hsumLev, hp0, hp5]
        by_cases hp2_2 : p 2 ≤ 2
        · dsimp only [p] at *; omega
        · have hp4_1 : 1 ≤ p 4 := by
            by_cases hex : ∃ X ∈ sl.filter (·.card = 2), e₀ ∉ X
            · obtain ⟨X, hX, heX⟩ := hex
              have hXsub : X ⊆ A₁ := fun t ht => by
                have ht2 : t ∈ A₂ := hSeq ▸ mem_powerset.1 (hslSub (mem_filter.1 hX).1) ht
                have htU : t ∈ A₁ ∪ (A₂ \ A₁) := (union_sdiff_of_subset hsub).symm ▸ ht2
                exact (mem_union.1 htU).resolve_right fun h =>
                  heX ((mem_singleton.1 (he₀ ▸ h)) ▸ ht)
              have hA1m : A₁ ∈ sl := by
                simpa [union_eq_right.2 hXsub] using
                  slice_closed_with ctx.closed hA₁ hA1S (mem_filter.1 hX).1
              exact card_pos.2 ⟨A₁, mem_filter.2 ⟨hA1m, hc₁⟩⟩
            · push Not at hex
              obtain ⟨T, hTs, hTc⟩ := exists_subset_card_eq (by omega : 3 ≤ p 2)
              obtain ⟨X, Y, Z, hXY, hXZ, hYZ, rfl⟩ := card_eq_three.1 hTc
              have hX := hTs (by simp : X ∈ ({X, Y, Z} : Finset (Finset ℕ)))
              have hY := hTs (by simp : Y ∈ ({X, Y, Z} : Finset (Finset ℕ)))
              have hZ := hTs (by simp : Z ∈ ({X, Y, Z} : Finset (Finset ℕ)))
              have heX := hex X hX; have heY := hex Y hY; have heZ := hex Z hZ
              obtain ⟨x1, hx1⟩ := card_eq_one.1
                (by rw [card_erase_of_mem heX, (mem_filter.1 hX).2] : (X.erase e₀).card = 1)
              obtain ⟨x2, hx2⟩ := card_eq_one.1
                (by rw [card_erase_of_mem heY, (mem_filter.1 hY).2] : (Y.erase e₀).card = 1)
              obtain ⟨x3, hx3⟩ := card_eq_one.1
                (by rw [card_erase_of_mem heZ, (mem_filter.1 hZ).2] : (Z.erase e₀).card = 1)
              have hXeq : X = {e₀, x1} := by rw [← insert_erase heX, hx1]
              have hYeq : Y = {e₀, x2} := by rw [← insert_erase heY, hx2]
              have hZeq : Z = {e₀, x3} := by rw [← insert_erase heZ, hx3]
              have hx1n : x1 ≠ e₀ := (mem_erase.1 (hx1.symm ▸ mem_singleton_self x1)).1
              have hx2n : x2 ≠ e₀ := (mem_erase.1 (hx2.symm ▸ mem_singleton_self x2)).1
              have hx3n : x3 ≠ e₀ := (mem_erase.1 (hx3.symm ▸ mem_singleton_self x3)).1
              have h12 : x1 ≠ x2 := fun h => hXY (by rw [hXeq, hYeq, h])
              have h13 : x1 ≠ x3 := fun h => hXZ (by rw [hXeq, hZeq, h])
              have h23 : x2 ≠ x3 := fun h => hYZ (by rw [hYeq, hZeq, h])
              have hUeq : X ∪ Y ∪ Z = {e₀, x1, x2, x3} := by
                rw [hXeq, hYeq, hZeq]; ext t; simp only [mem_union, mem_insert, mem_singleton]
                exact ⟨fun h => by rcases h with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl) <;> simp,
                  fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
              have hc4 : (X ∪ Y ∪ Z).card = 4 := by
                rw [hUeq, card_insert_of_notMem (by simp [hx1n.symm, hx2n.symm, hx3n.symm]),
                  card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
              exact card_pos.2 ⟨X ∪ Y ∪ Z, mem_filter.2
                ⟨hslUC _ (hslUC _ (mem_filter.1 hX).1 _ (mem_filter.1 hY).1) _
                  (mem_filter.1 hZ).1, hc4⟩⟩
          have hp2_bound : p 2 ≤ p 3 + 3 := by omega
          dsimp only [p] at *; omega
      · rw [hshare hKsub, hc, show (8 : ℤ) - ((4 : ℕ) : ℤ) = 4 by norm_num]
        linarith [l310_k4 hBlt hBne hBuc h15K h31K]
      · rw [hshare hKsub, hc, show (8 : ℤ) - ((5 : ℕ) : ℤ) = 3 by norm_num]
        linarith [l310_k5 hBlt hBne hBuc h15K h31K]
    · rw [hshare hKsub, hc6, show (8 : ℤ) - ((6 : ℕ) : ℤ) = 2 by norm_num]
      linarith [l310_k6 hBlt hBne hBuc h15K h31K]
  have hTop : 16 ≤ ctx.sliceShare S w (ground ctx.F \ S) :=
    (hk_ge (ground ctx.F \ S) (ctx.top_mem_bases S)).2 hUScard
  have hRest : ∀ K ∈ ctx.F.image (· \ S), K ≠ ∅ → K ≠ ground ctx.F \ S →
      K ∉ (∅ : Finset (Finset ℕ)) → 0 ≤ ctx.sliceShare S w K := fun K hKB hne0 hneT _ => by
    have hKsub := ctx.base_subset_sdiff hKB
    exact (hk_ge K hKB).1 (fun h => hne0 (card_eq_zero.1 h))
      (fun h => hneT (eq_of_subset_of_card_le hKsub (by omega)))
  have hsum := ctx.sum_bases_ge_of_partition hSU (by omega) w ∅ (cBad := 0) (by simp) hk0 hTop
    (by simp) hRest
  exact ctx.absurd_of_sliceShare_sum_nonneg hSU hwt_pos (by simp at hsum; omega)

/-! ### 7. Lemma 3.11: No 4-element set -/

/-- **Bošnjak–Marković Lemma 3.11.** An 11-element counterexample contains no 4-element set. -/
theorem no_quad (ctx : BM11Ctx) {A : Finset ℕ} (hA : A ∈ ctx.F) (hc : A.card = 4) : False := by
  obtain ⟨d, hd⟩ := card_pos.1 (by omega : 0 < A.card)
  obtain ⟨a, b, c, hab, hac, hbc, hAd⟩ := card_eq_three.1
    (by rw [card_erase_of_mem hd, hc] : (A.erase d).card = 3)
  have haM : a ∈ A.erase d := hAd.symm ▸ by simp
  have hbM : b ∈ A.erase d := hAd.symm ▸ by simp
  have hcM : c ∈ A.erase d := hAd.symm ▸ by simp
  have had : a ≠ d := (mem_erase.1 haM).1
  have hbd : b ≠ d := (mem_erase.1 hbM).1
  have hcd : c ≠ d := (mem_erase.1 hcM).1
  have hAeq : A = {a, b, c, d} := by
    have hU := insert_erase hd; rw [hAd] at hU
    ext x; rw [← hU]; simp only [mem_insert, mem_singleton]
    exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
      fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
  let e : Fin 4 → ℕ := ![a, b, c, d]
  have he : Function.Injective e := by
    intro i j hij; fin_cases i <;> fin_cases j <;> dsimp [e] at hij <;>
      first | rfl | exact absurd hij (by tauto)
  set S : Finset ℕ := univ.image e
  have hSeq : S = A := by
    rw [hAeq]; ext x; simp only [S, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [e]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  have hS : S.card = 4 := hSeq ▸ hc
  have hSF : S ∈ ctx.F := hSeq ▸ hA
  have hSU : S ⊆ ground ctx.F := subset_ground hSF
  have hUScard : (ground ctx.F \ S).card = 7 := by
    rw [card_sdiff, inter_eq_left.2 hSU, ctx.ground_card, hS]
  let wS : Fin 4 → ℕ := ![5, 5, 5, 5]
  let w := mkWeight e wS 2
  have hwt : ∀ s : Finset (Fin 4), wt_l311 (encFin s) = ∑ i ∈ s, wS i :=
    Vaughan.sum_fin_eq_wt4 5 5 5 5
  have htotW : (∑ i : Fin 4, wS i) + (11 - 4) * 2 = 34 := by decide
  have hwt_pos : 0 < ∑ x ∈ ground ctx.F, w x := by
    rw [ctx.sum_mkWeight_ground he hSU wS 2, htotW]; omega
  have hcode : encFin (pullFin e S) = 15 := by
    have : S = (univ : Finset (Fin 4)).image e := rfl
    rw [this, encFin_pullFin_image he]; decide
  have hcl15 : ∀ K, ∀ x ∈ ctx.sliceCodes e K, Nat.lor x 15 ∈ ctx.sliceCodes e K := fun K =>
    hcode ▸ ctx.sliceCodes_closed_of_mem e K hSF subset_rfl
  have hshare : ∀ {K}, K ⊆ ground ctx.F \ S →
      ctx.sliceShare S w K =
        2 * ∑ x ∈ ctx.sliceCodes e K, ((wt_l311 x : ℤ) - (17 - 2 * (K.card : ℤ))) := by
    intro K hK
    rw [ctx.sliceShare_eq_codes_sum he hSU wS 2 hK hwt, htotW]
    conv_rhs => rw [mul_sum]
    exact sum_congr rfl fun x _ => by push_cast; ring
  have hshareX : ∀ {K}, K ⊆ ground ctx.F \ S →
      ctx.sliceShare S w K =
        2 * ∑ X ∈ slice ctx.F S K, (5 * (X.card : ℤ) + 2 * (K.card : ℤ) - 17) := by
    intro K hK; rw [ctx.sliceShare_eq_sum hSU w hK]
    conv_rhs => rw [mul_sum]
    have htot := ctx.sum_mkWeight_ground he hSU wS 2; rw [htotW] at htot
    refine sum_congr rfl fun X hX => ?_
    have hXS := mem_powerset.1 (slice_subset_powerset ctx.F S K hX)
    have hXw : ∑ x ∈ X, (w x : ℤ) = 5 * (X.card : ℤ) := by
      have h5 : ∀ x ∈ X, (w x : ℤ) = 5 := fun x hx => by
        obtain ⟨i, -, rfl⟩ := mem_image.1 (hXS hx)
        simp only [w, mkWeight_apply he wS 2 i, wS]; fin_cases i <;> rfl
      rw [sum_congr rfl h5, sum_const, nsmul_eq_mul]; ring
    have hKw : ∑ x ∈ K, (w x : ℤ) = 2 * (K.card : ℤ) := by
      have h2 : ∀ x ∈ K, (w x : ℤ) = 2 := fun x hx => by
        simp [w, mkWeight_outside wS 2 (mem_sdiff.1 (hK hx)).2]
      rw [sum_congr rfl h2, sum_const, nsmul_eq_mul]; ring
    have hUw : ∑ x ∈ ground ctx.F, (w x : ℤ) = 34 := by rw [← Nat.cast_sum, htot]; rfl
    rw [hXw, hKw, hUw]; ring
  have hk0 : -28 ≤ ctx.sliceShare S w ∅ := by
    rw [hshareX (empty_subset _)]
    have hd0 : Disjoint (∅ : Finset ℕ) S := disjoint_empty_left S
    have hEq : slice ctx.F S ∅ = {∅, S} := by
      ext X; rw [mem_slice_iff_union hd0]; simp only [mem_insert, mem_singleton, union_empty]
      constructor
      · rintro ⟨hXS, hXF⟩
        by_cases h0 : X = ∅
        · exact Or.inl h0
        · right; exact eq_of_subset_of_card_le hXS (by have := ctx.four_le_card hXF h0; omega)
      · rintro (rfl | rfl); exact ⟨empty_subset S, ctx.empty_mem⟩; exact ⟨subset_rfl, hSF⟩
    have h0nS : (∅ : Finset ℕ) ≠ S := fun h => by rw [← h] at hS; simp at hS
    rw [hEq, sum_pair h0nS]; simp [hS]
  have hk_ge : ∀ K ∈ ctx.F.image (· \ S),
      (K.card ≠ 0 → K.card ≠ 7 → 0 ≤ ctx.sliceShare S w K) ∧
      (K.card = 7 → 28 ≤ ctx.sliceShare S w K) := by
    intro K hKB
    have hKsub := ctx.base_subset_sdiff hKB
    have hKdS : Disjoint K S := disjoint_sdiff.symm.mono_left hKsub
    have hKle7 : K.card ≤ 7 := (card_le_card hKsub).trans hUScard.le
    have hBlt := ctx.sliceCodes_lt e K; have hBne := ctx.sliceCodes_nonempty e hKB
    have hBuc := ctx.sliceCodes_unionClosed e K; have h15K := hcl15 K
    refine ⟨fun hne0 hne7 => ?_, fun hc7 => ?_⟩
    · rcases (show K.card = 1 ∨ K.card = 2 ∨ K.card = 3 ∨ K.card = 4 ∨ K.card = 5 ∨ K.card = 6
        by omega) with hc | hc | hc | hc | hc | hc
      · rw [hshareX hKsub]; refine mul_nonneg (by norm_num) (sum_nonneg fun X hX => ?_)
        obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 hX
        have hcU : (X ∪ K).card = X.card + 1 := by
          rw [card_union_of_disjoint (hKdS.symm.mono_left hXS), hc]
        have := ctx.four_le_card hXKF (fun h => by
          have := congrArg Finset.card h; rw [hcU, card_empty] at this; omega)
        rw [hc]; omega
      · rw [hshareX hKsub]
        set sl := slice ctx.F S K
        have hXge2 : ∀ X ∈ sl, 2 ≤ X.card := fun X hX => by
          obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 hX
          have hcU : (X ∪ K).card = X.card + 2 := by
            rw [card_union_of_disjoint (hKdS.symm.mono_left hXS), hc]
          have := ctx.four_le_card hXKF (fun h => by
            have := congrArg Finset.card h; rw [hcU, card_empty] at this; omega)
          omega
        have hB2disj : ((sl.filter (·.card = 2)) : Set (Finset ℕ)).PairwiseDisjoint id := by
          intro X hX Y hY hXY
          rw [Function.onFun, disjoint_iff_inter_eq_empty]
          by_contra hne; obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.2 hne
          dsimp only [id] at hu
          obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hX).1
          obtain ⟨hYS, hYKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hY).1
          have hdX := hKdS.symm.mono_left hXS; have hdY := hKdS.symm.mono_left hYS
          have hneq : X ∪ K ≠ Y ∪ K := fun h => hXY (by
            have := congrArg (· \ K) h
            simpa [union_sdiff_cancel_right hdX, union_sdiff_cancel_right hdY] using this)
          have hge3 : 3 ≤ ((X ∪ K) ∩ (Y ∪ K)).card := by
            have hEq : (X ∪ K) ∩ (Y ∪ K) = (X ∩ Y) ∪ K := (inter_union_distrib_right X Y K).symm
            rw [hEq, card_union_of_disjoint (hdX.mono_left inter_subset_left), hc]
            have := card_pos.2 ⟨u, hu⟩; omega
          exact absurd (ctx.card_inter_quads_le_two hXKF hYKF hneq
            (by rw [card_union_of_disjoint hdX, (mem_filter.1 hX).2, hc])
            (by rw [card_union_of_disjoint hdY, (mem_filter.1 hY).2, hc])) (by omega)
        have hp2le2 : (sl.filter (·.card = 2)).card ≤ 2 := by
          have hsum2 : ∑ X ∈ sl.filter (·.card = 2), X.card ≤ S.card :=
            sum_card_le_of_pairwiseDisjoint hB2disj fun X hX =>
              mem_powerset.1 (slice_subset_powerset ctx.F S K (mem_filter.1 hX).1)
          have hl : ∑ X ∈ sl.filter (·.card = 2), X.card = 2 * (sl.filter (·.card = 2)).card := by
            rw [sum_congr rfl fun X hX => (mem_filter.1 hX).2, sum_const, smul_eq_mul, mul_comm]
          omega
        rw [← sum_filter_add_sum_filter_not sl (·.card = 2)]
        have h1 : ∑ X ∈ sl.filter (·.card = 2), (5 * (X.card : ℤ) + 2 * (K.card : ℤ) - 17) =
            -3 * ((sl.filter (·.card = 2)).card : ℤ) := by
          rw [sum_congr rfl fun X hX => show (5 * (X.card : ℤ) + 2 * (K.card : ℤ) - 17) = -3 by
            rw [(mem_filter.1 hX).2, hc]; norm_num, sum_const, nsmul_eq_mul]; ring
        have hSm : S ∈ sl.filter (fun X => ¬ X.card = 2) :=
          mem_filter.2 ⟨ctx.slice_top_mem hKB hSF, by omega⟩
        have h2 : 7 ≤ ∑ X ∈ sl.filter (fun X => ¬ X.card = 2),
            (5 * (X.card : ℤ) + 2 * (K.card : ℤ) - 17) := by
          rw [← insert_erase hSm, sum_insert (notMem_erase _ _)]
          have hr : 0 ≤ ∑ X ∈ (sl.filter (fun X => ¬ X.card = 2)).erase S,
              (5 * (X.card : ℤ) + 2 * (K.card : ℤ) - 17) := sum_nonneg fun X hX => by
            obtain ⟨hXsl, hne2⟩ := mem_filter.1 (mem_of_mem_erase hX)
            have := hXge2 X hXsl; rw [hc]; omega
          rw [hc] at hr ⊢; rw [hS]; norm_num at *; linarith
        have hp2z : ((sl.filter (·.card = 2)).card : ℤ) ≤ 2 := by exact_mod_cast hp2le2
        linarith
      · rw [hshareX hKsub]
        set sl := slice ctx.F S K
        let p := fun i => (sl.filter (·.card = i)).card
        have hslSub := slice_subset_powerset ctx.F S K
        have hslUC := slice_unionClosed ctx.closed S K
        have hsumLev : ∑ X ∈ sl, (5 * (X.card : ℤ) + 2 * (K.card : ℤ) - 17) =
            -11 * (p 0 : ℤ) - 6 * (p 1 : ℤ) - (p 2 : ℤ) + 4 * (p 3 : ℤ) + 9 * (p 4 : ℤ) := by
          have hlt : ∀ X ∈ sl, X.card ∈ range 5 := fun X hX => mem_range.2
            (by have := card_le_card (mem_powerset.1 (hslSub hX)); omega)
          rw [← sum_fiberwise_of_maps_to hlt]
          have hfib : ∀ i ∈ range 5, ∑ X ∈ sl.filter (·.card = i),
              (5 * (X.card : ℤ) + 2 * (K.card : ℤ) - 17) =
              ((sl.filter (·.card = i)).card : ℤ) * (5 * (i : ℤ) + 2 * (K.card : ℤ) - 17) :=
            fun i _ => by
              rw [sum_congr rfl fun X hX => by rw [(mem_filter.1 hX).2], sum_const, nsmul_eq_mul]
          rw [sum_congr rfl hfib, hc]; simp only [sum_range_succ, sum_range_zero, zero_add]
          dsimp only [p]; push_cast; ring
        have hp0 : p 0 = 0 := card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun X hX => by
          have h0 : X = ∅ := card_eq_zero.1 (mem_filter.1 hX).2
          have hKF : K ∈ ctx.F := by
            simpa [h0] using ((mem_slice_iff_union hKdS).1 (mem_filter.1 hX).1).2
          exact absurd (ctx.four_le_card hKF (fun h => by rw [h] at hc; simp at hc)) (by omega))
        have hp4 : p 4 = 1 := by
          have hEq : sl.filter (·.card = 4) = {S} := by
            ext X; simp only [mem_filter, mem_singleton]
            exact ⟨fun ⟨hX, hXc⟩ => eq_of_subset_of_card_le (mem_powerset.1 (hslSub hX)) (by omega),
              fun h => by rw [h]; exact ⟨ctx.slice_top_mem hKB hSF, hS⟩⟩
          dsimp only [p]; rw [hEq, card_singleton]
        have hp1 : p 1 ≤ 1 := by
          by_contra hgt
          obtain ⟨X, hX, Y, hY, hXY⟩ := one_lt_card.1 (by omega : 1 < p 1)
          obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hX).1
          obtain ⟨hYS, hYKF⟩ := (mem_slice_iff_union hKdS).1 (mem_filter.1 hY).1
          have hdX := hKdS.symm.mono_left hXS; have hdY := hKdS.symm.mono_left hYS
          have hneq : X ∪ K ≠ Y ∪ K := fun h => hXY (by
            have := congrArg (· \ K) h
            simpa [union_sdiff_cancel_right hdX, union_sdiff_cancel_right hdY] using this)
          have hge3 : 3 ≤ ((X ∪ K) ∩ (Y ∪ K)).card := (by omega : 3 ≤ K.card).trans
            (card_le_card (subset_inter subset_union_right subset_union_right))
          exact absurd (ctx.card_inter_quads_le_two hXKF hYKF hneq
            (by rw [card_union_of_disjoint hdX, (mem_filter.1 hX).2, hc])
            (by rw [card_union_of_disjoint hdY, (mem_filter.1 hY).2, hc])) (by omega)
        have h2p2 : p 2 ≤ p 3 + 2 := by
          have h := level_succ_bound hslSub hslUC (k := 2) (by omega)
          rw [hS] at h; change (4 - 2) * p 2 ≤ 2 * p 3 + Nat.choose 4 3 at h
          rw [show Nat.choose 4 3 = 4 by rfl] at h; omega
        have hp2le6 : p 2 ≤ 6 := (card_le_card fun X hX =>
          mem_powersetCard.2 ⟨mem_powerset.1 (hslSub (mem_filter.1 hX).1),
            (mem_filter.1 hX).2⟩).trans (by rw [card_powersetCard, hS]; decide)
        rw [hsumLev, hp0, hp4]; dsimp only [p] at *; omega
      · by_cases hKF : K ∈ ctx.F
        · rw [hshareX hKsub]
          set sl := slice ctx.F S K
          have hp1_0 : ∀ X ∈ sl, X.card ≠ 1 := fun X hX h1 => by
            obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 hX
            exact ctx.no_quad_subset_five hKF hXKF hc
              (by rw [card_union_of_disjoint (hKdS.symm.mono_left hXS), h1, hc]) subset_union_right
          have hSm : S ∈ sl := ctx.slice_top_mem hKB hSF
          have h0nS : (∅ : Finset ℕ) ≠ S := fun h => by rw [← h] at hS; simp at hS
          rw [← insert_erase hSm, sum_insert (notMem_erase _ _)]
          have hrest : -9 ≤ ∑ X ∈ sl.erase S, (5 * (X.card : ℤ) + 2 * (K.card : ℤ) - 17) := by
            by_cases h0m : (∅ : Finset ℕ) ∈ sl.erase S
            · rw [← insert_erase h0m, sum_insert (notMem_erase _ _)]
              have hr : 0 ≤ ∑ X ∈ (sl.erase S).erase ∅,
                  (5 * (X.card : ℤ) + 2 * (K.card : ℤ) - 17) := sum_nonneg fun X hX => by
                have hne0 := (mem_erase.1 hX).1
                have hXsl := (mem_erase.1 (mem_erase.1 hX).2).2
                have hpos : 1 ≤ X.card := card_pos.2 (nonempty_iff_ne_empty.2 hne0)
                have hne1 := hp1_0 X hXsl
                rw [hc]; omega
              rw [hc] at hr ⊢; simp only [card_empty, Nat.cast_zero]; norm_num at *; linarith
            · have hr : 0 ≤ ∑ X ∈ sl.erase S,
                  (5 * (X.card : ℤ) + 2 * (K.card : ℤ) - 17) := sum_nonneg fun X hX => by
                have hne0 : X ≠ ∅ := fun h => h0m (h ▸ hX)
                have hXsl := (mem_erase.1 hX).2
                have hpos : 1 ≤ X.card := card_pos.2 (nonempty_iff_ne_empty.2 hne0)
                have hne1 := hp1_0 X hXsl
                rw [hc]; omega
              linarith
          rw [hc] at hrest ⊢; rw [hS]; norm_num at *; linarith
        · rw [hshare hKsub, hc, show (17 : ℤ) - 2 * ((4 : ℕ) : ℤ) = 9 by norm_num]
          linarith [l311_k4_no0 hBlt hBne hBuc h15K
            (fun h0 => hKF ((ctx.zero_mem_sliceCodes_iff e hKdS).1 h0))]
      · rw [hshare hKsub, hc, show (17 : ℤ) - 2 * ((5 : ℕ) : ℤ) = 7 by norm_num]
        linarith [l311_k5 hBlt hBne hBuc h15K]
      · rw [hshare hKsub, hc, show (17 : ℤ) - 2 * ((6 : ℕ) : ℤ) = 5 by norm_num]
        linarith [l311_k6 hBlt hBne hBuc h15K]
    · rw [hshareX hKsub]
      set sl := slice ctx.F S K
      have hSm : S ∈ sl := ctx.slice_top_mem hKB hSF
      rw [← insert_erase hSm, sum_insert (notMem_erase _ _)]
      have hrest : -3 ≤ ∑ X ∈ sl.erase S, (5 * (X.card : ℤ) + 2 * (K.card : ℤ) - 17) := by
        by_cases h0m : (∅ : Finset ℕ) ∈ sl.erase S
        · rw [← insert_erase h0m, sum_insert (notMem_erase _ _)]
          have hr : 0 ≤ ∑ X ∈ (sl.erase S).erase ∅,
              (5 * (X.card : ℤ) + 2 * (K.card : ℤ) - 17) := sum_nonneg fun X hX => by
            have hpos : 1 ≤ X.card := card_pos.2 (nonempty_iff_ne_empty.2 (mem_erase.1 hX).1)
            rw [hc7]; omega
          rw [hc7] at hr ⊢; simp only [card_empty, Nat.cast_zero]; norm_num at *; linarith
        · have hr : 0 ≤ ∑ X ∈ sl.erase S, (5 * (X.card : ℤ) + 2 * (K.card : ℤ) - 17) :=
            sum_nonneg fun X hX => by
              have hpos : 1 ≤ X.card := card_pos.2 (nonempty_iff_ne_empty.2 fun h => h0m (h ▸ hX))
              rw [hc7]; omega
          linarith
      rw [hc7] at hrest ⊢; rw [hS]; norm_num at *; linarith
  have hTop : 28 ≤ ctx.sliceShare S w (ground ctx.F \ S) :=
    (hk_ge (ground ctx.F \ S) (ctx.top_mem_bases S)).2 hUScard
  have hRest : ∀ K ∈ ctx.F.image (· \ S), K ≠ ∅ → K ≠ ground ctx.F \ S →
      K ∉ (∅ : Finset (Finset ℕ)) → 0 ≤ ctx.sliceShare S w K := fun K hKB hne0 hneT _ => by
    have hKsub := ctx.base_subset_sdiff hKB
    exact (hk_ge K hKB).1 (fun h => hne0 (card_eq_zero.1 h))
      (fun h => hneT (eq_of_subset_of_card_le hKsub (by omega)))
  have hsum := ctx.sum_bases_ge_of_partition hSU (by omega) w ∅ (cBad := 0) (by simp) hk0 hTop
    (by simp) hRest
  exact ctx.absurd_of_sliceShare_sum_nonneg hSU hwt_pos (by simp at hsum; omega)

/-- Every nonempty set in an 11-element counterexample has cardinality at least 5. -/
theorem five_le_card (ctx : BM11Ctx) {A : Finset ℕ} (hA : A ∈ ctx.F) (hne : A ≠ ∅) :
    5 ≤ A.card := by
  have h4 := ctx.four_le_card hA hne
  by_contra hlt
  exact ctx.no_quad hA (by omega)

/-! ### 8. Theorem 3.1: No 11-element counterexample exists -/

/-- **Bošnjak–Marković Theorem 3.1.** No union-closed counterexample on 11 elements exists. -/
theorem absurd (ctx : BM11Ctx) : False := by
  by_cases h5 : ∃ A ∈ ctx.F, A.card = 5
  · obtain ⟨A, hA, hc⟩ := h5
    obtain ⟨e₀, he₀⟩ := card_pos.1 (by omega : 0 < A.card)
    obtain ⟨d, hd⟩ := card_pos.1 (by rw [card_erase_of_mem he₀, hc]; omega : 0 < (A.erase e₀).card)
    obtain ⟨a, b, c, hab, hac, hbc, hA3⟩ := card_eq_three.1
      (by rw [card_erase_of_mem hd, card_erase_of_mem he₀, hc] :
        ((A.erase e₀).erase d).card = 3)
    have hde : d ≠ e₀ := (mem_erase.1 hd).1; have hdA : d ∈ A := (mem_erase.1 hd).2
    have haM : a ∈ (A.erase e₀).erase d := hA3.symm ▸ by simp
    have hbM : b ∈ (A.erase e₀).erase d := hA3.symm ▸ by simp
    have hcM : c ∈ (A.erase e₀).erase d := hA3.symm ▸ by simp
    have had : a ≠ d := (mem_erase.1 haM).1
    have hae : a ≠ e₀ := (mem_erase.1 (mem_erase.1 haM).2).1
    have hbd : b ≠ d := (mem_erase.1 hbM).1
    have hbe : b ≠ e₀ := (mem_erase.1 (mem_erase.1 hbM).2).1
    have hcd : c ≠ d := (mem_erase.1 hcM).1
    have hce : c ≠ e₀ := (mem_erase.1 (mem_erase.1 hcM).2).1
    have hAeq : A = {a, b, c, d, e₀} := by
      have h1 : insert d ((A.erase e₀).erase d) = A.erase e₀ := insert_erase hd
      have h2 : insert e₀ (A.erase e₀) = A := insert_erase he₀
      rw [hA3] at h1; rw [← h1] at h2
      ext x; rw [← h2]; simp only [mem_insert, mem_singleton]
      exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp,
        fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp⟩
    let e : Fin 5 → ℕ := ![a, b, c, d, e₀]
    have he : Function.Injective e := by
      intro i j hij; fin_cases i <;> fin_cases j <;> dsimp [e] at hij <;>
        first | rfl | exact _root_.absurd hij (by tauto)
    set S : Finset ℕ := univ.image e
    have hSeq : S = A := by
      rw [hAeq]; ext x; simp only [S, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [e]
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
    have hS : S.card = 5 := hSeq ▸ hc
    have hSF : S ∈ ctx.F := hSeq ▸ hA
    have hSU : S ⊆ ground ctx.F := subset_ground hSF
    have hUScard : (ground ctx.F \ S).card = 6 := by
      rw [card_sdiff, inter_eq_left.2 hSU, ctx.ground_card, hS]
    let wS : Fin 5 → ℕ := ![2, 2, 2, 2, 2]
    let w := mkWeight e wS 1
    have hwt : ∀ s : Finset (Fin 5), wt_l310 (encFin s) = ∑ i ∈ s, wS i :=
      Vaughan.sum_fin_eq_wt5 2 2 2 2 2
    have htotW : (∑ i : Fin 5, wS i) + (11 - 5) * 1 = 16 := by decide
    have hwt_pos : 0 < ∑ x ∈ ground ctx.F, w x := by
      rw [ctx.sum_mkWeight_ground he hSU wS 1, htotW]; omega
    have hcode : encFin (pullFin e S) = 31 := by
      have : S = (univ : Finset (Fin 5)).image e := rfl
      rw [this, encFin_pullFin_image he]; decide
    have hcl31 : ∀ K, ∀ x ∈ ctx.sliceCodes e K, Nat.lor x 31 ∈ ctx.sliceCodes e K := fun K =>
      hcode ▸ ctx.sliceCodes_closed_of_mem e K hSF subset_rfl
    have hshare : ∀ {K}, K ⊆ ground ctx.F \ S →
        ctx.sliceShare S w K =
          2 * ∑ x ∈ ctx.sliceCodes e K, ((wt_l310 x : ℤ) - (8 - (K.card : ℤ))) := by
      intro K hK
      rw [ctx.sliceShare_eq_codes_sum he hSU wS 1 hK hwt, htotW]
      conv_rhs => rw [mul_sum]
      exact sum_congr rfl fun x _ => by push_cast; ring
    have hshareX : ∀ {K}, K ⊆ ground ctx.F \ S →
        ctx.sliceShare S w K =
          2 * ∑ X ∈ slice ctx.F S K, (2 * (X.card : ℤ) + (K.card : ℤ) - 8) := by
      intro K hK; rw [ctx.sliceShare_eq_sum hSU w hK]
      conv_rhs => rw [mul_sum]
      have htot := ctx.sum_mkWeight_ground he hSU wS 1; rw [htotW] at htot
      refine sum_congr rfl fun X hX => ?_
      have hXS := mem_powerset.1 (slice_subset_powerset ctx.F S K hX)
      have hXw : ∑ x ∈ X, (w x : ℤ) = 2 * (X.card : ℤ) := by
        have h2 : ∀ x ∈ X, (w x : ℤ) = 2 := fun x hx => by
          obtain ⟨i, -, rfl⟩ := mem_image.1 (hXS hx)
          simp only [w, mkWeight_apply he wS 1 i, wS]; fin_cases i <;> rfl
        rw [sum_congr rfl h2, sum_const, nsmul_eq_mul]; ring
      have hKw : ∑ x ∈ K, (w x : ℤ) = (K.card : ℤ) := by
        have h1 : ∀ x ∈ K, (w x : ℤ) = 1 := fun x hx => by
          simp [w, mkWeight_outside wS 1 (mem_sdiff.1 (hK hx)).2]
        rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]; ring
      have hUw : ∑ x ∈ ground ctx.F, (w x : ℤ) = 16 := by rw [← Nat.cast_sum, htot]; rfl
      rw [hXw, hKw, hUw]; ring
    have hk0 : -12 ≤ ctx.sliceShare S w ∅ := by
      rw [hshareX (empty_subset _)]
      have hd0 : Disjoint (∅ : Finset ℕ) S := disjoint_empty_left S
      have hEq : slice ctx.F S ∅ = {∅, S} := by
        ext X; rw [mem_slice_iff_union hd0]; simp only [mem_insert, mem_singleton, union_empty]
        constructor
        · rintro ⟨hXS, hXF⟩
          by_cases h0 : X = ∅
          · exact Or.inl h0
          · right; exact eq_of_subset_of_card_le hXS (by have := ctx.five_le_card hXF h0; omega)
        · rintro (rfl | rfl); exact ⟨empty_subset S, ctx.empty_mem⟩; exact ⟨subset_rfl, hSF⟩
      have h0nS : (∅ : Finset ℕ) ≠ S := fun h => by rw [← h] at hS; simp at hS
      rw [hEq, sum_pair h0nS]; simp [hS]
    have hk_ge : ∀ K ∈ ctx.F.image (· \ S),
        (K.card ≠ 0 → K.card ≠ 6 → 0 ≤ ctx.sliceShare S w K) ∧
        (K.card = 6 → 12 ≤ ctx.sliceShare S w K) := by
      intro K hKB
      have hKsub := ctx.base_subset_sdiff hKB
      have hKdS : Disjoint K S := disjoint_sdiff.symm.mono_left hKsub
      have hKle6 : K.card ≤ 6 := (card_le_card hKsub).trans hUScard.le
      have hKdisj : ∀ i : Fin 5, e i ∉ K := fun i hi =>
        (mem_sdiff.1 (hKsub hi)).2 (mem_image.2 ⟨i, mem_univ i, rfl⟩)
      have hBlt := ctx.sliceCodes_lt e K; have hBne := ctx.sliceCodes_nonempty e hKB
      have hBuc := ctx.sliceCodes_unionClosed e K; have h31K := hcl31 K
      refine ⟨fun hne0 hne6 => ?_, fun hc6 => ?_⟩
      · rcases (show K.card = 1 ∨ K.card = 2 ∨ K.card = 3 ∨ K.card = 4 ∨ K.card = 5 by omega) with
          hc | hc | hc | hc | hc
        · rw [hshareX hKsub]; refine mul_nonneg (by norm_num) (sum_nonneg fun X hX => ?_)
          obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 hX
          have hcU : (X ∪ K).card = X.card + 1 := by
            rw [card_union_of_disjoint (hKdS.symm.mono_left hXS), hc]
          have := ctx.five_le_card hXKF (fun h => by
            have := congrArg Finset.card h; rw [hcU, card_empty] at this; omega)
          rw [hc]; omega
        · rw [hshareX hKsub]; refine mul_nonneg (by norm_num) (sum_nonneg fun X hX => ?_)
          obtain ⟨hXS, hXKF⟩ := (mem_slice_iff_union hKdS).1 hX
          have hcU : (X ∪ K).card = X.card + 2 := by
            rw [card_union_of_disjoint (hKdS.symm.mono_left hXS), hc]
          have := ctx.five_le_card hXKF (fun h => by
            have := congrArg Finset.card h; rw [hcU, card_empty] at this; omega)
          rw [hc]; omega
        · rw [hshare hKsub, hc, show (8 : ℤ) - ((3 : ℕ) : ℤ) = 5 by norm_num]
          have hforb : ∀ y ∈ [0, 1, 2, 4, 8, 16], y ∉ ctx.sliceCodes e K := by
            intro y hy hmem
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
            · have hKF := (ctx.zero_mem_sliceCodes_iff e hKdS).1 hmem
              exact _root_.absurd (ctx.five_le_card hKF (fun h => by rw [h] at hc; simp at hc))
                (by omega)
            · have hF := (ctx.pow2_mem_sliceCodes_iff he hKdS 0).1 hmem
              exact _root_.absurd (ctx.five_le_card hF (by simp))
                (by rw [card_insert_of_notMem (hKdisj 0), hc]; omega)
            · have hF := (ctx.pow2_mem_sliceCodes_iff he hKdS 1).1 hmem
              exact _root_.absurd (ctx.five_le_card hF (by simp))
                (by rw [card_insert_of_notMem (hKdisj 1), hc]; omega)
            · have hF := (ctx.pow2_mem_sliceCodes_iff he hKdS 2).1 hmem
              exact _root_.absurd (ctx.five_le_card hF (by simp))
                (by rw [card_insert_of_notMem (hKdisj 2), hc]; omega)
            · have hF := (ctx.pow2_mem_sliceCodes_iff he hKdS 3).1 hmem
              exact _root_.absurd (ctx.five_le_card hF (by simp))
                (by rw [card_insert_of_notMem (hKdisj 3), hc]; omega)
            · have hF := (ctx.pow2_mem_sliceCodes_iff he hKdS 4).1 hmem
              exact _root_.absurd (ctx.five_le_card hF (by simp))
                (by rw [card_insert_of_notMem (hKdisj 4), hc]; omega)
          linarith [thm31_k3 hBlt hBne hBuc h31K hforb]
        · rw [hshare hKsub, hc, show (8 : ℤ) - ((4 : ℕ) : ℤ) = 4 by norm_num]
          have hn0 : 0 ∉ ctx.sliceCodes e K := fun h0 =>
            _root_.absurd (ctx.five_le_card ((ctx.zero_mem_sliceCodes_iff e hKdS).1 h0)
              (fun h => by rw [h] at hc; simp at hc)) (by omega)
          linarith [thm31_k4 hBlt hBne hBuc h31K hn0]
        · rw [hshare hKsub, hc, show (8 : ℤ) - ((5 : ℕ) : ℤ) = 3 by norm_num]
          linarith [thm31_k5 hBlt hBne hBuc h31K]
      · rw [hshare hKsub, hc6, show (8 : ℤ) - ((6 : ℕ) : ℤ) = 2 by norm_num]
        linarith [thm31_k6 hBlt hBne hBuc h31K]
    have hTop : 12 ≤ ctx.sliceShare S w (ground ctx.F \ S) :=
      (hk_ge (ground ctx.F \ S) (ctx.top_mem_bases S)).2 hUScard
    have hRest : ∀ K ∈ ctx.F.image (· \ S), K ≠ ∅ → K ≠ ground ctx.F \ S →
        K ∉ (∅ : Finset (Finset ℕ)) → 0 ≤ ctx.sliceShare S w K := fun K hKB hne0 hneT _ => by
      have hKsub := ctx.base_subset_sdiff hKB
      exact (hk_ge K hKB).1 (fun h => hne0 (card_eq_zero.1 h))
        (fun h => hneT (eq_of_subset_of_card_le hKsub (by omega)))
    have hsum := ctx.sum_bases_ge_of_partition hSU (by omega) w ∅ (cBad := 0) (by simp) hk0 hTop
      (by simp) hRest
    exact ctx.absurd_of_sliceShare_sum_nonneg hSU hwt_pos (by simp at hsum; omega)
  · push Not at h5
    set U := ground ctx.F
    let w : ℕ → ℕ := fun _ => 1
    have htotW : ∑ x ∈ U, (w x : ℤ) = 11 := by
      simp only [w, Nat.cast_one, sum_const, nsmul_eq_mul, mul_one, U, ctx.ground_card]; rfl
    have hnonneg : 0 ≤ ∑ A ∈ ctx.F, (2 * ∑ x ∈ A, (w x : ℤ) - ∑ x ∈ U, (w x : ℤ)) := by
      have hUmem : U ∈ ctx.F := ctx.ground_mem
      have h0nU : (∅ : Finset ℕ) ≠ U := fun h => by
        have := ctx.ground_card; dsimp only [U] at h; rw [← h] at this; simp at this
      have h0m : (∅ : Finset ℕ) ∈ ctx.F.erase U := mem_erase.2 ⟨h0nU, ctx.empty_mem⟩
      rw [← insert_erase hUmem, sum_insert (notMem_erase _ _), ← insert_erase h0m,
        sum_insert (notMem_erase _ _)]
      have hrest : 0 ≤ ∑ A ∈ (ctx.F.erase U).erase ∅,
          (2 * ∑ x ∈ A, (w x : ℤ) - ∑ x ∈ U, (w x : ℤ)) := sum_nonneg fun A hA => by
        have hne0 := (mem_erase.1 hA).1
        have hAF := (mem_erase.1 (mem_erase.1 hA).2).2
        have hge5 := ctx.five_le_card hAF hne0
        have hne5 := h5 A hAF
        have hAsum : ∑ x ∈ A, (w x : ℤ) = (A.card : ℤ) := by simp [w]
        rw [hAsum, htotW]; omega
      have h0sum : ∑ x ∈ (∅ : Finset ℕ), (w x : ℤ) = 0 := by simp
      rw [htotW] at hrest ⊢; rw [h0sum]; linarith
    have hneg : ∑ A ∈ ctx.F, (2 * ∑ x ∈ A, (w x : ℤ) - ∑ x ∈ U, (w x : ℤ)) < 0 := by
      have hEq : ∑ A ∈ ctx.F, (2 * ∑ x ∈ A, (w x : ℤ) - ∑ x ∈ U, (w x : ℤ)) =
          ∑ x ∈ U, (w x : ℤ) * (2 * (freq ctx.F x : ℤ) - (ctx.F.card : ℤ)) := by
        rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        have hswap : ∑ A ∈ ctx.F, ∑ x ∈ A, (w x : ℤ) =
            ∑ x ∈ U, (w x : ℤ) * (freq ctx.F x : ℤ) := by
          have h1 : ∀ A ∈ ctx.F, ∑ x ∈ A, (w x : ℤ) =
              ∑ x ∈ U, if x ∈ A then (w x : ℤ) else 0 := fun A hA => by
            rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (subset_ground hA)]
          rw [sum_congr rfl h1, sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]; rfl
        rw [hswap, mul_sum, mul_sum]
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun x _ => by ring
      rw [hEq]
      exact sum_neg (fun x _ => by
        have := ctx.no_maj x; simp only [w, Nat.cast_one, one_mul]; omega)
        (card_pos.1 (by dsimp only [U]; rw [ctx.ground_card]; omega))
    omega

end BM11Ctx

end BM11

/-! ### 9. Bošnjak–Marković Theorem (`FranklEleven`) and `Counterexample.twelve_le_ground` -/

/-- The Bošnjak–Marković theorem (2008): every union-closed family on at most eleven points
containing a nonempty member has a point in at least half of its members. -/
def FranklEleven : Prop :=
  ∀ G : Finset (Finset ℕ), UnionClosed G → (∃ A ∈ G, A.Nonempty) → (ground G).card ≤ 11 →
    ∃ x, G.card ≤ 2 * freq G x

/-- **Bošnjak–Marković (2008), Theorem 3.1**: Frankl's union-closed sets conjecture holds for all
families on at most 11 elements. -/
theorem franklEleven : FranklEleven := by
  intro G hcl hne hcard
  exact BM11.exists_majority_of_le_eleven_of_eq_eleven (fun F hFcl hF0 hF11 => by
    by_contra hno; push Not at hno
    exact (BM11.BM11Ctx.mk F hFcl hF0 hF11 hno).absurd) hcl hne hcard

/-- Every counterexample to Frankl's conjecture has universe size at least 12. -/
theorem Counterexample.twelve_le_ground {h : ℕ} {F : Finset (Finset ℕ)}
    (hF : Counterexample h F) : 12 ≤ (ground F).card := by
  by_contra hlt
  have hle : (ground F).card ≤ 11 := by omega
  set F₀ : Finset (Finset ℕ) := insert ∅ F
  have h0n : (∅ : Finset ℕ) ∉ F := fun h0 => (hF.members ∅ h0).ne_empty rfl
  have hcl₀ : UnionClosed F₀ := by
    intro A hA B hB
    rcases mem_insert.1 hA with rfl | hAF <;> rcases mem_insert.1 hB with rfl | hBF
    · simp [F₀]
    · simpa [F₀] using mem_insert_of_mem hBF
    · simpa [F₀] using mem_insert_of_mem hAF
    · exact mem_insert_of_mem (hF.closed A hAF B hBF)
  have hne₀ : ∃ A ∈ F₀, A.Nonempty := by
    obtain ⟨A, hA⟩ := hF.nonempty
    exact ⟨A, mem_insert_of_mem hA, hF.members A hA⟩
  have hgr₀ : ground F₀ = ground F := by ext x; simp [F₀, mem_ground]
  obtain ⟨x, hx⟩ := franklEleven F₀ hcl₀ hne₀ (hgr₀ ▸ hle)
  have hfreq : freq F₀ x = freq F x := by
    unfold freq; congr 1
    ext A; simp only [F₀, mem_filter, mem_insert]
    exact ⟨fun ⟨hA, hxA⟩ => ⟨hA.resolve_left (fun h => by simp [h] at hxA), hxA⟩,
      fun ⟨hAF, hxA⟩ => ⟨Or.inr hAF, hxA⟩⟩
  have hcard₀ : F₀.card = F.card + 1 := card_insert_of_notMem h0n
  have hnm := hF.noMajority x
  omega

end FranklHeightSix
