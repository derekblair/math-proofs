import MathProofs.FranklHeightSix.Band.NestedGap
import MathProofs.FranklHeightSix.Band.OneOne

/-!
# Incomparable exceptional members with three-point complements

Let `E` and `E'` be incomparable extra members of a `TwoZero` pair, each missing three points.
At least one corresponding pair of rectangle sides is disjoint: otherwise a shared pair would
realize both exceptions. The two rectangle products therefore sum to at most `R²`. The uncapped
averaging bound gives `W ≤ 3R + 6`, while Vaughan's weight bound and the top's size give the
opposite inequality (`incomparable_three_absurd`). This is the size-three branch of
`s4/INCOMPARABLE.md` and `s5/S5-INCOMPARABLE.md`, with no finite check.

The resulting `SmallCrossFree` predicate strengthens `NestedGapSmall` by also excluding two
three-point incomparable complements. It is the exact residual condition after this branch.
-/

namespace FranklHeightSix

open Finset

open scoped PairCells

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}

namespace TwoZero

variable {x y : α} {E E' : Finset α} {k : ℕ}

/-- The rectangle of either incomparable exceptional member has that union. -/
theorem union_eq_incomparable (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hlarge : 3 ≤ (ground F \ E).card)
    {X Y : Finset α} (hX : X ∈ F₁₀) (hY : Y ∈ F₀₁)
    (hXE : X ⊆ E) (hYE : Y ⊆ E) : X ∪ Y = E := by
  have hm := union_mem_both hF hX hY
  rw [ht.both] at hm
  rcases mem_insert.1 hm with hE | hm
  · exact hE
  rcases mem_insert.1 hm with hE' | hstair
  · have hEE : E' ⊆ E := by rw [← hE']; exact union_subset hXE hYE
    exact (hinc.1 hEE).elim
  · have hsmall := ht.toBandPair.pair_le_two hF (by rw [ht.card_both hF]; omega) hX hstair
    rw [filter_not_mem_and] at hsmall
    have hmiss : ground F \ E ⊆ ground F \ (X ∪ Y) := by
      intro z hz
      obtain ⟨hzU, hzE⟩ := mem_sdiff.1 hz
      exact mem_sdiff.2 ⟨hzU, by rw [mem_union, not_or]; exact ⟨fun h => hzE (hXE h),
        fun h => hzE (hYE h)⟩⟩
    have := card_le_card hmiss
    omega

/-- In an incomparable pair, one pair of corresponding rectangle sides is disjoint: no member of
`P₁₀` lies inside both `E` and `E'`, or no member of `P₀₁` does. A shared `X` and a shared `Y`
would realize both `E` and `E'`. -/
theorem sides_disjoint_incomparable (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hlarge : 3 ≤ (ground F \ E).card)
    (hlarge' : 3 ≤ (ground F \ E').card) :
    Disjoint ((P₁₀).filter (fun A => A ⊆ E)) ((P₁₀).filter (fun A => A ⊆ E')) ∨
      Disjoint ((P₀₁).filter (fun A => A ⊆ E)) ((P₀₁).filter (fun A => A ⊆ E')) := by
  by_cases hX : Disjoint ((P₁₀).filter (fun A => A ⊆ E)) ((P₁₀).filter (fun A => A ⊆ E'))
  · exact Or.inl hX
  · refine Or.inr ?_
    by_contra hY
    have hsharedX : ∃ A, A ∈ (P₁₀).filter (fun A => A ⊆ E) ∧
        A ∈ (P₁₀).filter (fun A => A ⊆ E') := by
      by_contra hno
      push Not at hno
      exact hX (disjoint_left.2 fun A hA hA' => hno A hA hA')
    have hsharedY : ∃ A, A ∈ (P₀₁).filter (fun A => A ⊆ E) ∧
        A ∈ (P₀₁).filter (fun A => A ⊆ E') := by
      by_contra hno
      push Not at hno
      exact hY (disjoint_left.2 fun A hA hA' => hno A hA hA')
    obtain ⟨A, hA, hA'⟩ := hsharedX
    obtain ⟨B, hB, hB'⟩ := hsharedY
    have hU := ht.union_eq_incomparable hF hinc hlarge (mem_of_mem_erase (mem_filter.1 hA).1)
      (mem_of_mem_erase (mem_filter.1 hB).1) (mem_filter.1 hA).2 (mem_filter.1 hB).2
    have hU' := ht.swap.union_eq_incomparable hF ⟨hinc.2, hinc.1⟩ hlarge'
      (mem_of_mem_erase (mem_filter.1 hA').1) (mem_of_mem_erase (mem_filter.1 hB').1)
      (mem_filter.1 hA').2 (mem_filter.1 hB').2
    exact ht.ne_extra (hU.symm.trans hU')

/-- The product of the two rectangle sizes is at most `R²`. -/
theorem packing_incomparable (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hlarge : 3 ≤ (ground F \ E).card)
    (hlarge' : 3 ≤ (ground F \ E').card) {R : ℕ} (hR : R + 2 = (ground F).card + k) :
    ((P₁₀).filter (fun A => A ⊆ E)).card * ((P₀₁).filter (fun A => A ⊆ E)).card +
      ((P₁₀).filter (fun A => A ⊆ E')).card * ((P₀₁).filter (fun A => A ⊆ E')).card ≤ R * R := by
  have hdisj := ht.sides_disjoint_incomparable hF hinc hlarge hlarge'
  have hpack : (((P₁₀).filter (fun A => A ⊆ E)) ×ˢ ((P₀₁).filter (fun A => A ⊆ E))).card +
      (((P₁₀).filter (fun A => A ⊆ E')) ×ˢ ((P₀₁).filter (fun A => A ⊆ E'))).card ≤
        (P₁₀ ×ˢ P₀₁).card := by
    have hsub : (((P₁₀).filter (fun A => A ⊆ E)) ×ˢ ((P₀₁).filter (fun A => A ⊆ E))) ∪
        (((P₁₀).filter (fun A => A ⊆ E')) ×ˢ ((P₀₁).filter (fun A => A ⊆ E'))) ⊆ P₁₀ ×ˢ P₀₁ := by
      intro p hp
      rcases mem_union.1 hp with hp | hp
      · obtain ⟨h1, h2⟩ := mem_product.1 hp
        exact mem_product.2 ⟨(mem_filter.1 h1).1, (mem_filter.1 h2).1⟩
      · obtain ⟨h1, h2⟩ := mem_product.1 hp
        exact mem_product.2 ⟨(mem_filter.1 h1).1, (mem_filter.1 h2).1⟩
    have hdprod : Disjoint (((P₁₀).filter (fun A => A ⊆ E)) ×ˢ ((P₀₁).filter (fun A => A ⊆ E)))
        (((P₁₀).filter (fun A => A ⊆ E')) ×ˢ ((P₀₁).filter (fun A => A ⊆ E'))) := by
      rw [disjoint_left]
      intro p hp hp'
      obtain ⟨hp1, hp2⟩ := mem_product.1 hp
      obtain ⟨hp1', hp2'⟩ := mem_product.1 hp'
      rcases hdisj with hdisj | hdisj
      · exact (disjoint_left.1 hdisj) hp1 hp1'
      · exact (disjoint_left.1 hdisj) hp2 hp2'
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hdprod, card_product, card_product, card_product] at hc
    simpa only [card_product] using hc
  simpa only [card_product, ht.card_P10 hF hR, ht.card_P01 hF hR] using hpack

/-- The number of pairs in a product satisfying a predicate on both coordinates. -/
theorem sum_product_indicator (P Q : Finset (Finset α)) :
    ∑ p ∈ P ×ˢ Q, (if p.1 ⊆ E ∧ p.2 ⊆ E then 1 else 0) =
      (P.filter (fun A => A ⊆ E)).card * (Q.filter (fun A => A ⊆ E)).card := by
  simp only [sum_boole]
  rw [show (P ×ˢ Q).filter (fun p => p.1 ⊆ E ∧ p.2 ⊆ E) =
    P.filter (fun A => A ⊆ E) ×ˢ Q.filter (fun A => A ⊆ E) from
      filter_product (fun A => A ⊆ E) (fun A => A ⊆ E), card_product]
  rfl

/-- Twice the number of pairs in a product satisfying a predicate on both coordinates. -/
theorem sum_product_indicator_two (P Q : Finset (Finset α)) :
    ∑ p ∈ P ×ˢ Q, 2 * (if p.1 ⊆ E ∧ p.2 ⊆ E then 1 else 0) =
      2 * ((P.filter (fun A => A ⊆ E)).card * (Q.filter (fun A => A ⊆ E)).card) := by
  rw [← mul_sum]
  simp only [sum_boole]
  rw [show (P ×ˢ Q).filter (fun p => p.1 ⊆ E ∧ p.2 ⊆ E) =
    P.filter (fun A => A ⊆ E) ×ˢ Q.filter (fun A => A ⊆ E) from
      filter_product (fun A => A ⊆ E) (fun A => A ⊆ E), card_product]
  rfl

/-- Averaging over two incomparable exceptional rectangles. -/
theorem pair_sum_le_incomparable (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hlarge : 3 ≤ (ground F \ E).card)
    (hlarge' : 3 ≤ (ground F \ E').card) {P Q : Finset (Finset α)} (hP : P ⊆ F₁₀) (hQ : Q ⊆ F₀₁)
    {r : ℕ} (hPr : P.card = r) (hQr : Q.card = r) {V : Finset α} (hV : V ⊆ ground F) :
    ∑ p ∈ P ×ˢ Q, (V.filter (fun z => z ∉ p.1 ∧ z ∉ p.2)).card +
        2 * ((P.filter (fun A => A ⊆ E)).card * (Q.filter (fun A => A ⊆ E)).card +
          (P.filter (fun A => A ⊆ E')).card * (Q.filter (fun A => A ⊆ E')).card) ≤
      (ground F \ E).card * ((P.filter (fun A => A ⊆ E)).card *
          (Q.filter (fun A => A ⊆ E)).card) +
        (ground F \ E').card * ((P.filter (fun A => A ⊆ E')).card *
          (Q.filter (fun A => A ⊆ E')).card) + r * r * 2 := by
  have hs :
      (∑ p ∈ P ×ˢ Q, ((V.filter (fun z => z ∉ p.1 ∧ z ∉ p.2)).card +
        2 * (if p.1 ⊆ E ∧ p.2 ⊆ E then 1 else 0) +
          2 * (if p.1 ⊆ E' ∧ p.2 ⊆ E' then 1 else 0))) ≤
        ∑ p ∈ P ×ˢ Q, (2 + (ground F \ E).card *
          (if p.1 ⊆ E ∧ p.2 ⊆ E then 1 else 0) + (ground F \ E').card *
            (if p.1 ⊆ E' ∧ p.2 ⊆ E' then 1 else 0)) := by
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hp1, hp2⟩ := mem_product.1 hp
    by_cases hE : p.1 ⊆ E ∧ p.2 ⊆ E
    · have hU := ht.union_eq_incomparable hF hinc hlarge (hP hp1) (hQ hp2) hE.1 hE.2
      rw [filter_not_mem_and, hU]
      have hc : (V \ E).card ≤ (ground F \ E).card := by
        apply card_le_card
        intro z hz
        obtain ⟨hzV, hzE⟩ := mem_sdiff.1 hz
        exact mem_sdiff.2 ⟨hV hzV, hzE⟩
      have hE' : ¬(p.1 ⊆ E' ∧ p.2 ⊆ E') := by
        intro hE'
        have hU' := ht.swap.union_eq_incomparable hF ⟨hinc.2, hinc.1⟩ hlarge'
          (hP hp1) (hQ hp2) hE'.1 hE'.2
        exact ht.ne_extra (hU.symm.trans hU')
      simp only [hE, hE', and_true, ite_true, ite_false, mul_zero, mul_one, add_zero]
      omega
    · by_cases hE' : p.1 ⊆ E' ∧ p.2 ⊆ E'
      · have hU := ht.swap.union_eq_incomparable hF ⟨hinc.2, hinc.1⟩ hlarge'
          (hP hp1) (hQ hp2) hE'.1 hE'.2
        rw [filter_not_mem_and, hU]
        have hc : (V \ E').card ≤ (ground F \ E').card := by
          apply card_le_card
          intro z hz
          obtain ⟨hzV, hzE⟩ := mem_sdiff.1 hz
          exact mem_sdiff.2 ⟨hV hzV, hzE⟩
        simp only [hE, hE', and_true, ite_true, ite_false, mul_zero, mul_one, add_zero]
        omega
      · have hstair : p.1 ∪ p.2 ∈ stair F x y := by
          have hm := union_mem_both hF (hP hp1) (hQ hp2)
          rw [ht.both] at hm
          rcases mem_insert.1 hm with hE'' | hm
          · exact (hE ⟨by rw [← hE'']; exact subset_union_left,
              by rw [← hE'']; exact subset_union_right⟩).elim
          · rcases mem_insert.1 hm with hE''' | hstair
            · exact (hE' ⟨by rw [← hE''']; exact subset_union_left,
                by rw [← hE''']; exact subset_union_right⟩).elim
            · exact hstair
        have hmiss := ht.toBandPair.pair_le_two hF (by rw [ht.card_both hF]; omega) (hP hp1) hstair
        have hV2 : (V.filter (fun z => z ∉ p.1 ∧ z ∉ p.2)).card ≤ 2 := by
          refine (card_le_card ?_).trans hmiss
          intro z hz
          obtain ⟨hzV, hz1, hz2⟩ := mem_filter.1 hz
          exact mem_filter.2 ⟨hV hzV, hz1, hz2⟩
        simp only [hE, hE', ite_false, mul_zero, add_zero]
        omega
  have hI := sum_product_indicator_two (E := E) P Q
  have hI' := sum_product_indicator_two (E := E') P Q
  have hJ := sum_product_indicator (E := E) P Q
  have hJ' := sum_product_indicator (E := E') P Q
  have htwo : (∑ _p ∈ P ×ˢ Q, 2) = r * r * 2 := by
    simp only [sum_const, smul_eq_mul, card_product, hPr, hQr]
  have hmul : (∑ p ∈ P ×ˢ Q, (ground F \ E).card *
      (if p.1 ⊆ E ∧ p.2 ⊆ E then 1 else 0)) = (ground F \ E).card *
        ((P.filter (fun A => A ⊆ E)).card * (Q.filter (fun A => A ⊆ E)).card) := by
    rw [← mul_sum, hJ]
  have hmul' : (∑ p ∈ P ×ˢ Q, (ground F \ E').card *
      (if p.1 ⊆ E' ∧ p.2 ⊆ E' then 1 else 0)) = (ground F \ E').card *
        ((P.filter (fun A => A ⊆ E')).card * (Q.filter (fun A => A ⊆ E')).card) := by
    rw [← mul_sum, hJ']
  simp only [sum_add_distrib] at hs
  rw [hI, hI', htwo, hmul, hmul'] at hs
  nlinarith [hs]

/-- The uncapped averaging identity used by the incomparable case. -/
theorem avg_uncapped (ht : TwoZero F x y E E' k) (hF : IsMinimum h F) {R : ℕ}
    (hR : R + 2 = (ground F).card + k) (V : Finset α) :
    R * ∑ z ∈ V, freq F₀₀ z ≤
      ∑ p ∈ P₁₀ ×ˢ P₀₁, (V.filter (fun z => z ∉ p.1 ∧ z ∉ p.2)).card +
        R * ∑ z ∈ V, ((if z ∈ E then 0 else 1) + if z ∈ E' then 0 else 1) := by
  exact avg_sum (freq F₀₀) (fun z => (if z ∈ E then 0 else 1) + if z ∈ E' then 0 else 1)
    (ht.card_P10 hF hR) (ht.card_P01 hF hR) fun _ _ hz => ht.point hF hR hz

/-- The size-three incomparable rectangles give `W ≤ 3R + 6`. -/
theorem weight_le_three (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') {R : ℕ} (hR : R + 2 = (ground F).card + k) (hRpos : 0 < R)
    (hb : (ground F \ E).card = 3) (hc : (ground F \ E').card = 3) :
    ∑ z ∈ ground F, freq F₀₀ z ≤ 3 * R + 6 := by
  have havg := ht.avg_uncapped hF hR (ground F₀₀)
  rw [sum_freq_top] at havg
  have hpair := ht.pair_sum_le_incomparable hF hinc (by omega) (by omega)
    (erase_subset _ _) (erase_subset _ _) (ht.card_P10 hF hR) (ht.card_P01 hF hR)
    (V := ground F₀₀) ground_cell00_subset
  have hpack := ht.packing_incomparable hF hinc (by omega) (by omega) hR
  have he1 : (∑ z ∈ ground F₀₀, if z ∈ E then 0 else 1) = (ground F₀₀ \ E).card := by
    rw [sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_one, sdiff_eq_filter]
  have he1' : (∑ z ∈ ground F₀₀, if z ∈ E' then 0 else 1) = (ground F₀₀ \ E').card := by
    rw [sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_one, sdiff_eq_filter]
  have he : (∑ z ∈ ground F₀₀, ((if z ∈ E then 0 else 1) + if z ∈ E' then 0 else 1)) ≤ 6 := by
    rw [sum_add_distrib, he1, he1']
    have h1 := card_le_card (sdiff_subset_sdiff (ground_cell00_subset (F := F) (x := x) (y := y))
      (subset_refl E))
    have h2 := card_le_card (sdiff_subset_sdiff (ground_cell00_subset (F := F) (x := x) (y := y))
      (subset_refl E'))
    omega
  rw [hb, hc] at hpair
  refine Nat.le_of_mul_le_mul_left (c := R) ?_ hRpos
  have heR := Nat.mul_le_mul_left R he
  nlinarith [havg, hpair, hpack, heR]

/-- Two incomparable exceptional members cannot both have three-point complements. -/
theorem incomparable_three_absurd (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h13 : 13 ≤ (ground F).card)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E')
    (hb : (ground F \ E).card = 3) (hc : (ground F \ E').card = 3) : False := by
  obtain ⟨R, hR⟩ : ∃ R, R + 2 = (ground F).card + k := ⟨(ground F).card + k - 2, by omega⟩
  have hW := ht.weight_le_three hF hinc hR (by omega) hb hc
  have hV := hF.cell00_triple_weight (x := x) (y := y) htri (by rw [ht.c00]; omega)
  rw [ht.c00] at hV
  have h4 : 4 ≤ (ground F₀₀).card := four_le_card_ground
    (fun D hD => hF.counterexample.three_le_card (mem_filter.1 hD).1) (by rw [ht.c00]; omega)
  rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;> omega

end TwoZero

/-- The remaining two-extra configurations: nested gap at most four, or incomparable with at
least one complement of size different from three. -/
def SmallCrossFree (F : Finset (Finset α)) (E E' : Finset α) : Prop :=
  TwoZero.NestedGapSmall E E' ∧
    ((ground F \ E).card = 3 → (ground F \ E').card ≠ 3)

namespace TwoZero

/-- Every `TwoZero` pair satisfies the strengthened residual side condition. -/
theorem smallCrossFree (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h13 : 13 ≤ (ground F).card)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2) : SmallCrossFree F E E' := by
  refine ⟨ht.nestedGapSmall hF hk3 hk4 h13, fun hb hc => ?_⟩
  have hE : E ∈ F₁₁ := by rw [ht.both]; exact mem_insert_self _ _
  have hE' : E' ∈ F₁₁ := ht.mem_both'
  have hcard := card_sdiff_add_card_eq_card (subset_ground (mem_filter.1 hE).1)
  have hcard' := card_sdiff_add_card_eq_card (subset_ground (mem_filter.1 hE').1)
  by_cases hEE' : E ⊆ E'
  · have hstrict : E ⊂ E' := Finset.ssubset_iff_subset_ne.2 ⟨hEE', ht.ne_extra⟩
    have hsize := card_lt_card hstrict
    omega
  by_cases hE'E : E' ⊆ E
  · have hstrict : E' ⊂ E := Finset.ssubset_iff_subset_ne.2 ⟨hE'E, ht.ne_extra.symm⟩
    have hsize := card_lt_card hstrict
    omega
  exact ht.incomparable_three_absurd hF hk3 hk4 h13 htri ⟨hE'E, hEE'⟩ hb hc

end TwoZero

end FranklHeightSix
