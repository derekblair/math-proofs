import MathProofs.FranklHeightSix.Band.Incomparable
import MathProofs.FranklHeightSix.Band.Incomparable.Scalar
import MathProofs.FranklHeightSix.Band.TwoZero.Geometry

/-!
# Incomparable exceptional members: attached exclusions and `n ≥ 64` one-attached bound

Let `E, E'` be incomparable large realized extra members of a `TwoZero` pair in bands `k = 3, 4`
(`n ≥ 13`), with complements `B = U \ E`, `C = U \ E'`.

* **Any attached block of size at least five is impossible** (`incomparable_attached_five_absurd`):
  an attached block has `u_B + v_B + b ≤ n` (`sides_of_attached_incomparable`) and `d_B ≤ 1`
  (`card_D00_le_one_of_attached`), violating unweighted `κ = 2` three-cell incidence on `B`.
* **Both blocks attached is impossible** (`incomparable_both_attached_absurd`): after the
  size-five exclusion `b, c ∈ {3, 4}`, and the height-two product caps contradict Vaughan's bound.
* **One attached block with the other of size three is impossible**
  (`incomparable_attached_three_absurd`): after the size-three and size-five exclusions `b = 4`,
  `c = 3`, and rectangle packing with `m ≥ 5` (`five_le_card_ground`) contradicts Vaughan's bound.
* **One attached and one atomic block forces `n < 64`**
  (`incomparable_one_attached_large_absurd`): `W_out(C) ≤ (5/2) R + 4`, while for `c ≥ 5` atomic
  three-cell incidence gives `15(u_C + v_C) > 22 r`, and for `c = 4` total mass gives
  `15 P_C > 8 r²`; either forces every `C`-active row of `F00` to meet `E'` in at least four
  points (`proj_incomparable`, `quota_sum_le_three_arith`), contradicting `W_out(C)`.

The one-attached tail bound is superseded for all `n ≥ 13` by `Band/Incomparable/OneAttached.lean`
(`TwoZero.incomparable_one_attached_absurd`), which builds on this module's incidence lemmas.
-/

namespace FranklHeightSix

open Finset

open scoped PairCells

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}

namespace TwoZero

variable {x y : α} {E E' : Finset α} {k : ℕ}

/-- In an incomparable `TwoZero` pair, the varying points of `R10(E)` and `R01(E)` in
`E \ {x, y}` are disjoint. -/
theorem disjoint_Q_incomparable (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hlarge : 3 ≤ (ground F \ E).card) :
    Disjoint (((E.erase x).erase y).filter (fun z => ∃ X ∈ R₁₀, z ∉ X))
      (((E.erase x).erase y).filter (fun z => ∃ Y ∈ R₀₁, z ∉ Y)) := by
  rw [disjoint_left]
  intro z hz1 hz2
  obtain ⟨hzE', X, hX, hzX⟩ := mem_filter.1 hz1
  obtain ⟨-, Y, hY, hzY⟩ := mem_filter.1 hz2
  have hU := ht.union_eq_incomparable hF hinc hlarge (mem_filter.1 hX).1 (mem_filter.1 hY).1
    (mem_filter.1 hX).2 (mem_filter.1 hY).2
  have hzE : z ∈ E := mem_of_mem_erase (mem_of_mem_erase hzE')
  rw [← hU, mem_union] at hzE
  rcases hzE with h' | h'
  · exact hzX h'
  · exact hzY h'

/-- When `U \ E` is attached in an incomparable pair, its rectangle sides satisfy
`u_B + v_B + b ≤ n`. -/
theorem sides_of_attached_incomparable (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hlarge : 3 ≤ (ground F \ E).card)
    (hatt : ¬ AtomicBlock F E) :
    (R₁₀).card + (R₀₁).card + (ground F \ E).card ≤ (ground F).card := by
  have hbelow := ht.heightLE_of_attached hF hatt
  have hRX : HeightLE R₁₀ 2 := hbelow.mono fun X hX => by
    obtain ⟨hX10, hXE⟩ := mem_filter.1 hX
    obtain ⟨hXF, -, hyX⟩ := mem_filter.1 hX10
    exact mem_filter.2 ⟨hXF, Finset.ssubset_iff_subset_ne.2 ⟨hXE, fun e => hyX (e ▸ ht.y_mem_E)⟩⟩
  have hRY : HeightLE R₀₁ 2 := hbelow.mono fun Y hY => by
    obtain ⟨hY01, hYE⟩ := mem_filter.1 hY
    obtain ⟨hYF, hxY, -⟩ := mem_filter.1 hY01
    exact mem_filter.2 ⟨hYF, Finset.ssubset_iff_subset_ne.2 ⟨hYE, fun e => hxY (e ▸ ht.x_mem_E)⟩⟩
  have su := card_le_side (LargeCross.unionClosed_R10 hF) hRX (fun X hX => (mem_filter.1 hX).2)
    (fun _ _ X' hX' _ => (mem_filter.1 (mem_filter.1 hX').1).2.1)
    (fun X hX _ _ hyX => absurd hyX (mem_filter.1 (mem_filter.1 hX).1).2.2)
  have sv := card_le_side (LargeCross.unionClosed_R01 hF) hRY (fun Y hY => (mem_filter.1 hY).2)
    (fun Y hY _ _ hxY => absurd hxY (mem_filter.1 (mem_filter.1 hY).1).2.1)
    (fun _ _ Y' hY' _ => (mem_filter.1 (mem_filter.1 hY').1).2.2)
  have hQ := card_le_card (union_subset
    (filter_subset (fun z => ∃ X ∈ R₁₀, z ∉ X) ((E.erase x).erase y))
    (filter_subset (fun z => ∃ Y ∈ R₀₁, z ∉ Y) ((E.erase x).erase y)))
  rw [card_union_of_disjoint (ht.disjoint_Q_incomparable hF hinc hlarge),
    card_erase_of_mem (mem_erase.2 ⟨ht.ne.symm, ht.y_mem_E⟩), card_erase_of_mem ht.x_mem_E] at hQ
  have := ht.card_E
  have := ht.two_le_card_E
  omega

/-- Projection onto `E` for an active `G ∈ F00` in an incomparable pair. -/
theorem proj_incomparable (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hlarge : 3 ≤ (ground F \ E).card)
    {G : Finset α} (hG : G ∈ F₀₀) (hGE : ¬ G ⊆ E) :
    ∃ g₁ g₂, g₁ + g₂ ≤ (E ∩ G).card ∧
      (R₁₀).card ≤ ((F₁₀).filter (fun A => ¬ A ⊆ E)).card * 2 ^ g₁ ∧
      (R₀₁).card ≤ ((F₀₁).filter (fun A => ¬ A ⊆ E)).card * 2 ^ g₂ := by
  obtain ⟨hGF, hxG, hyG⟩ := mem_filter.1 hG
  set QX := ((E.erase x).erase y).filter (fun z => ∃ X ∈ R₁₀, z ∉ X)
  set QY := ((E.erase x).erase y).filter (fun z => ∃ Y ∈ R₀₁, z ∉ Y)
  refine ⟨(G ∩ QX).card, (G ∩ QY).card, ?_, ?_, ?_⟩
  · have hdj : Disjoint (G ∩ QX) (G ∩ QY) :=
      Disjoint.mono inter_subset_right inter_subset_right
        (ht.disjoint_Q_incomparable hF hinc hlarge)
    rw [← card_union_of_disjoint hdj]
    refine card_le_card fun z hz => ?_
    rcases mem_union.1 hz with h' | h'
    · obtain ⟨hzG, hzQ⟩ := mem_inter.1 h'
      exact mem_inter.2 ⟨mem_of_mem_erase (mem_of_mem_erase (mem_filter.1 hzQ).1), hzG⟩
    · obtain ⟨hzG, hzQ⟩ := mem_inter.1 h'
      exact mem_inter.2 ⟨mem_of_mem_erase (mem_of_mem_erase (mem_filter.1 hzQ).1), hzG⟩
  · refine card_le_proj (fun X hX => (mem_filter.1 hX).2)
      (fun _ _ X' hX' _ => (mem_filter.1 (mem_filter.1 hX').1).2.1)
      (fun X hX _ _ hyX => absurd hyX (mem_filter.1 (mem_filter.1 hX).1).2.2) fun X hX => ?_
    obtain ⟨hX10, -⟩ := mem_filter.1 hX
    obtain ⟨hXF, hxX, hyX⟩ := mem_filter.1 hX10
    exact mem_filter.2 ⟨mem_filter.2 ⟨hF.counterexample.closed _ hXF _ hGF,
      mem_union_left _ hxX, by rw [mem_union, not_or]; exact ⟨hyX, hyG⟩⟩,
      fun h' => hGE (subset_union_right.trans h')⟩
  · refine card_le_proj (fun Y hY => (mem_filter.1 hY).2)
      (fun Y hY _ _ hxY => absurd hxY (mem_filter.1 (mem_filter.1 hY).1).2.1)
      (fun _ _ Y' hY' _ => (mem_filter.1 (mem_filter.1 hY').1).2.2) fun Y hY => ?_
    obtain ⟨hY01, -⟩ := mem_filter.1 hY
    obtain ⟨hYF, hxY, hyY⟩ := mem_filter.1 hY01
    exact mem_filter.2 ⟨mem_filter.2 ⟨hF.counterexample.closed _ hYF _ hGF,
      by rw [mem_union, not_or]; exact ⟨hxY, hxG⟩, mem_union_left _ hyY⟩,
      fun h' => hGE (subset_union_right.trans h')⟩

/-- Set-sensitive pair-sum bound for two incomparable exceptional rectangles over `V ⊆ U`. -/
theorem pair_sum_le_incomparable_set (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hlarge : 3 ≤ (ground F \ E).card)
    (hlarge' : 3 ≤ (ground F \ E').card) {P Q : Finset (Finset α)} (hP : P ⊆ F₁₀) (hQ : Q ⊆ F₀₁)
    {r : ℕ} (hPr : P.card = r) (hQr : Q.card = r) {V : Finset α} (hV : V ⊆ ground F) :
    ∑ p ∈ P ×ˢ Q, (V.filter (fun z => z ∉ p.1 ∧ z ∉ p.2)).card +
        2 * ((P.filter (fun A => A ⊆ E)).card * (Q.filter (fun A => A ⊆ E)).card +
          (P.filter (fun A => A ⊆ E')).card * (Q.filter (fun A => A ⊆ E')).card) ≤
      (V \ E).card * ((P.filter (fun A => A ⊆ E)).card * (Q.filter (fun A => A ⊆ E)).card) +
        (V \ E').card * ((P.filter (fun A => A ⊆ E')).card * (Q.filter (fun A => A ⊆ E')).card) +
        r * r * 2 := by
  have hs :
      (∑ p ∈ P ×ˢ Q, ((V.filter (fun z => z ∉ p.1 ∧ z ∉ p.2)).card +
        2 * (if p.1 ⊆ E ∧ p.2 ⊆ E then 1 else 0) +
          2 * (if p.1 ⊆ E' ∧ p.2 ⊆ E' then 1 else 0))) ≤
        ∑ p ∈ P ×ˢ Q, (2 + (V \ E).card *
          (if p.1 ⊆ E ∧ p.2 ⊆ E then 1 else 0) + (V \ E').card *
            (if p.1 ⊆ E' ∧ p.2 ⊆ E' then 1 else 0)) := by
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hp1, hp2⟩ := mem_product.1 hp
    by_cases hE : p.1 ⊆ E ∧ p.2 ⊆ E
    · have hU := ht.union_eq_incomparable hF hinc hlarge (hP hp1) (hQ hp2) hE.1 hE.2
      rw [filter_not_mem_and, hU]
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
  have hmul : (∑ p ∈ P ×ˢ Q, (V \ E).card * (if p.1 ⊆ E ∧ p.2 ⊆ E then 1 else 0)) =
      (V \ E).card * ((P.filter (fun A => A ⊆ E)).card * (Q.filter (fun A => A ⊆ E)).card) := by
    rw [← mul_sum, hJ]
  have hmul' : (∑ p ∈ P ×ˢ Q, (V \ E').card * (if p.1 ⊆ E' ∧ p.2 ⊆ E' then 1 else 0)) =
      (V \ E').card *
        ((P.filter (fun A => A ⊆ E')).card * (Q.filter (fun A => A ⊆ E')).card) := by
    rw [← mul_sum, hJ']
  simp only [sum_add_distrib] at hs
  rw [hI, hI', htwo, hmul, hmul'] at hs
  nlinarith [hs]

/-- Total weight upper bound for two incomparable realized exceptional rectangles. -/
theorem incomparable_weight_le (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hlarge : 3 ≤ (ground F \ E).card)
    (hlarge' : 3 ≤ (ground F \ E').card)
    {X₁ Y₁ : Finset α} (hX₁ : X₁ ∈ F₁₀) (_hY₁ : Y₁ ∈ F₀₁) (hrealE : X₁ ∪ Y₁ = E)
    {X₂ Y₂ : Finset α} (hX₂ : X₂ ∈ F₁₀) (_hY₂ : Y₂ ∈ F₀₁) (hrealE' : X₂ ∪ Y₂ = E')
    {R : ℕ} (hR : R + 2 = (ground F).card + k) :
    R * ∑ z ∈ ground F, freq F₀₀ z +
        2 * ((R₁₀).card * (R₀₁).card +
          ((F₁₀).filter (fun A => A ⊆ E')).card * ((F₀₁).filter (fun A => A ⊆ E')).card) ≤
      (ground F \ E).card * ((R₁₀).card * (R₀₁).card) +
        (ground F \ E').card *
          (((F₁₀).filter (fun A => A ⊆ E')).card * ((F₀₁).filter (fun A => A ⊆ E')).card) +
        R * R * 2 + R * ((ground F \ E).card + (ground F \ E').card) := by
  have havg := ht.avg_uncapped hF hR (ground F₀₀)
  rw [sum_freq_top] at havg
  have hpair := ht.pair_sum_le_incomparable hF hinc hlarge hlarge' (erase_subset _ _)
    (erase_subset _ _) (ht.card_P10 hF hR) (ht.card_P01 hF hR)
    (V := ground F₀₀) ground_cell00_subset
  rw [LargeCross.filter_P10 (ht.not_cy_subset_of_large hF hlarge hX₁ (hrealE ▸ subset_union_left)),
    LargeCross.filter_P01 (ht.not_cx_subset_of_large hF hlarge hX₁ (hrealE ▸ subset_union_left)),
    LargeCross.filter_P10 (ht.swap.not_cy_subset_of_large hF hlarge' hX₂
      (hrealE' ▸ subset_union_left)),
    LargeCross.filter_P01 (ht.swap.not_cx_subset_of_large hF hlarge' hX₂
      (hrealE' ▸ subset_union_left))] at hpair
  have he1 : (∑ z ∈ ground F₀₀, if z ∈ E then 0 else 1) = (ground F₀₀ \ E).card := by
    rw [sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_one, sdiff_eq_filter]
  have he1' : (∑ z ∈ ground F₀₀, if z ∈ E' then 0 else 1) = (ground F₀₀ \ E').card := by
    rw [sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_one, sdiff_eq_filter]
  have he : (∑ z ∈ ground F₀₀, ((if z ∈ E then 0 else 1) + if z ∈ E' then 0 else 1)) ≤
      (ground F \ E).card + (ground F \ E').card := by
    rw [sum_add_distrib, he1, he1']
    exact Nat.add_le_add
      (card_le_card (sdiff_subset_sdiff ground_cell00_subset (subset_refl E)))
      (card_le_card (sdiff_subset_sdiff ground_cell00_subset (subset_refl E')))
  have heR := Nat.mul_le_mul_left R he
  nlinarith [havg, hpair, heR]

/-- **Attached size-five exclusion.** In an incomparable `TwoZero` pair in bands `k = 3, 4`
(`n ≥ 13`), an attached complement block cannot have size five or more. -/
theorem incomparable_attached_five_absurd (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h13 : 13 ≤ (ground F).card)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hatt : ¬ AtomicBlock F E)
    (hb5 : 5 ≤ (ground F \ E).card) : False := by
  obtain ⟨X₁, hX₁, _, _, hrealE, _, _, _, _, _, hlarge, _⟩ := ht.realized_both hF hk3 hk4 h13
  have hsides := ht.sides_of_attached_incomparable hF hinc hlarge hatt
  have hd1 := ht.card_D00_le_one_of_attached hF hatt hX₁ (hrealE ▸ subset_union_left)
  have hprinc := ht.principal_le_two hF hX₁ (hrealE ▸ subset_union_left)
  have hinc3 := ht.incidence_three_cells hF hinc.2 hprinc
  have hh2 : ((ground F \ E) \ E').card ≤ 2 :=
    ht.trace_of_not_subset hF hinc.2 hprinc ht.swap.E_mem hinc.1
  have c10 := card_filter_add_card_filter_not (s := F₁₀) (fun A => A ⊆ E)
  have c01 := card_filter_add_card_filter_not (s := F₀₁) (fun A => A ⊆ E)
  have c00 := card_filter_add_card_filter_not (s := F₀₀) (fun A => A ⊆ E)
  have hT : 2 * (ground F).card + (ground F \ E).card + 2 * k - 2 ≤
      ((F₁₀).filter (fun G => ¬ G ⊆ E)).card + ((F₀₁).filter (fun G => ¬ G ⊆ E)).card +
        ((F₀₀).filter (fun G => ¬ G ⊆ E)).card := by
    have := ht.c10; have := ht.c01; have := ht.c00; omega
  have hmul := Nat.mul_le_mul_left ((ground F \ E).card - 2) hT
  exact incomparable_attached_five_arith (n := (ground F).card) hb5 hk3 hk4
    (by linarith [hmul, hinc3, hh2])

/-- **Both-attached exclusion.** Two incomparable exceptional complements cannot both be
attached (`k = 3, 4`, `n ≥ 13`). -/
theorem incomparable_both_attached_absurd (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h13 : 13 ≤ (ground F).card)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hatt : ¬ AtomicBlock F E) (hatt' : ¬ AtomicBlock F E') :
    False := by
  obtain ⟨X₁, hX₁, Y₁, hY₁, hrealE, X₂, hX₂, Y₂, hY₂, hrealE', hlarge, hlarge'⟩ :=
    ht.realized_both hF hk3 hk4 h13
  have hb4 : (ground F \ E).card ≤ 4 := by
    by_contra h5
    exact ht.incomparable_attached_five_absurd hF hk3 hk4 h13 hinc hatt (by omega)
  have hc4 : (ground F \ E').card ≤ 4 := by
    by_contra h5
    exact ht.swap.incomparable_attached_five_absurd hF hk3 hk4 h13 ⟨hinc.2, hinc.1⟩ hatt'
      (by omega)
  have hsB := ht.sides_of_attached_incomparable hF hinc hlarge hatt
  have hsC := ht.swap.sides_of_attached_incomparable hF ⟨hinc.2, hinc.1⟩ hlarge' hatt'
  obtain ⟨R, hR⟩ : ∃ R, R + 2 = (ground F).card + k := ⟨(ground F).card + k - 2, by omega⟩
  have hW := ht.incomparable_weight_le hF hinc hlarge hlarge' hX₁ hY₁ hrealE hX₂ hY₂ hrealE' hR
  have hV := hF.cell00_triple_weight_four (x := x) (y := y) htri (by rw [ht.c00]; omega)
  rw [ht.c00] at hV
  have hPB : 4 * ((R₁₀).card * (R₀₁).card) ≤ ((ground F).card - (ground F \ E).card) ^ 2 := by
    have h1 : 4 * ((R₁₀).card * (R₀₁).card) ≤ ((R₁₀).card + (R₀₁).card) ^ 2 := by
      nlinarith [sq_nonneg (((R₁₀).card : ℤ) - (R₀₁).card)]
    exact h1.trans (Nat.pow_le_pow_left (by omega) 2)
  have hPC : 4 * (((F₁₀).filter (fun A => A ⊆ E')).card *
      ((F₀₁).filter (fun A => A ⊆ E')).card) ≤ ((ground F).card - (ground F \ E').card) ^ 2 := by
    have h1 : 4 * (((F₁₀).filter (fun A => A ⊆ E')).card *
        ((F₀₁).filter (fun A => A ⊆ E')).card) ≤
        (((F₁₀).filter (fun A => A ⊆ E')).card + ((F₀₁).filter (fun A => A ⊆ E')).card) ^ 2 := by
      nlinarith [sq_nonneg ((((F₁₀).filter (fun A => A ⊆ E')).card : ℤ) -
        ((F₀₁).filter (fun A => A ⊆ E')).card)]
    exact h1.trans (Nat.pow_le_pow_left (by omega) 2)
  exact incomparable_both_attached_arith h13 hlarge hb4 hlarge' hc4 (by omega) (by omega) hW
    hPB hPC

/-- **One-attached with opposite size-three exclusion.** In an incomparable pair (`k = 3, 4`,
`n ≥ 13`), an attached block cannot pair with a three-point complement. -/
theorem incomparable_attached_three_absurd (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h13 : 13 ≤ (ground F).card)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hatt : ¬ AtomicBlock F E)
    (hc3 : (ground F \ E').card = 3) : False := by
  obtain ⟨X₁, hX₁, Y₁, hY₁, hrealE, X₂, hX₂, Y₂, hY₂, hrealE', hlarge, hlarge'⟩ :=
    ht.realized_both hF hk3 hk4 h13
  have hb4 : (ground F \ E).card ≤ 4 := by
    by_contra h5
    exact ht.incomparable_attached_five_absurd hF hk3 hk4 h13 hinc hatt (by omega)
  have hb_eq : (ground F \ E).card = 4 := by
    by_contra hne
    exact ht.incomparable_three_absurd hF hk3 hk4 h13 htri hinc (by omega) hc3
  have hsB := ht.sides_of_attached_incomparable hF hinc hlarge hatt
  obtain ⟨R, hR⟩ : ∃ R, R + 2 = (ground F).card + k := ⟨(ground F).card + k - 2, by omega⟩
  have hW := ht.incomparable_weight_le hF hinc hlarge hlarge' hX₁ hY₁ hrealE hX₂ hY₂ hrealE' hR
  rw [hb_eq, hc3] at hW
  have hpack := ht.packing_incomparable hF hinc hlarge hlarge' hR
  rw [LargeCross.filter_P10 (ht.not_cy_subset_of_large hF hlarge hX₁ (hrealE ▸ subset_union_left)),
    LargeCross.filter_P01 (ht.not_cx_subset_of_large hF hlarge hX₁ (hrealE ▸ subset_union_left)),
    LargeCross.filter_P10 (ht.swap.not_cy_subset_of_large hF hlarge' hX₂
      (hrealE' ▸ subset_union_left)),
    LargeCross.filter_P01 (ht.swap.not_cx_subset_of_large hF hlarge' hX₂
      (hrealE' ▸ subset_union_left))] at hpack
  have hV := hF.cell00_triple_weight (x := x) (y := y) htri (by rw [ht.c00]; omega)
  rw [ht.c00] at hV
  have h5 : 5 ≤ (ground F₀₀).card := five_le_card_ground
    (fun D hD => hF.counterexample.three_le_card (mem_filter.1 hD).1) (by rw [ht.c00]; omega)
  have hPB : 4 * ((R₁₀).card * (R₀₁).card) ≤ ((ground F).card - 4) ^ 2 := by
    have h1 : 4 * ((R₁₀).card * (R₀₁).card) ≤ ((R₁₀).card + (R₀₁).card) ^ 2 := by
      nlinarith [sq_nonneg (((R₁₀).card : ℤ) - (R₀₁).card)]
    exact h1.trans (Nat.pow_le_pow_left (by omega) 2)
  exact incomparable_attached_three_arith h13 (by omega) (by omega) hW hPB hpack

/-- **One-attached large-`n` exclusion.** In an incomparable `TwoZero` pair in bands `k = 3, 4`
with `U \ E` attached and `U \ E'` atomic, `n < 64`. -/
theorem incomparable_one_attached_large_absurd (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h64 : 64 ≤ (ground F).card)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hatt : ¬ AtomicBlock F E) (hat' : AtomicBlock F E') :
    False := by
  obtain ⟨X₁, hX₁, Y₁, hY₁, hrealE, X₂, hX₂, Y₂, hY₂, hrealE', hlarge, hlarge'⟩ :=
    ht.realized_both hF hk3 hk4 (by omega)
  have hb4 : (ground F \ E).card ≤ 4 := by
    by_contra h5
    exact ht.incomparable_attached_five_absurd hF hk3 hk4 (by omega) hinc hatt (by omega)
  have hc4 : 4 ≤ (ground F \ E').card := by
    by_contra hlt
    exact ht.incomparable_attached_three_absurd hF hk3 hk4 (by omega) htri hinc hatt (by omega)
  have hsB := ht.sides_of_attached_incomparable hF hinc hlarge hatt
  obtain ⟨R, hR⟩ : ∃ R, R + 2 = (ground F).card + k := ⟨(ground F).card + k - 2, by omega⟩
  have hPB : 4 * ((R₁₀).card * (R₀₁).card) ≤ ((ground F).card - (ground F \ E).card) ^ 2 := by
    have h1 : 4 * ((R₁₀).card * (R₀₁).card) ≤ ((R₁₀).card + (R₀₁).card) ^ 2 := by
      nlinarith [sq_nonneg (((R₁₀).card : ℤ) - (R₀₁).card)]
    exact h1.trans (Nat.pow_le_pow_left (by omega) 2)
  -- Upper bound `2 W_out(C) ≤ 5 R + 8`
  have hWC : 2 * ∑ z ∈ E', freq F₀₀ z ≤ 5 * R + 8 := by
    have havg := ht.avg_uncapped hF hR E'
    have hpair := ht.pair_sum_le_incomparable_set hF hinc hlarge hlarge' (erase_subset _ _)
      (erase_subset _ _) (ht.card_P10 hF hR) (ht.card_P01 hF hR) ht.swap.E_subset
    rw [LargeCross.filter_P10 (ht.not_cy_subset_of_large hF hlarge hX₁
        (hrealE ▸ subset_union_left)),
      LargeCross.filter_P01 (ht.not_cx_subset_of_large hF hlarge hX₁
        (hrealE ▸ subset_union_left)),
      Finset.sdiff_self, card_empty, zero_mul, add_zero] at hpair
    have hE'E : (E' \ E).card ≤ (ground F \ E).card :=
      card_le_card (sdiff_subset_sdiff ht.swap.E_subset (subset_refl E))
    have he : (∑ z ∈ E', ((if z ∈ E then 0 else 1) + if z ∈ E' then 0 else 1)) =
        (E' \ E).card := by
      have hcongr : ∑ z ∈ E', ((if z ∈ E then 0 else 1) + if z ∈ E' then 0 else 1) =
          ∑ z ∈ E', if z ∈ E then 0 else 1 :=
        sum_congr rfl fun z hz => by rw [ite_eq_left hz, add_zero]
      rw [hcongr, sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_one,
        ← sdiff_eq_filter]
    rw [he] at havg
    have hPB_R : 2 * ((ground F \ E).card - 2) * ((R₁₀).card * (R₀₁).card) ≤ R * R := by
      have hsub : ((ground F).card - (ground F \ E).card) ^ 2 ≤ R * R := by
        rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      rcases (show (ground F \ E).card = 3 ∨ (ground F \ E).card = 4 by omega) with hb | hb <;>
        rw [hb] at hPB hsub ⊢ <;> nlinarith
    have hE'mul : (E' \ E).card * ((R₁₀).card * (R₀₁).card) ≤
        (ground F \ E).card * ((R₁₀).card * (R₀₁).card) := Nat.mul_le_mul_right _ hE'E
    have hRmul : R * (E' \ E).card ≤ R * 4 := Nat.mul_le_mul_left R (hE'E.trans hb4)
    refine Nat.le_of_mul_le_mul_left (c := R) ?_ (by omega)
    have h1 : (ground F \ E).card * ((R₁₀).card * (R₀₁).card) =
        ((ground F \ E).card - 2) * ((R₁₀).card * (R₀₁).card) +
          2 * ((R₁₀).card * (R₀₁).card) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    nlinarith [havg, hpair, hPB_R, hE'mul, hRmul, h1]
  have hsqC : (((F₀₀).filter (fun A => A ⊆ E')).card - 1) ^ 2 ≤ ∑ z ∈ E', freq F₀₀ z :=
    ht.swap.sq_le_wout hF hlarge' hX₂ (hrealE' ▸ subset_union_left)
  have hc10' := card_filter_add_card_filter_not (s := F₁₀) (fun A => A ⊆ E')
  have hc01' := card_filter_add_card_filter_not (s := F₀₁) (fun A => A ⊆ E')
  have hc00' := card_filter_add_card_filter_not (s := F₀₀) (fun A => A ⊆ E')
  have hquota : 22 * ((ground F).card + k - 1) <
      15 * (((F₁₀).filter (fun A => A ⊆ E')).card + ((F₀₁).filter (fun A => A ⊆ E')).card) ∨
      8 * (((ground F).card + k - 1) * ((ground F).card + k - 1)) <
        15 * (((F₁₀).filter (fun A => A ⊆ E')).card * ((F₀₁).filter (fun A => A ⊆ E')).card) := by
    by_cases hc5 : 5 ≤ (ground F \ E').card
    · left
      have hinc3 := ht.swap.incidence_three_cells hF hinc.1 hat'
      have hh1 : ((ground F \ E') \ E).card ≤ 1 :=
        ht.swap.trace_of_not_subset hF hinc.1 hat' ht.E_mem hinc.2
      have hinc' : ((ground F \ E').card - 1) *
          (((ground F).card + k - 1) - ((F₁₀).filter (fun A => A ⊆ E')).card +
            (((ground F).card + k - 1) - ((F₀₁).filter (fun A => A ⊆ E')).card) +
            ((ground F).card + 1 - ((F₀₀).filter (fun A => A ⊆ E')).card)) ≤
          (ground F \ E').card * ((ground F).card + 1 + k) + 1 := by
        have := ht.c10; have := ht.c01; have := ht.c00
        have h1 : ((F₁₀).filter (fun G => ¬ G ⊆ E')).card =
            (ground F).card + k - 1 - ((F₁₀).filter (fun A => A ⊆ E')).card := by omega
        have h2 : ((F₀₁).filter (fun G => ¬ G ⊆ E')).card =
            (ground F).card + k - 1 - ((F₀₁).filter (fun A => A ⊆ E')).card := by omega
        have h3 : ((F₀₀).filter (fun G => ¬ G ⊆ E')).card =
            (ground F).card + 1 - ((F₀₀).filter (fun A => A ⊆ E')).card := by omega
        rw [h1, h2, h3] at hinc3
        omega
      exact incomparable_one_attached_c5_arith h64 hk3 hk4 hR (by omega) hc5
        (by nlinarith [hWC, hsqC]) (by have := ht.c10; omega) (by have := ht.c01; omega)
        (by have := ht.c00; omega) hinc'
    · right
      have hceq : (ground F \ E').card = 4 := by omega
      have hW := ht.incomparable_weight_le hF hinc hlarge hlarge' hX₁ hY₁ hrealE hX₂ hY₂ hrealE' hR
      rw [hceq] at hW
      have hV := hF.cell00_triple_weight_four (x := x) (y := y) htri (by rw [ht.c00]; omega)
      rw [ht.c00] at hV
      exact incomparable_one_attached_c4_arith h64 hk3 hk4 hR (by omega) hlarge hb4 (by omega)
        hW hPB
  have hlow := LargeCross.wout_ge (F := F) (x := x) (y := y) (E := E') hF (c := 4)
    fun G hG hGE' => by
      obtain ⟨g₁, g₂, hg, hu1, hv1⟩ :=
        ht.swap.proj_incomparable hF ⟨hinc.2, hinc.1⟩ hlarge' hG hGE'
      have h1 : ((F₁₀).filter (fun A => ¬ A ⊆ E')).card =
          (ground F).card + k - 1 - ((F₁₀).filter (fun A => A ⊆ E')).card := by
        have := ht.c10; omega
      have h2 : ((F₀₁).filter (fun A => ¬ A ⊆ E')).card =
          (ground F).card + k - 1 - ((F₀₁).filter (fun A => A ⊆ E')).card := by
        have := ht.c01; omega
      rw [h1] at hu1; rw [h2] at hv1
      by_contra hlt
      have hq3 := quota_sum_le_three_arith (by omega) hu1 hv1
      rcases hquota with hq | hq <;> omega
  have hlow' : 3 * ((F₀₀).filter (fun A => A ⊆ E')).card +
      4 * ((ground F).card + 1 - ((F₀₀).filter (fun A => A ⊆ E')).card) ≤
      ∑ z ∈ E', freq F₀₀ z := by
    have := ht.c00; convert hlow using 2; omega
  exact incomparable_one_attached_wout_arith h64 hk3 hk4 hR hWC hsqC hlow'
    (by have := ht.c00; omega)

end TwoZero

end FranklHeightSix
