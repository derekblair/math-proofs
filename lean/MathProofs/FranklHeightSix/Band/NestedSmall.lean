import MathProofs.FranklHeightSix.Band.Incomparable
import MathProofs.FranklHeightSix.Band.NestedSmall.Scalar
import MathProofs.FranklHeightSix.Band.TwoZero.Geometry

/-!
# Nested exceptional members: attached exclusion and large-`n` atomic exclusion

Let `E' ⊂ E` be nested large realized extra members of a `TwoZero` pair in bands `k = 3, 4`
(`n ≥ 13`), with smaller complement `B = U \ E` (`|B| = b ≥ 3`), gap `Q = E \ E'`
(`1 ≤ |Q| = q ≤ 4` by `Band/NestedGap.lean`), and larger complement `L = U \ E'` (`|L| = b + q`).

* **Attached `B` is completely excluded** (`TwoZero.nested_attached_absurd`) for all `n ≥ 13`
  without a finite check, discharging audit gap G1 from the remaining gap:
  the chain `E ⊂ C_a ⊂ C_z ⊂ U` gives `d_B ≤ 1` (`card_D00_le_one_of_attached`) and height-two
  rectangle sides `U + V + b ≤ n + q` (`sides_of_attached_nested`). For `b ≥ 5` the unweighted
  `κ = 2` trace incidence on `B` fails immediately; for `b ∈ {3, 4}` nested pair averaging with
  `u + v + b + q ≤ n` (`sides_of_nested`) contradicts Vaughan's weight bound.
* **Atomic `B` is excluded for `n ≥ 512`** (`TwoZero.nested_atomic_large_absurd`), following
  `s4/NESTED-BOTH.md` and `s5/S5-NESTED-AND-ONE.md`: `W_out(B) ≤ 3R + 4` gives `12 d_B + 24 ≤ R`,
  every `B`-avoider has empty or full `Q`-trace (`q_trace_empty_or_full`), giving the
  `Q`-sensitive projection bound (`proj_nested`) and the `Q`-full active count bound
  (`card_qfull_le`). Splitting into `b ≥ 5`, `b = 3` (`q ≤ 3` vs `q = 4`) and `b = 4` refutes
  every case for `n ≥ 512`.

The atomic tail bound is superseded for all `n ≥ 13` by `Band/NestedSmall/Complete.lean`
(`TwoZero.nested_atomic_absurd`), which builds on this module's `Q`-trace lemmas.
-/

namespace FranklHeightSix

open Finset

open scoped PairCells

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}

namespace TwoZero

variable {x y : α} {E E' : Finset α} {k : ℕ}

/-- In a nested `TwoZero` pair `E' ⊂ E`, any cross pair inside `E` has union `E` or `E'`. -/
theorem union_eq_or_nested (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hlarge : 3 ≤ (ground F \ E).card) {X Y : Finset α} (hX : X ∈ F₁₀) (hY : Y ∈ F₀₁)
    (hXE : X ⊆ E) (hYE : Y ⊆ E) : X ∪ Y = E ∨ X ∪ Y = E' := by
  have hm := union_mem_both hF hX hY
  rw [ht.both] at hm
  rcases mem_insert.1 hm with hE | hm
  · exact Or.inl hE
  rcases mem_insert.1 hm with hE' | hstair
  · exact Or.inr hE'
  · have hsmall := ht.toBandPair.pair_le_two hF (by rw [ht.card_both hF]; omega) hX hstair
    rw [filter_not_mem_and] at hsmall
    have hmiss : ground F \ E ⊆ ground F \ (X ∪ Y) := by
      intro z hz
      obtain ⟨hzU, hzE⟩ := mem_sdiff.1 hz
      exact mem_sdiff.2 ⟨hzU, by rw [mem_union, not_or]; exact ⟨fun h => hzE (hXE h),
        fun h => hzE (hYE h)⟩⟩
    have := card_le_card hmiss
    omega

/-- When `B = U \ E` is attached in a nested pair `E' ⊂ E`, the rectangle sides of `E` satisfy
`U + V + b ≤ n + q`, where `q = |E \ E'|`: their varying supports are disjoint on `E'`. -/
theorem sides_of_attached_nested (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hsub : E' ⊂ E) (hlarge : 3 ≤ (ground F \ E).card) (hatt : ¬ AtomicBlock F E) :
    (R₁₀).card + (R₀₁).card + (ground F \ E).card ≤ (ground F).card + (E \ E').card := by
  have hbelow := ht.heightLE_of_attached hF hatt
  have hRX : HeightLE R₁₀ 2 := hbelow.mono fun X hX => by
    obtain ⟨hX10, hXE⟩ := mem_filter.1 hX
    obtain ⟨hXF, -, hyX⟩ := mem_filter.1 hX10
    exact mem_filter.2 ⟨hXF, Finset.ssubset_iff_subset_ne.2 ⟨hXE, fun e => hyX (e ▸ ht.y_mem_E)⟩⟩
  have hRY : HeightLE R₀₁ 2 := hbelow.mono fun Y hY => by
    obtain ⟨hY01, hYE⟩ := mem_filter.1 hY
    obtain ⟨hYF, hxY, -⟩ := mem_filter.1 hY01
    exact mem_filter.2 ⟨hYF, Finset.ssubset_iff_subset_ne.2 ⟨hYE, fun e => hxY (e ▸ ht.x_mem_E)⟩⟩
  set QX := ((E.erase x).erase y).filter (fun z => ∃ X ∈ R₁₀, z ∉ X)
  set QY := ((E.erase x).erase y).filter (fun z => ∃ Y ∈ R₀₁, z ∉ Y)
  have su : (R₁₀).card ≤ QX.card + 1 := card_le_side (LargeCross.unionClosed_R10 hF) hRX
    (fun X hX => (mem_filter.1 hX).2)
    (fun _ _ X' hX' _ => (mem_filter.1 (mem_filter.1 hX').1).2.1)
    (fun X hX _ _ hyX => absurd hyX (mem_filter.1 (mem_filter.1 hX).1).2.2)
  have sv : (R₀₁).card ≤ QY.card + 1 := card_le_side (LargeCross.unionClosed_R01 hF) hRY
    (fun Y hY => (mem_filter.1 hY).2)
    (fun Y hY _ _ hxY => absurd hxY (mem_filter.1 (mem_filter.1 hY).1).2.1)
    (fun _ _ Y' hY' _ => (mem_filter.1 (mem_filter.1 hY').1).2.2)
  have hunion : QX ∪ QY ⊆ (E.erase x).erase y :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hinter : QX ∩ QY ⊆ E \ E' := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_inter.1 hz
    obtain ⟨hzE', X, hX, hzX⟩ := mem_filter.1 hz1
    obtain ⟨-, Y, hY, hzY⟩ := mem_filter.1 hz2
    have hzE : z ∈ E := mem_of_mem_erase (mem_of_mem_erase hzE')
    rcases ht.union_eq_or_nested hF hlarge (mem_filter.1 hX).1 (mem_filter.1 hY).1
      (mem_filter.1 hX).2 (mem_filter.1 hY).2 with hU | hU
    · have : z ∈ X ∪ Y := hU.symm ▸ hzE
      rcases mem_union.1 this with h' | h'
      · exact (hzX h').elim
      · exact (hzY h').elim
    · exact mem_sdiff.2 ⟨hzE, fun hzE'' => by
        have : z ∈ X ∪ Y := hU.symm ▸ hzE''
        rcases mem_union.1 this with h' | h'
        · exact hzX h'
        · exact hzY h'⟩
  have hsum := card_union_add_card_inter QX QY
  have hc1 := card_le_card hunion
  have hc2 := card_le_card hinter
  rw [card_erase_of_mem (mem_erase.2 ⟨ht.ne.symm, ht.y_mem_E⟩), card_erase_of_mem ht.x_mem_E] at hc1
  have := ht.card_E
  have := ht.two_le_card_E
  have _ := hsub
  omega

/-- General pair-sum bound for a nested pair `E' ⊂ E` over any subset `V ⊆ U`. -/
theorem pair_sum_le_nested (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hsub : E' ⊂ E) (hlarge : 3 ≤ (ground F \ E).card) {P Q : Finset (Finset α)}
    (hP : P ⊆ F₁₀) (hQ : Q ⊆ F₀₁) {r : ℕ} (hPr : P.card = r) (hQr : Q.card = r)
    {V : Finset α} (hV : V ⊆ ground F) :
    ∑ p ∈ P ×ˢ Q, (V.filter (fun z => z ∉ p.1 ∧ z ∉ p.2)).card +
        2 * ((P.filter (fun A => A ⊆ E)).card * (Q.filter (fun A => A ⊆ E)).card) ≤
      (V \ E).card * ((P.filter (fun A => A ⊆ E)).card * (Q.filter (fun A => A ⊆ E)).card) +
        ((V \ E').card - (V \ E).card) *
          ((P.filter (fun A => A ⊆ E')).card * (Q.filter (fun A => A ⊆ E')).card) +
        r * r * 2 := by
  have hlarge' : 3 ≤ (ground F \ E').card :=
    hlarge.trans (card_le_card (sdiff_subset_sdiff (subset_refl _) hsub.subset))
  have hVcard : (V \ E).card ≤ (V \ E').card :=
    card_le_card (sdiff_subset_sdiff (subset_refl _) hsub.subset)
  have hs :
      (∑ p ∈ P ×ˢ Q, ((V.filter (fun z => z ∉ p.1 ∧ z ∉ p.2)).card +
        2 * (if p.1 ⊆ E ∧ p.2 ⊆ E then 1 else 0))) ≤
        ∑ p ∈ P ×ˢ Q, (2 + (V \ E).card * (if p.1 ⊆ E ∧ p.2 ⊆ E then 1 else 0) +
          ((V \ E').card - (V \ E).card) * (if p.1 ⊆ E' ∧ p.2 ⊆ E' then 1 else 0)) := by
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hp1, hp2⟩ := mem_product.1 hp
    by_cases hE' : p.1 ⊆ E' ∧ p.2 ⊆ E'
    · have hE : p.1 ⊆ E ∧ p.2 ⊆ E := ⟨hE'.1.trans hsub.subset, hE'.2.trans hsub.subset⟩
      have hU := ht.union_eq_nested hF hsub hlarge' (hP hp1) (hQ hp2) hE'.1 hE'.2
      rw [filter_not_mem_and, hU]
      simp only [hE, hE', and_true, ite_true, mul_one]
      omega
    · by_cases hE : p.1 ⊆ E ∧ p.2 ⊆ E
      · have hU : p.1 ∪ p.2 = E := by
          rcases ht.union_eq_or_nested hF hlarge (hP hp1) (hQ hp2) hE.1 hE.2 with h1 | h2
          · exact h1
          · exact (hE' ⟨by rw [← h2]; exact subset_union_left,
              by rw [← h2]; exact subset_union_right⟩).elim
        rw [filter_not_mem_and, hU]
        simp only [hE, hE', and_true, ite_true, ite_false, mul_one, mul_zero, add_zero]
        omega
      · have hstair : p.1 ∪ p.2 ∈ stair F x y := by
          have hm := union_mem_both hF (hP hp1) (hQ hp2)
          rw [ht.both] at hm
          rcases mem_insert.1 hm with h1 | hm
          · exact (hE ⟨by rw [← h1]; exact subset_union_left,
              by rw [← h1]; exact subset_union_right⟩).elim
          · rcases mem_insert.1 hm with h2 | hstair
            · exact (hE' ⟨by rw [← h2]; exact subset_union_left,
                by rw [← h2]; exact subset_union_right⟩).elim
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
  have hJ := sum_product_indicator (E := E) P Q
  have hJ' := sum_product_indicator (E := E') P Q
  have htwo : (∑ _p ∈ P ×ˢ Q, 2) = r * r * 2 := by
    simp only [sum_const, smul_eq_mul, card_product, hPr, hQr]
  have hmul : (∑ p ∈ P ×ˢ Q, (V \ E).card * (if p.1 ⊆ E ∧ p.2 ⊆ E then 1 else 0)) =
      (V \ E).card * ((P.filter (fun A => A ⊆ E)).card * (Q.filter (fun A => A ⊆ E)).card) := by
    rw [← mul_sum, hJ]
  have hmul' : (∑ p ∈ P ×ˢ Q, ((V \ E').card - (V \ E).card) *
      (if p.1 ⊆ E' ∧ p.2 ⊆ E' then 1 else 0)) = ((V \ E').card - (V \ E).card) *
        ((P.filter (fun A => A ⊆ E')).card * (Q.filter (fun A => A ⊆ E')).card) := by
    rw [← mul_sum, hJ']
  simp only [sum_add_distrib] at hs
  rw [hI, htwo, hmul, hmul'] at hs
  nlinarith [hs]

/-- Nested weight upper bound over `U`: `R W + 2 U V ≤ 2 R² + b U V + q u v + R (2b + q)`. -/
theorem nested_weight_le (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hsub : E' ⊂ E) (hlarge : 3 ≤ (ground F \ E).card)
    {X₁ Y₁ : Finset α} (hX₁ : X₁ ∈ F₁₀) (_hY₁ : Y₁ ∈ F₀₁) (hrealE : X₁ ∪ Y₁ = E)
    {X₂ Y₂ : Finset α} (hX₂ : X₂ ∈ F₁₀) (_hY₂ : Y₂ ∈ F₀₁) (hrealE' : X₂ ∪ Y₂ = E')
    {R : ℕ} (hR : R + 2 = (ground F).card + k) :
    R * ∑ z ∈ ground F, freq F₀₀ z + 2 * ((R₁₀).card * (R₀₁).card) ≤
      (ground F \ E).card * ((R₁₀).card * (R₀₁).card) +
        (E \ E').card *
          (((F₁₀).filter (fun A => A ⊆ E')).card * ((F₀₁).filter (fun A => A ⊆ E')).card) +
        R * R * 2 + R * (2 * (ground F \ E).card + (E \ E').card) := by
  have hlarge' : 3 ≤ (ground F \ E').card :=
    hlarge.trans (card_le_card (sdiff_subset_sdiff (subset_refl _) hsub.subset))
  have havg := ht.avg_uncapped hF hR (ground F₀₀)
  rw [sum_freq_top] at havg
  have hpair := ht.pair_sum_le_nested hF hsub hlarge (erase_subset _ _) (erase_subset _ _)
    (ht.card_P10 hF hR) (ht.card_P01 hF hR) (V := ground F₀₀) ground_cell00_subset
  rw [LargeCross.filter_P10 (ht.not_cy_subset_of_large hF hlarge hX₁ (hrealE ▸ subset_union_left)),
    LargeCross.filter_P01 (ht.not_cx_subset_of_large hF hlarge hX₁ (hrealE ▸ subset_union_left)),
    LargeCross.filter_P10 (ht.swap.not_cy_subset_of_large hF hlarge' hX₂
      (hrealE' ▸ subset_union_left)),
    LargeCross.filter_P01 (ht.swap.not_cx_subset_of_large hF hlarge' hX₂
      (hrealE' ▸ subset_union_left))] at hpair
  have hbV : (ground F₀₀ \ E).card ≤ (ground F \ E).card :=
    card_le_card (sdiff_subset_sdiff ground_cell00_subset (subset_refl E))
  have hqV : (ground F₀₀ \ E').card - (ground F₀₀ \ E).card ≤ (E \ E').card := by
    have hsubV : ground F₀₀ \ E ⊆ ground F₀₀ \ E' :=
      sdiff_subset_sdiff (subset_refl _) hsub.subset
    have hcard := card_sdiff_add_card_eq_card hsubV
    have hinc : (ground F₀₀ \ E') \ (ground F₀₀ \ E) ⊆ E \ E' := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := mem_sdiff.1 hz
      obtain ⟨hz0, hzE'⟩ := mem_sdiff.1 hz1
      refine mem_sdiff.2 ⟨?_, hzE'⟩
      by_contra hzE
      exact hz2 (mem_sdiff.2 ⟨hz0, hzE⟩)
    have := card_le_card hinc
    omega
  have hlEq : (ground F \ E').card = (ground F \ E).card + (E \ E').card := by
    have h1 := card_sdiff_add_card_eq_card ht.E_subset
    have h2 := card_sdiff_add_card_eq_card ht.swap.E_subset
    have h3 := card_sdiff_add_card_eq_card hsub.subset
    omega
  have he1 : (∑ z ∈ ground F₀₀, if z ∈ E then 0 else 1) = (ground F₀₀ \ E).card := by
    rw [sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_one, sdiff_eq_filter]
  have he1' : (∑ z ∈ ground F₀₀, if z ∈ E' then 0 else 1) = (ground F₀₀ \ E').card := by
    rw [sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_one, sdiff_eq_filter]
  have he : (∑ z ∈ ground F₀₀, ((if z ∈ E then 0 else 1) + if z ∈ E' then 0 else 1)) ≤
      2 * (ground F \ E).card + (E \ E').card := by
    rw [sum_add_distrib, he1, he1']
    have h2 := card_le_card (sdiff_subset_sdiff (ground_cell00_subset (F := F) (x := x) (y := y))
      (subset_refl E'))
    omega
  have h1 := Nat.mul_le_mul_right ((R₁₀).card * (R₀₁).card) hbV
  have h2 := Nat.mul_le_mul_right
    (((F₁₀).filter (fun A => A ⊆ E')).card * ((F₀₁).filter (fun A => A ⊆ E')).card) hqV
  have heR := Nat.mul_le_mul_left R he
  nlinarith [havg, hpair, h1, h2, heR]

/-- **Attached nested exclusion (discharges audit gap G1).** In a nested `TwoZero` pair `E' ⊂ E`
in bands `k = 3, 4` (`n ≥ 13`), the smaller complement `U \ E` cannot be attached. -/
theorem nested_attached_absurd (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h13 : 13 ≤ (ground F).card)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (hsub : E' ⊂ E) (hatt : ¬ AtomicBlock F E) : False := by
  obtain ⟨X₁, hX₁, Y₁, hY₁, hrealE, X₂, hX₂, Y₂, hY₂, hrealE', hlarge, hlarge'⟩ :=
    ht.realized_both hF hk3 hk4 h13
  have hq4 : (E \ E').card ≤ 4 := (ht.nestedGapSmall hF hk3 hk4 h13).2 hsub.subset
  have hq1 : 1 ≤ (E \ E').card := by
    have := card_sdiff_add_card_eq_card hsub.subset
    have := card_lt_card hsub
    omega
  have hUV := ht.sides_of_attached_nested hF hsub hlarge hatt
  have hd1 := ht.card_D00_le_one_of_attached hF hatt hX₁ (hrealE ▸ subset_union_left)
  by_cases hb5 : 5 ≤ (ground F \ E).card
  · have hinc := ht.incidence_three_cells hF hsub.not_subset
      (ht.principal_le_two hF hX₁ (hrealE ▸ subset_union_left))
    have hdiff : ((ground F \ E) \ E').card ≤ (ground F \ E).card :=
      card_le_card sdiff_subset
    have c10 := card_filter_add_card_filter_not (s := F₁₀) (fun A => A ⊆ E)
    have c01 := card_filter_add_card_filter_not (s := F₀₁) (fun A => A ⊆ E)
    have c00 := card_filter_add_card_filter_not (s := F₀₀) (fun A => A ⊆ E)
    have hT : 2 * (ground F).card + (ground F \ E).card + 2 * k - 6 ≤
        ((F₁₀).filter (fun G => ¬ G ⊆ E)).card + ((F₀₁).filter (fun G => ¬ G ⊆ E)).card +
          ((F₀₀).filter (fun G => ¬ G ⊆ E)).card := by
      have := ht.c10; have := ht.c01; have := ht.c00; omega
    have hmul := Nat.mul_le_mul_left ((ground F \ E).card - 2) hT
    exact nested_attached_five_arith h13 hb5 hk3 hk4 (by nlinarith)
  · -- `b ∈ {3, 4}`, `q ∈ {1, 2, 3, 4}`
    obtain ⟨R, hR⟩ : ∃ R, R + 2 = (ground F).card + k := ⟨(ground F).card + k - 2, by omega⟩
    have hW := ht.nested_weight_le hF hsub hlarge hX₁ hY₁ hrealE hX₂ hY₂ hrealE' hR
    have huv := ht.sides_of_nested hF hsub hlarge'
    have hlEq : (ground F \ E').card = (ground F \ E).card + (E \ E').card := by
      have h1 := card_sdiff_add_card_eq_card ht.E_subset
      have h2 := card_sdiff_add_card_eq_card ht.swap.E_subset
      have h3 := card_sdiff_add_card_eq_card hsub.subset
      omega
    have hV := hF.cell00_triple_weight_four (x := x) (y := y) htri (by rw [ht.c00]; omega)
    rw [ht.c00] at hV
    have hPB : 4 * ((R₁₀).card * (R₀₁).card) ≤ ((R₁₀).card + (R₀₁).card) ^ 2 := by
      nlinarith [sq_nonneg (((R₁₀).card : ℤ) - (R₀₁).card)]
    have hpL : 4 * (((F₁₀).filter (fun A => A ⊆ E')).card *
        ((F₀₁).filter (fun A => A ⊆ E')).card) ≤
        (((F₁₀).filter (fun A => A ⊆ E')).card + ((F₀₁).filter (fun A => A ⊆ E')).card) ^ 2 := by
      nlinarith [sq_nonneg ((((F₁₀).filter (fun A => A ⊆ E')).card : ℤ) -
        ((F₀₁).filter (fun A => A ⊆ E')).card)]
    exact nested_attached_small_arith h13 hlarge (by omega) hq1 hq4 (by omega) (by omega) hW
      (hPB.trans (Nat.pow_le_pow_left (by omega) 2))
      (hpL.trans (Nat.pow_le_pow_left (by omega) 2))

/-! ### Atomic nested case for `n ≥ 512` -/

/-- Every single-cell `B`-avoider has empty or full `Q`-trace (`Q = E \ E'`). -/
theorem q_trace_empty_or_full_left (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hlarge : 3 ≤ (ground F \ E).card) {Y₀ : Finset α} (hY₀ : Y₀ ∈ F₀₁) (hY₀E' : Y₀ ⊆ E')
    (hsub : E' ⊂ E) {X : Finset α} (hX : X ∈ R₁₀) : X ⊆ E' ∨ E \ E' ⊆ X := by
  rcases ht.union_eq_or_nested hF hlarge (mem_filter.1 hX).1 hY₀ (mem_filter.1 hX).2
    (hY₀E'.trans hsub.subset) with hE | hE'
  · right
    intro z hz
    obtain ⟨hzE, hzE'⟩ := mem_sdiff.1 hz
    have hzU : z ∈ X ∪ Y₀ := hE.symm ▸ hzE
    rcases mem_union.1 hzU with h' | h'
    · exact h'
    · exact (hzE' (hY₀E' h')).elim
  · left
    exact subset_union_left.trans hE'.le

theorem q_trace_empty_or_full_right (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hlarge : 3 ≤ (ground F \ E).card) {X₀ : Finset α} (hX₀ : X₀ ∈ F₁₀) (hX₀E' : X₀ ⊆ E')
    (hsub : E' ⊂ E) {Y : Finset α} (hY : Y ∈ R₀₁) : Y ⊆ E' ∨ E \ E' ⊆ Y := by
  rcases ht.union_eq_or_nested hF hlarge hX₀ (mem_filter.1 hY).1 (hX₀E'.trans hsub.subset)
    (mem_filter.1 hY).2 with hE | hE'
  · right
    intro z hz
    obtain ⟨hzE, hzE'⟩ := mem_sdiff.1 hz
    have hzU : z ∈ X₀ ∪ Y := hE.symm ▸ hzE
    rcases mem_union.1 hzU with h' | h'
    · exact (hzE' (hX₀E' h')).elim
    · exact h'
  · left
    exact subset_union_right.trans hE'.le

/-- Nested projection onto a side of `E`: non-`Q`-full active rows need no extra marker bit,
while `Q`-full active rows use at most one extra bit. -/
theorem card_le_proj_nested {R T : Finset (Finset α)} {E E' G : Finset α} {x y : α}
    (hRE : ∀ X ∈ R, X ⊆ E)
    (hQ : ∀ X ∈ R, X ⊆ E' ∨ E \ E' ⊆ X)
    (hx : ∀ X ∈ R, ∀ X' ∈ R, x ∈ X → x ∈ X')
    (hy : ∀ X ∈ R, ∀ X' ∈ R, y ∈ X → y ∈ X') (hmaps : ∀ X ∈ R, X ∪ G ∈ T) :
    let P := ((E'.erase x).erase y).filter (fun z => ∃ X ∈ R, z ∉ X)
    (¬ (E \ E' ⊆ G) → R.card ≤ T.card * 2 ^ (G ∩ P).card) ∧
      R.card ≤ T.card * 2 ^ ((G ∩ P).card + 1) := by
  intro P
  have hagree : ∀ X ∈ R, ∀ X' ∈ R, X ∪ G = X' ∪ G → X ∩ (G ∩ P) = X' ∩ (G ∩ P) →
      (E \ E' ⊆ X ↔ E \ E' ⊆ X') → X = X' := by
    intro X hX X' hX' h1 h2 hq
    ext z
    by_cases hzG : z ∈ G
    · by_cases hzP : z ∈ P
      · have := congrArg (z ∈ ·) h2
        simpa [hzG, hzP] using this
      · by_cases hzE' : z ∈ E'
        · by_cases hzy : z = y
          · subst hzy; exact ⟨hy X hX X' hX', hy X' hX' X hX⟩
          by_cases hzx : z = x
          · subst hzx; exact ⟨hx X hX X' hX', hx X' hX' X hX⟩
          have hall : ∀ W ∈ R, z ∈ W := by
            intro W hW
            by_contra hzW
            exact hzP (mem_filter.2 ⟨mem_erase.2 ⟨hzy, mem_erase.2 ⟨hzx, hzE'⟩⟩, W, hW, hzW⟩)
          exact ⟨fun _ => hall X' hX', fun _ => hall X hX⟩
        · by_cases hzE : z ∈ E
          · have hzQ : z ∈ E \ E' := mem_sdiff.2 ⟨hzE, hzE'⟩
            constructor
            · intro hzX
              rcases hQ X hX with hXE' | hQX
              · exact (hzE' (hXE' hzX)).elim
              · exact (hq.1 hQX) hzQ
            · intro hzX'
              rcases hQ X' hX' with hX'E' | hQX'
              · exact (hzE' (hX'E' hzX')).elim
              · exact (hq.2 hQX') hzQ
          · exact ⟨fun h' => (hzE (hRE X hX h')).elim, fun h' => (hzE (hRE X' hX' h')).elim⟩
    · have := congrArg (z ∈ ·) h1
      simpa [hzG] using this
  constructor
  · intro hnotQ
    obtain ⟨q₀, hq₀Q, hq₀G⟩ := not_subset.1 hnotQ
    rw [← card_powerset, ← card_product]
    refine card_le_card_of_injOn (fun X => (X ∪ G, X ∩ (G ∩ P))) ?_ ?_
    · intro X hX
      exact mem_product.2 ⟨hmaps X hX, mem_powerset.2 inter_subset_right⟩
    · intro X hX X' hX' he
      simp only [Prod.mk.injEq] at he
      refine hagree X hX X' hX' he.1 he.2 ?_
      have hq₀ : q₀ ∈ X ↔ q₀ ∈ X' := by
        have := congrArg (q₀ ∈ ·) he.1
        simpa [hq₀G] using this
      constructor
      · intro hQX
        rcases hQ X' hX' with hX'E' | hQX'
        · exact ((mem_sdiff.1 hq₀Q).2 (hX'E' (hq₀.1 (hQX hq₀Q)))).elim
        · exact hQX'
      · intro hQX'
        rcases hQ X hX with hXE' | hQX
        · exact ((mem_sdiff.1 hq₀Q).2 (hXE' (hq₀.2 (hQX' hq₀Q)))).elim
        · exact hQX
  · have hpow : T.card * 2 ^ ((G ∩ P).card + 1) =
        ((T ×ˢ (G ∩ P).powerset) ×ˢ (univ : Finset Bool)).card := by
      rw [card_product, card_product, card_powerset, card_univ, Fintype.card_bool, pow_succ,
        mul_assoc]
    rw [hpow]
    refine card_le_card_of_injOn (fun X => ((X ∪ G, X ∩ (G ∩ P)), decide (E \ E' ⊆ X))) ?_ ?_
    · intro X hX
      exact mem_product.2 ⟨mem_product.2 ⟨hmaps X hX, mem_powerset.2 inter_subset_right⟩,
        mem_univ _⟩
    · intro X hX X' hX' he
      simp only [Prod.mk.injEq, decide_eq_decide] at he
      exact hagree X hX X' hX' he.1.1 he.1.2 he.2

/-- Projection bound for a `B`-active member `G ∈ F00` in a nested pair `E' ⊂ E`. -/
theorem proj_nested (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hsub : E' ⊂ E) (hlarge : 3 ≤ (ground F \ E).card)
    {X₀ Y₀ : Finset α} (hX₀ : X₀ ∈ F₁₀) (hY₀ : Y₀ ∈ F₀₁) (hrealE' : X₀ ∪ Y₀ = E')
    {G : Finset α} (hG : G ∈ F₀₀) (hGE : ¬ G ⊆ E) :
    ∃ g₁ g₂, g₁ + g₂ ≤ (E' ∩ G).card ∧
      (¬ (E \ E' ⊆ G) →
        (R₁₀).card ≤ ((F₁₀).filter (fun A => ¬ A ⊆ E)).card * 2 ^ g₁ ∧
        (R₀₁).card ≤ ((F₀₁).filter (fun A => ¬ A ⊆ E)).card * 2 ^ g₂) ∧
      (R₁₀).card ≤ ((F₁₀).filter (fun A => ¬ A ⊆ E)).card * 2 ^ (g₁ + 1) ∧
      (R₀₁).card ≤ ((F₀₁).filter (fun A => ¬ A ⊆ E)).card * 2 ^ (g₂ + 1) := by
  obtain ⟨hGF, hxG, hyG⟩ := mem_filter.1 hG
  set PX := ((E'.erase x).erase y).filter (fun z => ∃ X ∈ R₁₀, z ∉ X)
  set PY := ((E'.erase x).erase y).filter (fun z => ∃ Y ∈ R₀₁, z ∉ Y)
  have hdj : Disjoint PX PY := by
    rw [disjoint_left]
    intro z hz1 hz2
    obtain ⟨hzE', X, hX, hzX⟩ := mem_filter.1 hz1
    obtain ⟨-, Y, hY, hzY⟩ := mem_filter.1 hz2
    have hz : z ∈ E' := mem_of_mem_erase (mem_of_mem_erase hzE')
    rcases ht.union_eq_or_nested hF hlarge (mem_filter.1 hX).1 (mem_filter.1 hY).1
      (mem_filter.1 hX).2 (mem_filter.1 hY).2 with hE | hE'
    · have : z ∈ X ∪ Y := hE.symm ▸ hsub.subset hz
      rcases mem_union.1 this with h' | h'
      · exact hzX h'
      · exact hzY h'
    · have : z ∈ X ∪ Y := hE'.symm ▸ hz
      rcases mem_union.1 this with h' | h'
      · exact hzX h'
      · exact hzY h'
  have h1 := card_le_proj_nested (R := R₁₀) (T := (F₁₀).filter (fun A => ¬ A ⊆ E))
    (E := E) (E' := E') (G := G) (x := x) (y := y)
    (fun X hX => (mem_filter.1 hX).2)
    (fun X hX => ht.q_trace_empty_or_full_left hF hlarge hY₀ (hrealE' ▸ subset_union_right) hsub hX)
    (fun _ _ X' hX' _ => (mem_filter.1 (mem_filter.1 hX').1).2.1)
    (fun X hX _ _ hyX => absurd hyX (mem_filter.1 (mem_filter.1 hX).1).2.2)
    fun X hX => by
      obtain ⟨hX10, -⟩ := mem_filter.1 hX
      obtain ⟨hXF, hxX, hyX⟩ := mem_filter.1 hX10
      exact mem_filter.2 ⟨mem_filter.2 ⟨hF.counterexample.closed _ hXF _ hGF,
        mem_union_left _ hxX, by rw [mem_union, not_or]; exact ⟨hyX, hyG⟩⟩,
        fun h' => hGE (subset_union_right.trans h')⟩
  have h2 := card_le_proj_nested (R := R₀₁) (T := (F₀₁).filter (fun A => ¬ A ⊆ E))
    (E := E) (E' := E') (G := G) (x := x) (y := y)
    (fun Y hY => (mem_filter.1 hY).2)
    (fun Y hY => ht.q_trace_empty_or_full_right hF hlarge hX₀ (hrealE' ▸ subset_union_left) hsub hY)
    (fun Y hY _ _ hxY => absurd hxY (mem_filter.1 (mem_filter.1 hY).1).2.1)
    (fun _ _ Y' hY' _ => (mem_filter.1 (mem_filter.1 hY').1).2.2)
    fun Y hY => by
      obtain ⟨hY01, -⟩ := mem_filter.1 hY
      obtain ⟨hYF, hxY, hyY⟩ := mem_filter.1 hY01
      exact mem_filter.2 ⟨mem_filter.2 ⟨hF.counterexample.closed _ hYF _ hGF,
        by rw [mem_union, not_or]; exact ⟨hxY, hxG⟩, mem_union_left _ hyY⟩,
        fun h' => hGE (subset_union_right.trans h')⟩
  refine ⟨(G ∩ PX).card, (G ∩ PY).card, ?_, fun hnot => ⟨h1.1 hnot, h2.1 hnot⟩, h1.2, h2.2⟩
  have hdj' : Disjoint (G ∩ PX) (G ∩ PY) :=
    Disjoint.mono inter_subset_right inter_subset_right hdj
  rw [← card_union_of_disjoint hdj']
  refine card_le_card fun z hz => ?_
  rcases mem_union.1 hz with h' | h'
  · obtain ⟨hzG, hzP⟩ := mem_inter.1 h'
    exact mem_inter.2 ⟨mem_of_mem_erase (mem_of_mem_erase (mem_filter.1 hzP).1), hzG⟩
  · obtain ⟨hzG, hzP⟩ := mem_inter.1 h'
    exact mem_inter.2 ⟨mem_of_mem_erase (mem_of_mem_erase (mem_filter.1 hzP).1), hzG⟩

/-- Counting `Q`-full active rows against the local caps gives
`2 F_full + (U + V) ≤ 2 r + (u + v)`. -/
theorem card_qfull_le (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hsub : E' ⊂ E) (hlarge : 3 ≤ (ground F \ E).card)
    {X₀ Y₀ : Finset α} (hX₀ : X₀ ∈ F₁₀) (hY₀ : Y₀ ∈ F₀₁) (hrealE' : X₀ ∪ Y₀ = E') :
    2 * (((F₀₀).filter (fun G => ¬ G ⊆ E)).filter (fun G => E \ E' ⊆ G)).card +
        ((R₁₀).card + (R₀₁).card) ≤
      2 * ((ground F).card + k - 1) +
        (((F₁₀).filter (fun A => A ⊆ E')).card + ((F₀₁).filter (fun A => A ⊆ E')).card) := by
  have hne : (E \ E').Nonempty := sdiff_nonempty.2 hsub.not_subset
  obtain ⟨z₀, hz₀⟩ := hne
  have hleft : (((F₀₀).filter (fun G => ¬ G ⊆ E)).filter (fun G => E \ E' ⊆ G)).card ≤
      freq F₀₀ z₀ := card_le_card fun G hG => by
    obtain ⟨hG1, hQ⟩ := mem_filter.1 hG
    exact mem_filter.2 ⟨(mem_filter.1 hG1).1, hQ hz₀⟩
  have hXsub : R₁₀ \ (F₁₀).filter (fun A => A ⊆ E') ⊆ (F₁₀).filter (z₀ ∈ ·) := by
    intro X hX
    obtain ⟨hXE, hXE'⟩ := mem_sdiff.1 hX
    refine mem_filter.2 ⟨(mem_filter.1 hXE).1, ?_⟩
    rcases ht.q_trace_empty_or_full_left hF hlarge hY₀ (hrealE' ▸ subset_union_right) hsub hXE
      with h' | h'
    · exact (hXE' (mem_filter.2 ⟨(mem_filter.1 hXE).1, h'⟩)).elim
    · exact h' hz₀
  have hYsub : R₀₁ \ (F₀₁).filter (fun A => A ⊆ E') ⊆ (F₀₁).filter (z₀ ∈ ·) := by
    intro Y hY
    obtain ⟨hYE, hYE'⟩ := mem_sdiff.1 hY
    refine mem_filter.2 ⟨(mem_filter.1 hYE).1, ?_⟩
    rcases ht.q_trace_empty_or_full_right hF hlarge hX₀ (hrealE' ▸ subset_union_left) hsub hYE
      with h' | h'
    · exact (hYE' (mem_filter.2 ⟨(mem_filter.1 hYE).1, h'⟩)).elim
    · exact h' hz₀
  have hXle := card_le_card hXsub
  have hYle := card_le_card hYsub
  have hXinc : (F₁₀).filter (fun A => A ⊆ E') ⊆ R₁₀ :=
    filter_subset_filter _ (subset_refl _) |>.trans (fun A hA =>
      mem_filter.2 ⟨(mem_filter.1 hA).1, (mem_filter.1 hA).2.trans hsub.subset⟩)
  have hYinc : (F₀₁).filter (fun A => A ⊆ E') ⊆ R₀₁ :=
    filter_subset_filter _ (subset_refl _) |>.trans (fun A hA =>
      mem_filter.2 ⟨(mem_filter.1 hA).1, (mem_filter.1 hA).2.trans hsub.subset⟩)
  have hXs := card_sdiff_add_card_eq_card hXinc
  have hYs := card_sdiff_add_card_eq_card hYinc
  have hcy := ht.cap_y z₀
  have hcx := ht.cap_x z₀
  rw [← freq_avoid_right x y z₀] at hcy
  rw [← freq_avoid_left x y z₀] at hcx
  unfold freq at hcy hcx hleft
  omega

/-- Lower bound on `W_out(L) = ∑_{E'} f00` from separate per-row quotas on non-`Q`-full and
`Q`-full `B`-active rows. -/
theorem wout_L_lower_of_qfull {a : ℕ}
    (hnon : ∀ G ∈ F₀₀, ¬ G ⊆ E → ¬ (E \ E' ⊆ G) → a + 2 ≤ (E' ∩ G).card)
    (hfull : ∀ G ∈ F₀₀, ¬ G ⊆ E → E \ E' ⊆ G → a ≤ (E' ∩ G).card) :
    (a + 2) * ((F₀₀).filter (fun G => ¬ G ⊆ E)).card ≤
      ∑ z ∈ E', freq F₀₀ z +
        2 * (((F₀₀).filter (fun G => ¬ G ⊆ E)).filter (fun G => E \ E' ⊆ G)).card := by
  set A := (F₀₀).filter (fun G => ¬ G ⊆ E)
  have h1 : ∑ G ∈ A, (E' ∩ G).card ≤ ∑ z ∈ E', freq F₀₀ z := by
    rw [sum_freq_eq_sum_card_inter]
    exact sum_le_sum_of_subset (filter_subset _ _)
  have hsplit := sum_filter_add_sum_filter_not A (fun G => E \ E' ⊆ G) (fun G => (E' ∩ G).card)
  have h2 := card_nsmul_le_sum (A.filter (fun G => E \ E' ⊆ G)) (fun G => (E' ∩ G).card) a
    fun G hG => hfull G (mem_filter.1 (mem_filter.1 hG).1).1 (mem_filter.1 (mem_filter.1 hG).1).2
      (mem_filter.1 hG).2
  have h3 := card_nsmul_le_sum (A.filter (fun G => ¬ (E \ E' ⊆ G))) (fun G => (E' ∩ G).card)
    (a + 2) fun G hG => hnon G (mem_filter.1 (mem_filter.1 hG).1).1
      (mem_filter.1 (mem_filter.1 hG).1).2 (mem_filter.1 hG).2
  have hcard := card_filter_add_card_filter_not (s := A) (fun G => E \ E' ⊆ G)
  rw [smul_eq_mul] at h2 h3
  nlinarith

/-- In a nested `TwoZero` pair `E' ⊂ E` with `q ≤ 4` and `n ≥ 512`, `W_out(B) ≤ 3R + 4`,
so `12 d + 24 ≤ R`, and `R W_out(L) + 2 U V ≤ 2 R²`. -/
theorem nested_wout_bounds (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h512 : 512 ≤ (ground F).card) (hsub : E' ⊂ E)
    (hlarge : 3 ≤ (ground F \ E).card) (hq4 : (E \ E').card ≤ 4)
    {X₁ Y₁ : Finset α} (hX₁ : X₁ ∈ F₁₀) (_hY₁ : Y₁ ∈ F₀₁) (hrealE : X₁ ∪ Y₁ = E)
    {X₂ Y₂ : Finset α} (hX₂ : X₂ ∈ F₁₀) (_hY₂ : Y₂ ∈ F₀₁) (hrealE' : X₂ ∪ Y₂ = E')
    {R : ℕ} (hR : R + 2 = (ground F).card + k) :
    12 * (D₀₀).card + 24 ≤ R ∧
      R * ∑ z ∈ E', freq F₀₀ z + 2 * ((R₁₀).card * (R₀₁).card) ≤ 2 * (R * R) := by
  have hlarge' : 3 ≤ (ground F \ E').card :=
    hlarge.trans (card_le_card (sdiff_subset_sdiff (subset_refl _) hsub.subset))
  have hcyE := ht.not_cy_subset_of_large hF hlarge hX₁ (hrealE ▸ subset_union_left)
  have hcxE := ht.not_cx_subset_of_large hF hlarge hX₁ (hrealE ▸ subset_union_left)
  have hcyE' := ht.swap.not_cy_subset_of_large hF hlarge' hX₂ (hrealE' ▸ subset_union_left)
  have hcxE' := ht.swap.not_cx_subset_of_large hF hlarge' hX₂ (hrealE' ▸ subset_union_left)
  have huv := ht.sides_of_nested hF hsub hlarge'
  have hpL : 4 * (((F₁₀).filter (fun A => A ⊆ E')).card *
      ((F₀₁).filter (fun A => A ⊆ E')).card) ≤ R * R := by
    have h1 : 4 * (((F₁₀).filter (fun A => A ⊆ E')).card *
        ((F₀₁).filter (fun A => A ⊆ E')).card) ≤
        (((F₁₀).filter (fun A => A ⊆ E')).card + ((F₀₁).filter (fun A => A ⊆ E')).card) ^ 2 := by
      nlinarith [sq_nonneg ((((F₁₀).filter (fun A => A ⊆ E')).card : ℤ) -
        ((F₀₁).filter (fun A => A ⊆ E')).card)]
    have h2 : (((F₁₀).filter (fun A => A ⊆ E')).card +
        ((F₀₁).filter (fun A => A ⊆ E')).card) ^ 2 ≤ R * R := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    exact h1.trans h2
  have hWB : ∑ z ∈ E, freq F₀₀ z ≤ 3 * R + 4 := by
    have havg := ht.avg_uncapped hF hR E
    have hpair := ht.pair_sum_le_nested hF hsub hlarge (erase_subset _ _) (erase_subset _ _)
      (ht.card_P10 hF hR) (ht.card_P01 hF hR) ht.E_subset
    rw [LargeCross.filter_P10 hcyE, LargeCross.filter_P01 hcxE,
      LargeCross.filter_P10 hcyE', LargeCross.filter_P01 hcxE',
      Finset.sdiff_self, card_empty, zero_mul, Nat.sub_zero] at hpair
    have he : (∑ z ∈ E, ((if z ∈ E then 0 else 1) + if z ∈ E' then 0 else 1)) = (E \ E').card := by
      have hcongr : ∑ z ∈ E, ((if z ∈ E then 0 else 1) + if z ∈ E' then 0 else 1) =
          ∑ z ∈ E, if z ∈ E' then 0 else 1 :=
        sum_congr rfl fun z hz => by rw [ite_eq_left hz, zero_add]
      rw [hcongr, sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_one,
        ← sdiff_eq_filter]
    rw [he] at havg
    have hqp : (E \ E').card * (((F₁₀).filter (fun A => A ⊆ E')).card *
        ((F₀₁).filter (fun A => A ⊆ E')).card) ≤ R * R := by nlinarith [hpL, hq4]
    refine Nat.le_of_mul_le_mul_left (c := R) ?_ (by omega)
    nlinarith [havg, hpair, hqp, hq4]
  have hd_ub : 12 * (D₀₀).card + 24 ≤ R :=
    nested_atomic_d_ub (by omega)
      ((ht.sq_le_wout hF hlarge hX₁ (hrealE ▸ subset_union_left)).trans hWB)
  have hWL : R * ∑ z ∈ E', freq F₀₀ z + 2 * ((R₁₀).card * (R₀₁).card) ≤ 2 * (R * R) := by
    have havg := ht.avg_uncapped hF hR E'
    have hpair := ht.pair_sum_le_nested hF hsub hlarge (erase_subset _ _) (erase_subset _ _)
      (ht.card_P10 hF hR) (ht.card_P01 hF hR) ht.swap.E_subset
    rw [LargeCross.filter_P10 hcyE, LargeCross.filter_P01 hcxE,
      LargeCross.filter_P10 hcyE', LargeCross.filter_P01 hcxE',
      sdiff_eq_empty_iff_subset.2 hsub.subset, Finset.sdiff_self, card_empty, zero_mul,
      Nat.sub_zero, zero_mul, zero_add] at hpair
    have he : (∑ z ∈ E', ((if z ∈ E then 0 else 1) + if z ∈ E' then 0 else 1)) = 0 :=
      sum_eq_zero fun z hz => by rw [ite_eq_left (hsub.subset hz), ite_eq_left hz, add_zero]
    rw [he, mul_zero, add_zero] at havg
    nlinarith [havg, hpair]
  exact ⟨hd_ub, hWL⟩

/-- Shared projection finisher when both `B`-rectangle sides exceed `2r/3`. -/
theorem nested_finish_two (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h512 : 512 ≤ (ground F).card) (hsub : E' ⊂ E)
    (hlarge : 3 ≤ (ground F \ E).card)
    {X₂ Y₂ : Finset α} (hX₂ : X₂ ∈ F₁₀) (hY₂ : Y₂ ∈ F₀₁) (hrealE' : X₂ ∪ Y₂ = E')
    {R : ℕ} (hR : R + 2 = (ground F).card + k) (hd_ub : 12 * (D₀₀).card + 24 ≤ R)
    (hWL : R * ∑ z ∈ E', freq F₀₀ z + 2 * ((R₁₀).card * (R₀₁).card) ≤ 2 * (R * R))
    (hU2 : 2 * ((ground F).card + k - 1) < 3 * (R₁₀).card)
    (hV2 : 2 * ((ground F).card + k - 1) < 3 * (R₀₁).card) : False := by
  have hlarge' : 3 ≤ (ground F \ E').card :=
    hlarge.trans (card_le_card (sdiff_subset_sdiff (subset_refl _) hsub.subset))
  have huv := ht.sides_of_nested hF hsub hlarge'
  have hl4 : 4 ≤ (ground F \ E').card := by
    have h1 := card_sdiff_add_card_eq_card ht.E_subset
    have h2 := card_sdiff_add_card_eq_card ht.swap.E_subset
    have h3 := card_lt_card hsub
    omega
  have hqf := ht.card_qfull_le hF hsub hlarge hX₂ hY₂ hrealE'
  have hc10 := card_filter_add_card_filter_not (s := F₁₀) (fun A => A ⊆ E)
  have hc01 := card_filter_add_card_filter_not (s := F₀₁) (fun A => A ⊆ E)
  have hc00 := card_filter_add_card_filter_not (s := F₀₀) (fun A => A ⊆ E)
  have hlow := wout_L_lower_of_qfull (F := F) (x := x) (y := y) (E := E) (E' := E') (a := 2)
    (fun G hG hGE hnot => by
      obtain ⟨g₁, g₂, hg, hnon, -, -⟩ := ht.proj_nested hF hsub hlarge hX₂ hY₂ hrealE' hG hGE
      obtain ⟨hu1, hv1⟩ := hnon hnot
      have hg1 : 2 ≤ g₁ := by
        by_contra hlt
        rcases (show g₁ = 0 ∨ g₁ = 1 by omega) with rfl | rfl <;>
          norm_num at hu1 <;> have := ht.c10 <;> omega
      have hg2 : 2 ≤ g₂ := by
        by_contra hlt
        rcases (show g₂ = 0 ∨ g₂ = 1 by omega) with rfl | rfl <;>
          norm_num at hv1 <;> have := ht.c01 <;> omega
      omega)
    (fun G hG hGE _ => by
      obtain ⟨g₁, g₂, hg, -, hu1, hv1⟩ := ht.proj_nested hF hsub hlarge hX₂ hY₂ hrealE' hG hGE
      have hg1 : 1 ≤ g₁ := by
        by_contra hlt; obtain rfl : g₁ = 0 := by omega
        norm_num at hu1; have := ht.c10; omega
      have hg2 : 1 ≤ g₂ := by
        by_contra hlt; obtain rfl : g₂ = 0 := by omega
        norm_num at hv1; have := ht.c01; omega
      omega)
  have hWL2 : ∑ z ∈ E', freq F₀₀ z ≤ 2 * R :=
    Nat.le_of_mul_le_mul_left (c := R) (by nlinarith [hWL]) (by omega)
  have hlow' : 4 * ((ground F).card + 1 - (D₀₀).card) ≤ ∑ z ∈ E', freq F₀₀ z +
      2 * (((F₀₀).filter (fun G => ¬ G ⊆ E)).filter (fun G => E \ E' ⊆ G)).card := by
    have := ht.c00; convert hlow using 2; omega
  exact nested_atomic_finish_two_arith h512 hk3 hk4 hR (by omega) hd_ub hU2 hV2 hqf
    (by omega) hlow' hWL2

/-- **Atomic nested large-`n` exclusion.** In a nested `TwoZero` pair `E' ⊂ E` in bands
`k = 3, 4`, if `U \ E` is atomic then `n < 512`. -/
theorem nested_atomic_large_absurd (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h512 : 512 ≤ (ground F).card)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (hsub : E' ⊂ E) (hat : AtomicBlock F E) : False := by
  obtain ⟨X₁, hX₁, Y₁, hY₁, hrealE, X₂, hX₂, Y₂, hY₂, hrealE', hlarge, hlarge'⟩ :=
    ht.realized_both hF hk3 hk4 (by omega)
  have hq4 : (E \ E').card ≤ 4 := (ht.nestedGapSmall hF hk3 hk4 (by omega)).2 hsub.subset
  have hq1 : 1 ≤ (E \ E').card := by
    have := card_sdiff_add_card_eq_card hsub.subset; have := card_lt_card hsub; omega
  obtain ⟨R, hR⟩ : ∃ R, R + 2 = (ground F).card + k := ⟨(ground F).card + k - 2, by omega⟩
  obtain ⟨hd_ub, hWL⟩ := ht.nested_wout_bounds hF hk3 hk4 h512 hsub hlarge hq4
    hX₁ hY₁ hrealE hX₂ hY₂ hrealE' hR
  have hc10 := card_filter_add_card_filter_not (s := F₁₀) (fun A => A ⊆ E)
  have hc01 := card_filter_add_card_filter_not (s := F₀₁) (fun A => A ⊆ E)
  have hc00 := card_filter_add_card_filter_not (s := F₀₀) (fun A => A ⊆ E)
  by_cases hb5 : 5 ≤ (ground F \ E).card
  · have hL := ht.incidence_two_cells_left hF hsub.not_subset hat
    have hRi := ht.incidence_two_cells_right hF hsub.not_subset hat
    have hU2 : 2 * ((ground F).card + k - 1) < 3 * (R₁₀).card :=
      nested_atomic_b5_arith h512 hk3 hk4 hR (by omega) hb5 hd_ub (by have := ht.c10; omega)
        (by have := ht.c10; have := ht.c00; convert hL using 2; omega)
    have hV2 : 2 * ((ground F).card + k - 1) < 3 * (R₀₁).card :=
      nested_atomic_b5_arith h512 hk3 hk4 hR (by omega) hb5 hd_ub (by have := ht.c01; omega)
        (by have := ht.c01; have := ht.c00; convert hRi using 2; omega)
    exact ht.nested_finish_two hF hk3 hk4 h512 hsub hlarge hX₂ hY₂ hrealE' hR hd_ub hWL hU2 hV2
  · have hW := ht.nested_weight_le hF hsub hlarge hX₁ hY₁ hrealE hX₂ hY₂ hrealE' hR
    have hVau := hF.cell00_triple_weight_four (x := x) (y := y) htri (by rw [ht.c00]; omega)
    rw [ht.c00] at hVau
    have huv := ht.sides_of_nested hF hsub hlarge'
    have hlEq : (ground F \ E').card = (ground F \ E).card + (E \ E').card := by
      have := card_sdiff_add_card_eq_card ht.E_subset
      have := card_sdiff_add_card_eq_card ht.swap.E_subset
      have := card_sdiff_add_card_eq_card hsub.subset
      omega
    have hpL4 : 4 * (((F₁₀).filter (fun A => A ⊆ E')).card *
        ((F₀₁).filter (fun A => A ⊆ E')).card) ≤
        ((ground F).card - (ground F \ E).card - (E \ E').card) ^ 2 := by
      have h1 : 4 * (((F₁₀).filter (fun A => A ⊆ E')).card *
          ((F₀₁).filter (fun A => A ⊆ E')).card) ≤
          (((F₁₀).filter (fun A => A ⊆ E')).card + ((F₀₁).filter (fun A => A ⊆ E')).card) ^ 2 := by
        nlinarith [sq_nonneg ((((F₁₀).filter (fun A => A ⊆ E')).card : ℤ) -
          ((F₀₁).filter (fun A => A ⊆ E')).card)]
      exact h1.trans (Nat.pow_le_pow_left (by omega) 2)
    have hU_le_R : (R₁₀).card ≤ R := by
      have := card_le_card (filter_subset (fun A => A ⊆ E) P₁₀)
      rw [LargeCross.filter_P10 (ht.not_cy_subset_of_large hF hlarge hX₁
        (hrealE ▸ subset_union_left)), ht.card_P10 hF hR] at this
      exact this
    have hV_le_R : (R₀₁).card ≤ R := by
      have := card_le_card (filter_subset (fun A => A ⊆ E) P₀₁)
      rw [LargeCross.filter_P01 (ht.not_cx_subset_of_large hF hlarge hX₁
        (hrealE ▸ subset_union_left)), ht.card_P01 hF hR] at this
      exact this
    rcases (show (ground F \ E).card = 3 ∨ (ground F \ E).card = 4 by omega) with hb3 | hb4
    · rw [hb3] at hW hpL4
      by_cases hq3 : (E \ E').card ≤ 3
      · exact nested_atomic_b3_q3_arith h512 hk3 hk4 hR hq1 hq3 (by omega) hW
          (Nat.mul_le_mul hU_le_R hV_le_R) hpL4
      · have hq4' : (E \ E').card = 4 := by omega
        rw [hq4'] at hW hpL4
        obtain ⟨hU2, hV2⟩ := nested_atomic_b3_q4_arith (r := (ground F).card + k - 1)
          h512 hk3 hk4 hR (by omega) (by omega) hW hpL4 hU_le_R hV_le_R
        exact ht.nested_finish_two hF hk3 hk4 h512 hsub hlarge hX₂ hY₂ hrealE' hR hd_ub hWL hU2 hV2
    · have hinc := ht.incidence_three_cells hF hsub.not_subset hat
      have hdiff : ((ground F \ E) \ E').card ≤ (ground F \ E).card := card_le_card sdiff_subset
      have hinc' : 3 * (((ground F).card + k - 1) - (R₁₀).card +
          (((ground F).card + k - 1) - (R₀₁).card) + ((ground F).card + 1 - (D₀₀).card)) ≤
          4 * ((ground F).card + 2 + k) := by
        have := ht.c10; have := ht.c01; have := ht.c00
        have h1 : ((F₁₀).filter (fun G => ¬ G ⊆ E)).card = (ground F).card + k - 1 - (R₁₀).card :=
          by omega
        have h2 : ((F₀₁).filter (fun G => ¬ G ⊆ E)).card = (ground F).card + k - 1 - (R₀₁).card :=
          by omega
        have h3 : ((F₀₀).filter (fun G => ¬ G ⊆ E)).card = (ground F).card + 1 - (D₀₀).card :=
          by omega
        rw [hb4, h1, h2, h3] at hinc
        omega
      have hS4 : 4 * ((ground F).card + k - 1) < 3 * ((R₁₀).card + (R₀₁).card) :=
        nested_atomic_b4_sum_arith h512 hk3 hk4 hR (by omega) hd_ub
          (by have := ht.c10; omega) (by have := ht.c01; omega) hinc'
      have hlow := wout_L_lower_of_qfull (F := F) (x := x) (y := y) (E := E) (E' := E') (a := 1)
        (fun G hG hGE hnot => by
          obtain ⟨g₁, g₂, hg, hnon, -, -⟩ := ht.proj_nested hF hsub hlarge hX₂ hY₂ hrealE' hG hGE
          obtain ⟨hu1, hv1⟩ := hnon hnot
          have h1 : ((F₁₀).filter (fun A => ¬ A ⊆ E)).card = (ground F).card + k - 1 - (R₁₀).card :=
            by have := ht.c10; omega
          have h2 : ((F₀₁).filter (fun A => ¬ A ⊆ E)).card = (ground F).card + k - 1 - (R₀₁).card :=
            by have := ht.c01; omega
          rw [h1] at hu1; rw [h2] at hv1
          by_contra hlt
          have hq2 := quota_sum_le_two_arith (by omega) hu1 hv1
          omega)
        (fun G hG hGE _ => by
          obtain ⟨g₁, g₂, hg, -, hu1, hv1⟩ := ht.proj_nested hF hsub hlarge hX₂ hY₂ hrealE' hG hGE
          have h1 : ((F₁₀).filter (fun A => ¬ A ⊆ E)).card = (ground F).card + k - 1 - (R₁₀).card :=
            by have := ht.c10; omega
          have h2 : ((F₀₁).filter (fun A => ¬ A ⊆ E)).card = (ground F).card + k - 1 - (R₀₁).card :=
            by have := ht.c01; omega
          rw [h1] at hu1; rw [h2] at hv1
          by_contra hlt
          obtain rfl : g₁ = 0 := by omega
          obtain rfl : g₂ = 0 := by omega
          have hq2 := quota_sum_le_two_arith (g₁ := 1) (g₂ := 1) (by norm_num) hu1 hv1
          omega)
      have hlow' : 3 * ((ground F).card + 1 - (D₀₀).card) ≤ ∑ z ∈ E', freq F₀₀ z +
          2 * (((F₀₀).filter (fun G => ¬ G ⊆ E)).filter (fun G => E \ E' ⊆ G)).card := by
        have := ht.c00; convert hlow using 2; omega
      have hqf := ht.card_qfull_le hF hsub hlarge hX₂ hY₂ hrealE'
      rw [hb4] at hW hpL4
      exact nested_atomic_b4_finish_arith h512 hk3 hk4 hR (by omega) hq1 hq4 hd_ub
        (by have := ht.c10; omega) (by have := ht.c01; omega) hinc' (by omega) hW hpL4 hWL hqf
        (by omega) hlow'

/-- Every nested `TwoZero` pair `E' ⊆ E` in bands `k = 3, 4` (`n ≥ 13`) has atomic smaller
complement `U \ E` and `n < 512`. -/
theorem nested_bounded (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h13 : 13 ≤ (ground F).card)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (hEE : E' ⊆ E) : AtomicBlock F E ∧ (ground F).card < 512 := by
  have hsub : E' ⊂ E := Finset.ssubset_iff_subset_ne.2 ⟨hEE, ht.ne_extra.symm⟩
  have hat : AtomicBlock F E := by
    by_contra hatt
    exact ht.nested_attached_absurd hF hk3 hk4 h13 htri hsub hatt
  refine ⟨hat, ?_⟩
  by_contra hge
  exact ht.nested_atomic_large_absurd hF hk3 hk4 (by omega) htri hsub hat

end TwoZero

end FranklHeightSix
