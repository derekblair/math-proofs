import MathProofs.FranklHeightSix.Band.Incomparable.Attached

/-!
# Incomparable exceptional members: both-atomic `n ≥ 1024` exclusion

Let `E, E'` be incomparable large realized extra members of a `TwoZero` pair in bands `k = 3, 4`
with both complements `B = U \ E` and `C = U \ E'` atomic (`AtomicBlock`), and not both of size
three. This module formalizes the analytic tail (`n ≥ 1024`) of `s4/ASYMPTOTIC.md` and
`s5/S5-INCOMPARABLE.md`:

* **Sum packing** (`sum_packing_incomparable`): `S_B + S_C ≤ 3R`, combined with the atomic
  three-cell incidence bounds to yield `6(d_B + d_C) ≥ n - 11k + 2`.
* **Outside weight bounds**: `W_out(BC) ≤ 2R` (`wout_bc_le`) and `W_out(B) ≤ c(R + 1)`
  (`wout_b_le_mul`).
* **Joint-top exposed-omission product** (`joint_top_bound`): assuming `d_C ≤ d_B`, the top
  `A_B = ⋃ D00(E)` meets `C` (else `D00(E) = D00(E')` inside `E ∩ E'`, contradicting `W_out(BC)`).
  Hence `|D00(E) ∩ D00(E')| ≤ 1`, the joint-top intersection `I = |A_B ∩ A_C|` satisfies
  `I(d_B + d_C - 3) ≤ 2R`, and joining exposed proper omissions yields
  `(d_B - I)(d_C - I) ≤ n + 1`, forcing `d_C ≤ 29`.
* **Direct join** (`direct_join_lower`): bootstrapping `d_B ≥ n/8` gives `c - 1 ≥ n/78`, hence
  `d_B ≥ n/3`. Joining a fixed `X₀ ∈ R10(E')` with exposed `C`-active members of `D00(E)` gives
  `r - u_C ≥ d_B - 2 - |A_B ∩ E'|` with `(d_B - 1)|A_B ∩ E'| ≤ 2R`, contradicting the atomic
  two-cell local cap `r - u_C ≤ 110`.
-/

namespace FranklHeightSix

open Finset

open scoped PairCells

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}

/-! ### Height-two avoidance and omission helpers -/

/-- In a union-closed family of height at most two, at most one member misses a given point of
its ground set. -/
theorem card_avoid_le_one_of_heightLE_two {D : Finset (Finset α)} (hcl : UnionClosed D)
    (hh : HeightLE D 2) {z : α} (hz : z ∈ ground D) : (D.filter (z ∉ ·)).card ≤ 1 := by
  refine card_le_one.2 fun A hA B hB => ?_
  obtain ⟨hAD, hzA⟩ := mem_filter.1 hA
  obtain ⟨hBD, hzB⟩ := mem_filter.1 hB
  by_contra hne
  have hU := union_eq_ground_of_heightLE_two hcl hh hAD hBD hne
  have hzU : z ∈ A ∪ B := hU.symm ▸ hz
  rcases mem_union.1 hzU with h' | h'
  · exact hzA h'
  · exact hzB h'

/-- In a union-closed family of height at most two, every point of the ground set has frequency at
least `|D| - 1`. -/
theorem freq_ge_of_heightLE_two {D : Finset (Finset α)} (hcl : UnionClosed D)
    (hh : HeightLE D 2) {z : α} (hz : z ∈ ground D) : D.card - 1 ≤ freq D z := by
  have h1 := freq_add_avoid D z
  have h2 := card_avoid_le_one_of_heightLE_two hcl hh hz
  omega

/-- In a union-closed family of height at most two, at most `|ground D ∩ S|` proper members have
their complement in `ground D` contained in `S`. -/
theorem card_omissions_subset_le {D : Finset (Finset α)} (hcl : UnionClosed D)
    (hh : HeightLE D 2) (S : Finset α) :
    ((D.erase (ground D)).filter (fun G => ground D \ G ⊆ S)).card ≤ (ground D ∩ S).card := by
  set Q := (D.erase (ground D)).filter (fun G => ground D \ G ⊆ S)
  rcases Q.eq_empty_or_nonempty with he | ⟨G₀, hG₀⟩
  · rw [he, card_empty]; exact Nat.zero_le _
  have hmiss : ∀ G ∈ Q, ∃ z ∈ ground D ∩ S, z ∉ G := by
    intro G hG
    obtain ⟨hGe, hsubS⟩ := mem_filter.1 hG
    obtain ⟨hne, hGD⟩ := mem_erase.1 hGe
    have hsub := subset_ground hGD
    obtain ⟨z, hzT, hzG⟩ := not_subset.1 fun h => hne (Subset.antisymm hsub h)
    exact ⟨z, mem_inter.2 ⟨hzT, hsubS (mem_sdiff.2 ⟨hzT, hzG⟩)⟩, hzG⟩
  obtain ⟨z₀, -, -⟩ := hmiss G₀ hG₀
  have : Nonempty α := ⟨z₀⟩
  choose! pick hpick using hmiss
  refine card_le_card_of_injOn pick (fun G hG => (hpick G (mem_coe.1 hG)).1) ?_
  intro G₁ hG₁ G₂ hG₂ heq
  by_contra hne
  have h1 := mem_erase.1 (mem_filter.1 (mem_coe.1 hG₁)).1
  have h2 := mem_erase.1 (mem_filter.1 (mem_coe.1 hG₂)).1
  have hU := union_eq_ground_of_heightLE_two hcl hh h1.2 h2.2 hne
  have hz : pick G₁ ∈ G₁ ∪ G₂ := hU.symm ▸ (mem_inter.1 (hpick G₁ (mem_coe.1 hG₁)).1).1
  rcases mem_union.1 hz with h' | h'
  · exact (hpick G₁ (mem_coe.1 hG₁)).2 h'
  · exact (heq ▸ (hpick G₂ (mem_coe.1 hG₂)).2) h'

namespace TwoZero

variable {x y : α} {E E' : Finset α} {k : ℕ}

/-- Sum packing for two incomparable large realized exceptional rectangles: `S_B + S_C ≤ 3R`. -/
theorem sum_packing_incomparable (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hlarge : 3 ≤ (ground F \ E).card)
    (hlarge' : 3 ≤ (ground F \ E').card)
    {X₁ Y₁ : Finset α} (hX₁ : X₁ ∈ F₁₀) (_hY₁ : Y₁ ∈ F₀₁) (hrealE : X₁ ∪ Y₁ = E)
    {X₂ Y₂ : Finset α} (hX₂ : X₂ ∈ F₁₀) (_hY₂ : Y₂ ∈ F₀₁) (hrealE' : X₂ ∪ Y₂ = E')
    {R : ℕ} (hR : R + 2 = (ground F).card + k) :
    (R₁₀).card + (R₀₁).card + ((F₁₀).filter (fun A => A ⊆ E')).card +
      ((F₀₁).filter (fun A => A ⊆ E')).card ≤ 3 * R := by
  have eX1 := LargeCross.filter_P10 (x := x)
    (ht.not_cy_subset_of_large hF hlarge hX₁ (hrealE ▸ subset_union_left))
  have eY1 := LargeCross.filter_P01 (y := y)
    (ht.not_cx_subset_of_large hF hlarge hX₁ (hrealE ▸ subset_union_left))
  have eX2 := LargeCross.filter_P10 (x := x)
    (ht.swap.not_cy_subset_of_large hF hlarge' hX₂ (hrealE' ▸ subset_union_left))
  have eY2 := LargeCross.filter_P01 (y := y)
    (ht.swap.not_cx_subset_of_large hF hlarge' hX₂ (hrealE' ▸ subset_union_left))
  have hR10 : (R₁₀).card ≤ R := by
    rw [← eX1]; exact (card_le_card (filter_subset _ _)).trans_eq (ht.card_P10 hF hR)
  have hR01 : (R₀₁).card ≤ R := by
    rw [← eY1]; exact (card_le_card (filter_subset _ _)).trans_eq (ht.card_P01 hF hR)
  have hR10' : ((F₁₀).filter (fun A => A ⊆ E')).card ≤ R := by
    rw [← eX2]; exact (card_le_card (filter_subset _ _)).trans_eq (ht.card_P10 hF hR)
  have hR01' : ((F₀₁).filter (fun A => A ⊆ E')).card ≤ R := by
    rw [← eY2]; exact (card_le_card (filter_subset _ _)).trans_eq (ht.card_P01 hF hR)
  have hdisj : Disjoint ((P₁₀).filter (fun A => A ⊆ E)) ((P₁₀).filter (fun A => A ⊆ E')) ∨
      Disjoint ((P₀₁).filter (fun A => A ⊆ E)) ((P₀₁).filter (fun A => A ⊆ E')) := by
    by_cases hX : Disjoint ((P₁₀).filter (fun A => A ⊆ E)) ((P₁₀).filter (fun A => A ⊆ E'))
    · exact Or.inl hX
    · refine Or.inr ?_
      by_contra hY
      obtain ⟨A, hA, hA'⟩ : ∃ A, A ∈ (P₁₀).filter (fun A => A ⊆ E) ∧
          A ∈ (P₁₀).filter (fun A => A ⊆ E') := by
        by_contra hno; push Not at hno; exact hX (disjoint_left.2 fun A hA hA' => hno A hA hA')
      obtain ⟨B, hB, hB'⟩ : ∃ B, B ∈ (P₀₁).filter (fun A => A ⊆ E) ∧
          B ∈ (P₀₁).filter (fun A => A ⊆ E') := by
        by_contra hno; push Not at hno; exact hY (disjoint_left.2 fun B hB hB' => hno B hB hB')
      have hU := ht.union_eq_incomparable hF hinc hlarge (mem_of_mem_erase (mem_filter.1 hA).1)
        (mem_of_mem_erase (mem_filter.1 hB).1) (mem_filter.1 hA).2 (mem_filter.1 hB).2
      have hU' := ht.swap.union_eq_incomparable hF ⟨hinc.2, hinc.1⟩ hlarge'
        (mem_of_mem_erase (mem_filter.1 hA').1) (mem_of_mem_erase (mem_filter.1 hB').1)
        (mem_filter.1 hA').2 (mem_filter.1 hB').2
      exact ht.ne_extra (hU.symm.trans hU')
  rcases hdisj with hX | hY
  · have hc := card_le_card (union_subset (filter_subset (fun A => A ⊆ E) P₁₀)
      (filter_subset (fun A => A ⊆ E') P₁₀))
    rw [card_union_of_disjoint hX, eX1, eX2, ht.card_P10 hF hR] at hc
    omega
  · have hc := card_le_card (union_subset (filter_subset (fun A => A ⊆ E) P₀₁)
      (filter_subset (fun A => A ⊆ E') P₀₁))
    rw [card_union_of_disjoint hY, eY1, eY2, ht.card_P01 hF hR] at hc
    omega

/-- Weight outside both incomparable complements: `W_out(BC) ≤ 2R`. -/
theorem wout_bc_le (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hlarge : 3 ≤ (ground F \ E).card)
    (hlarge' : 3 ≤ (ground F \ E').card) {R : ℕ} (hR : R + 2 = (ground F).card + k)
    (hRpos : 0 < R) : ∑ z ∈ E ∩ E', freq F₀₀ z ≤ 2 * R := by
  have havg := ht.avg_uncapped hF hR (E ∩ E')
  have hpair := ht.pair_sum_le_incomparable_set hF hinc hlarge hlarge' (erase_subset _ _)
    (erase_subset _ _) (ht.card_P10 hF hR) (ht.card_P01 hF hR) (V := E ∩ E')
    (inter_subset_left.trans ht.E_subset)
  rw [sdiff_eq_empty_iff_subset.2 inter_subset_left,
    sdiff_eq_empty_iff_subset.2 inter_subset_right, card_empty, zero_mul, zero_mul, zero_add,
    zero_add] at hpair
  have he : (∑ z ∈ E ∩ E', ((if z ∈ E then 0 else 1) + if z ∈ E' then 0 else 1)) = 0 :=
    sum_eq_zero fun z hz => by
      rw [ite_eq_left (mem_inter.1 hz).1, ite_eq_left (mem_inter.1 hz).2, add_zero]
  rw [he, mul_zero, add_zero] at havg
  exact Nat.le_of_mul_le_mul_left (c := R) (by nlinarith [havg, hpair]) hRpos

/-- Weight outside `B` in an incomparable pair: `W_out(B) ≤ c(R + 1)`. -/
theorem wout_b_le_mul (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hlarge : 3 ≤ (ground F \ E).card)
    (hlarge' : 3 ≤ (ground F \ E').card) {R : ℕ} (hR : R + 2 = (ground F).card + k)
    (hRpos : 0 < R) : ∑ z ∈ E, freq F₀₀ z ≤ (ground F \ E').card * (R + 1) := by
  have havg := ht.avg_uncapped hF hR E
  have hpair := ht.pair_sum_le_incomparable_set hF hinc hlarge hlarge' (erase_subset _ _)
    (erase_subset _ _) (ht.card_P10 hF hR) (ht.card_P01 hF hR) ht.E_subset
  rw [Finset.sdiff_self, card_empty, zero_mul, zero_add] at hpair
  have hEE' : (E \ E').card ≤ (ground F \ E').card :=
    card_le_card (sdiff_subset_sdiff ht.E_subset (subset_refl E'))
  have he : (∑ z ∈ E, ((if z ∈ E then 0 else 1) + if z ∈ E' then 0 else 1)) = (E \ E').card := by
    have hcongr : ∑ z ∈ E, ((if z ∈ E then 0 else 1) + if z ∈ E' then 0 else 1) =
        ∑ z ∈ E, if z ∈ E' then 0 else 1 :=
      sum_congr rfl fun z hz => by rw [ite_eq_left hz, zero_add]
    rw [hcongr, sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_one,
      ← sdiff_eq_filter]
  rw [he] at havg
  have hPC_le : ((P₁₀).filter (fun A => A ⊆ E')).card * ((P₀₁).filter (fun A => A ⊆ E')).card ≤
      R * R := Nat.mul_le_mul
    ((card_le_card (filter_subset _ _)).trans_eq (ht.card_P10 hF hR))
    ((card_le_card (filter_subset _ _)).trans_eq (ht.card_P01 hF hR))
  set PC := ((P₁₀).filter (fun A => A ⊆ E')).card * ((P₀₁).filter (fun A => A ⊆ E')).card
  have h1 : (E \ E').card * PC ≤ (ground F \ E').card * PC := Nat.mul_le_mul_right PC hEE'
  have h2 : (ground F \ E').card * PC = ((ground F \ E').card - 2) * PC + 2 * PC := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have h3 : ((ground F \ E').card - 2) * PC ≤ ((ground F \ E').card - 2) * (R * R) :=
    Nat.mul_le_mul_left _ hPC_le
  have h4 : ((ground F \ E').card - 2) * (R * R) + 2 * (R * R) =
      (ground F \ E').card * (R * R) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have h5 : R * (E \ E').card ≤ R * (ground F \ E').card := Nat.mul_le_mul_left R hEE'
  refine Nat.le_of_mul_le_mul_left (c := R) ?_ hRpos
  nlinarith [havg, hpair, h1, h2, h3, h4, h5]

/-- If the top of `D00(E)` meets `U \ E'`, then `D00(E)` and `D00(E')` share at most one
member. -/
theorem inter_D00_card_le_one (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hlarge : 3 ≤ (ground F \ E).card) {X₁ : Finset α} (hX₁ : X₁ ∈ F₁₀) (hX₁E : X₁ ⊆ E)
    (hmeet : ¬ ground D₀₀ ⊆ E') :
    (D₀₀ ∩ (F₀₀).filter (fun A => A ⊆ E')).card ≤ 1 := by
  obtain ⟨z₀, hz₀A, hz₀E'⟩ := not_subset.1 hmeet
  refine (card_le_card (show D₀₀ ∩ (F₀₀).filter (fun A => A ⊆ E') ⊆
      (D₀₀).filter (z₀ ∉ ·) from fun G hG => ?_)).trans
    (card_avoid_le_one_of_heightLE_two (LargeCross.unionClosed_D00 hF)
      (ht.heightLE_D00_two hF hlarge hX₁ hX₁E) hz₀A)
  obtain ⟨hG1, hG2⟩ := mem_inter.1 hG
  exact mem_filter.2 ⟨hG1, fun hzG => hz₀E' ((mem_filter.1 hG2).2 hzG)⟩

/-- **Joint-top exposed-omission product.** When `A_B = ⋃ D00(E)` meets `U \ E'` and both
avoidance families are nonempty, `I = |A_B ∩ A_C|` satisfies `I(d_B + d_C - 3) ≤ 2R` and
`(d_B - I)(d_C - I) ≤ n + 1`. -/
theorem joint_top_bound (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hlarge : 3 ≤ (ground F \ E).card)
    (hlarge' : 3 ≤ (ground F \ E').card)
    {X₁ : Finset α} (hX₁ : X₁ ∈ F₁₀) (hX₁E : X₁ ⊆ E)
    {X₂ : Finset α} (hX₂ : X₂ ∈ F₁₀) (hX₂E' : X₂ ⊆ E')
    {R : ℕ} (hR : R + 2 = (ground F).card + k) (hRpos : 0 < R)
    (hne₁ : (D₀₀).Nonempty) (hne₂ : ((F₀₀).filter (fun A => A ⊆ E')).Nonempty)
    (hmeet : ¬ ground D₀₀ ⊆ E') :
    let D₂ := (F₀₀).filter (fun A => A ⊆ E')
    let I := (ground D₀₀ ∩ ground D₂).card
    I * ((D₀₀).card + D₂.card - 3) ≤ 2 * R ∧
      ((D₀₀).card - I) * (D₂.card - I) ≤ (ground F).card + 1 := by
  intro D₂ I
  have hcl₁ := LargeCross.unionClosed_D00 (F := F) (x := x) (y := y) (E := E) hF
  have hcl₂ := LargeCross.unionClosed_D00 (F := F) (x := x) (y := y) (E := E') hF
  have hh₁ := ht.heightLE_D00_two hF hlarge hX₁ hX₁E
  have hh₂ := ht.swap.heightLE_D00_two hF hlarge' hX₂ hX₂E'
  have hA₁_mem : ground D₀₀ ∈ D₀₀ := hcl₁.ground_mem hne₁
  have hA₂_mem : ground D₂ ∈ D₂ := hcl₂.ground_mem hne₂
  have hA₁_sub : ground D₀₀ ⊆ E := fun z hz => by
    obtain ⟨G, hG, hzG⟩ := mem_ground.1 hz; exact (mem_filter.1 hG).2 hzG
  have hA₂_sub : ground D₂ ⊆ E' := fun z hz => by
    obtain ⟨G, hG, hzG⟩ := mem_ground.1 hz; exact (mem_filter.1 hG).2 hzG
  have hov := ht.inter_D00_card_le_one hF hlarge hX₁ hX₁E hmeet
  constructor
  · -- Part 1: `I * (d_B + d_C - 3) ≤ 2R`
    have hpt : ∀ z ∈ ground D₀₀ ∩ ground D₂, (D₀₀).card + D₂.card - 3 ≤ freq F₀₀ z := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := mem_inter.1 hz
      have hf1 := freq_ge_of_heightLE_two hcl₁ hh₁ hz1
      have hf2 : D₂.card - 1 ≤ freq D₂ z := freq_ge_of_heightLE_two hcl₂ hh₂ hz2
      have hfu : freq D₀₀ z + freq D₂ z = freq (D₀₀ ∪ D₂) z + freq (D₀₀ ∩ D₂) z := by
        unfold freq
        have hu : (D₀₀ ∪ D₂).filter (z ∈ ·) = (D₀₀).filter (z ∈ ·) ∪ D₂.filter (z ∈ ·) :=
          filter_union _ _ _
        have hi : (D₀₀ ∩ D₂).filter (z ∈ ·) = (D₀₀).filter (z ∈ ·) ∩ D₂.filter (z ∈ ·) := by
          ext A; simp only [mem_filter, mem_inter]; tauto
        rw [hu, hi]
        exact (card_union_add_card_inter _ _).symm
      have hsub : D₀₀ ∪ D₂ ⊆ F₀₀ := union_subset (filter_subset _ _) (filter_subset _ _)
      have hfm := freq_mono hsub z
      have hfi : freq (D₀₀ ∩ D₂) z ≤ 1 :=
        (card_le_card (filter_subset _ _)).trans hov
      omega
    have hsum : I * ((D₀₀).card + D₂.card - 3) ≤ ∑ z ∈ ground D₀₀ ∩ ground D₂, freq F₀₀ z := by
      have := card_nsmul_le_sum (ground D₀₀ ∩ ground D₂) (freq F₀₀) ((D₀₀).card + D₂.card - 3) hpt
      simpa [smul_eq_mul] using this
    have hle : ∑ z ∈ ground D₀₀ ∩ ground D₂, freq F₀₀ z ≤ ∑ z ∈ E ∩ E', freq F₀₀ z :=
      sum_le_sum_of_subset (inter_subset_inter hA₁_sub hA₂_sub)
    exact (hsum.trans hle).trans (ht.wout_bc_le hF hinc hlarge hlarge' hR hRpos)
  · -- Part 2: `(d_B - I) * (d_C - I) ≤ n + 1`
    set S₁ := ((D₀₀).erase (ground D₀₀)).filter (fun G => ¬ (ground D₀₀ \ G ⊆ ground D₂))
    set S₂ := (D₂.erase (ground D₂)).filter (fun H => ¬ (ground D₂ \ H ⊆ ground D₀₀))
    set T₁ := insert (ground D₀₀) S₁
    set T₂ := insert (ground D₂) S₂
    have hT₁_card : (D₀₀).card - I ≤ T₁.card := by
      have hnot : ground D₀₀ ∉ S₁ := fun hm => (mem_erase.1 (mem_filter.1 hm).1).1 rfl
      have hc : (((D₀₀).erase (ground D₀₀)).filter (fun G => ground D₀₀ \ G ⊆ ground D₂)).card +
          S₁.card = ((D₀₀).erase (ground D₀₀)).card :=
        card_filter_add_card_filter_not (s := (D₀₀).erase (ground D₀₀))
          (fun G => ground D₀₀ \ G ⊆ ground D₂)
      have hle : (((D₀₀).erase (ground D₀₀)).filter (fun G => ground D₀₀ \ G ⊆ ground D₂)).card ≤
          I := card_omissions_subset_le hcl₁ hh₁ (ground D₂)
      have he := card_erase_add_one hA₁_mem
      rw [card_insert_of_notMem hnot]
      omega
    have hT₂_card : D₂.card - I ≤ T₂.card := by
      have hnot : ground D₂ ∉ S₂ := fun hm => (mem_erase.1 (mem_filter.1 hm).1).1 rfl
      have hc : ((D₂.erase (ground D₂)).filter (fun H => ground D₂ \ H ⊆ ground D₀₀)).card +
          S₂.card = (D₂.erase (ground D₂)).card :=
        card_filter_add_card_filter_not (s := D₂.erase (ground D₂))
          (fun H => ground D₂ \ H ⊆ ground D₀₀)
      have hle : ((D₂.erase (ground D₂)).filter (fun H => ground D₂ \ H ⊆ ground D₀₀)).card ≤
          I := by
        refine (card_omissions_subset_le hcl₂ hh₂ (ground D₀₀)).trans_eq ?_
        rw [inter_comm]
      have he := card_erase_add_one hA₂_mem
      rw [card_insert_of_notMem hnot]
      omega
    have hT₁_sub : ∀ G ∈ T₁, G ∈ D₀₀ := fun G hG => by
      rcases mem_insert.1 hG with rfl | hG
      · exact hA₁_mem
      · exact mem_of_mem_erase (mem_filter.1 hG).1
    have hT₂_sub : ∀ H ∈ T₂, H ∈ D₂ := fun H hH => by
      rcases mem_insert.1 hH with rfl | hH
      · exact hA₂_mem
      · exact mem_of_mem_erase (mem_filter.1 hH).1
    have hinj₁ : ∀ G ∈ T₁, ∀ G' ∈ T₁, G ∩ (ground D₀₀ \ ground D₂) =
        G' ∩ (ground D₀₀ \ ground D₂) → G = G' := by
      intro G hG G' hG' heq
      by_contra hne
      have hstep : ∀ X ∈ S₁, ∀ Y ∈ T₁, X ≠ Y →
          X ∩ (ground D₀₀ \ ground D₂) = Y ∩ (ground D₀₀ \ ground D₂) → False := by
        intro X hX Y hY hXY hE
        obtain ⟨z, hz1, hz2⟩ := not_subset.1 (mem_filter.1 hX).2
        obtain ⟨hzA, hzX⟩ := mem_sdiff.1 hz1
        have hzD : z ∈ ground D₀₀ \ ground D₂ := mem_sdiff.2 ⟨hzA, hz2⟩
        have hzY : z ∉ Y := fun h => by
          have : z ∈ X ∩ (ground D₀₀ \ ground D₂) := hE ▸ mem_inter.2 ⟨h, hzD⟩
          exact hzX (mem_inter.1 this).1
        have hzU : z ∈ X ∪ Y :=
          (union_eq_ground_of_heightLE_two hcl₁ hh₁ (mem_of_mem_erase (mem_filter.1 hX).1)
            (hT₁_sub Y hY) hXY).symm ▸ hzA
        rcases mem_union.1 hzU with h' | h'
        · exact hzX h'
        · exact hzY h'
      rcases mem_insert.1 hG with rfl | hGS
      · rcases mem_insert.1 hG' with rfl | hG'S
        · exact hne rfl
        · exact hstep G' hG'S (ground D₀₀) (mem_insert_self _ _) (Ne.symm hne) heq.symm
      · exact hstep G hGS G' hG' hne heq
    have hinj₂ : ∀ H ∈ T₂, ∀ H' ∈ T₂, H ∩ (ground D₂ \ ground D₀₀) =
        H' ∩ (ground D₂ \ ground D₀₀) → H = H' := by
      intro H hH H' hH' heq
      by_contra hne
      have hstep : ∀ X ∈ S₂, ∀ Y ∈ T₂, X ≠ Y →
          X ∩ (ground D₂ \ ground D₀₀) = Y ∩ (ground D₂ \ ground D₀₀) → False := by
        intro X hX Y hY hXY hE
        obtain ⟨z, hz1, hz2⟩ := not_subset.1 (mem_filter.1 hX).2
        obtain ⟨hzA, hzX⟩ := mem_sdiff.1 hz1
        have hzD : z ∈ ground D₂ \ ground D₀₀ := mem_sdiff.2 ⟨hzA, hz2⟩
        have hzY : z ∉ Y := fun h => by
          have : z ∈ X ∩ (ground D₂ \ ground D₀₀) := hE ▸ mem_inter.2 ⟨h, hzD⟩
          exact hzX (mem_inter.1 this).1
        have hzU : z ∈ X ∪ Y :=
          (union_eq_ground_of_heightLE_two hcl₂ hh₂ (mem_of_mem_erase (mem_filter.1 hX).1)
            (hT₂_sub Y hY) hXY).symm ▸ hzA
        rcases mem_union.1 hzU with h' | h'
        · exact hzX h'
        · exact hzY h'
      rcases mem_insert.1 hH with rfl | hHS
      · rcases mem_insert.1 hH' with rfl | hH'S
        · exact hne rfl
        · exact hstep H' hH'S (ground D₂) (mem_insert_self _ _) (Ne.symm hne) heq.symm
      · exact hstep H hHS H' hH' hne heq
    have hprod : (T₁ ×ˢ T₂).card ≤ (F₀₀).card := by
      refine card_le_card_of_injOn (fun p => p.1 ∪ p.2) ?_ ?_
      · intro p hp
        obtain ⟨h1, h2⟩ := mem_product.1 (mem_coe.1 hp)
        exact mem_coe.2 (hF.unionClosed_cell00 _ (mem_filter.1 (hT₁_sub p.1 h1)).1 _
          (mem_filter.1 (hT₂_sub p.2 h2)).1)
      · intro p hp q hq heq
        obtain ⟨hp1, hp2⟩ := mem_product.1 (mem_coe.1 hp)
        obtain ⟨hq1, hq2⟩ := mem_product.1 (mem_coe.1 hq)
        have h1 : p.1 ∩ (ground D₀₀ \ ground D₂) = q.1 ∩ (ground D₀₀ \ ground D₂) := by
          ext z
          have hmem := Iff.of_eq (congrArg (z ∈ ·) heq)
          simp only [mem_inter, mem_union, mem_sdiff] at hmem ⊢
          constructor
          · rintro ⟨hzp1, hzA1, hzA2⟩
            refine ⟨?_, hzA1, hzA2⟩
            rcases hmem.1 (Or.inl hzp1) with h' | h'
            · exact h'
            · exact (hzA2 (subset_ground (hT₂_sub q.2 hq2) h')).elim
          · rintro ⟨hzq1, hzA1, hzA2⟩
            refine ⟨?_, hzA1, hzA2⟩
            rcases hmem.2 (Or.inl hzq1) with h' | h'
            · exact h'
            · exact (hzA2 (subset_ground (hT₂_sub p.2 hp2) h')).elim
        have h2 : p.2 ∩ (ground D₂ \ ground D₀₀) = q.2 ∩ (ground D₂ \ ground D₀₀) := by
          ext z
          have hmem := Iff.of_eq (congrArg (z ∈ ·) heq)
          simp only [mem_inter, mem_union, mem_sdiff] at hmem ⊢
          constructor
          · rintro ⟨hzp2, hzA2, hzA1⟩
            refine ⟨?_, hzA2, hzA1⟩
            rcases hmem.1 (Or.inr hzp2) with h' | h'
            · exact (hzA1 (subset_ground (hT₁_sub q.1 hq1) h')).elim
            · exact h'
          · rintro ⟨hzq2, hzA2, hzA1⟩
            refine ⟨?_, hzA2, hzA1⟩
            rcases hmem.2 (Or.inr hzq2) with h' | h'
            · exact (hzA1 (subset_ground (hT₁_sub p.1 hp1) h')).elim
            · exact h'
        exact Prod.ext (hinj₁ p.1 hp1 q.1 hq1 h1) (hinj₂ p.2 hp2 q.2 hq2 h2)
    rw [card_product, ht.c00] at hprod
    exact (Nat.mul_le_mul hT₁_card hT₂_card).trans hprod

/-- **Direct join lower bound.** Joining a fixed `X₀ ∈ R10(E')` with exposed `C`-active proper
members of `D00(E)` yields `d_B ≤ (r - u_C) + 2 + |A_B ∩ E'|` with `(d_B - 1)|A_B ∩ E'| ≤ 2R`. -/
theorem direct_join_lower (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hlarge : 3 ≤ (ground F \ E).card)
    (hlarge' : 3 ≤ (ground F \ E').card)
    {X₁ : Finset α} (hX₁ : X₁ ∈ F₁₀) (hX₁E : X₁ ⊆ E)
    {X₂ : Finset α} (hX₂ : X₂ ∈ F₁₀) (hX₂E' : X₂ ⊆ E')
    {R : ℕ} (hR : R + 2 = (ground F).card + k) (hRpos : 0 < R)
    (hne₁ : (D₀₀).Nonempty) (hmeet : ¬ ground D₀₀ ⊆ E') :
    ((D₀₀).card - 1) * (ground D₀₀ ∩ E').card ≤ 2 * R ∧
      (D₀₀).card ≤ ((F₁₀).filter (fun A => ¬ A ⊆ E')).card + 2 + (ground D₀₀ ∩ E').card := by
  have hcl₁ := LargeCross.unionClosed_D00 (F := F) (x := x) (y := y) (E := E) hF
  have hh₁ := ht.heightLE_D00_two hF hlarge hX₁ hX₁E
  have hA₁_mem : ground D₀₀ ∈ D₀₀ := hcl₁.ground_mem hne₁
  have hA₁_sub : ground D₀₀ ⊆ E := fun z hz => by
    obtain ⟨G, hG, hzG⟩ := mem_ground.1 hz; exact (mem_filter.1 hG).2 hzG
  constructor
  · have hpt : ∀ z ∈ ground D₀₀ ∩ E', (D₀₀).card - 1 ≤ freq F₀₀ z := fun z hz =>
      (freq_ge_of_heightLE_two hcl₁ hh₁ (mem_inter.1 hz).1).trans
        (freq_mono (filter_subset _ _) z)
    have hsum : (ground D₀₀ ∩ E').card * ((D₀₀).card - 1) ≤
        ∑ z ∈ ground D₀₀ ∩ E', freq F₀₀ z := by
      have := card_nsmul_le_sum (ground D₀₀ ∩ E') (freq F₀₀) ((D₀₀).card - 1) hpt
      simpa [smul_eq_mul] using this
    have hle : ∑ z ∈ ground D₀₀ ∩ E', freq F₀₀ z ≤ ∑ z ∈ E ∩ E', freq F₀₀ z :=
      sum_le_sum_of_subset (inter_subset_inter hA₁_sub (subset_refl E'))
    rw [mul_comm]
    exact (hsum.trans hle).trans (ht.wout_bc_le hF hinc hlarge hlarge' hR hRpos)
  · set UB := ((D₀₀).erase (ground D₀₀)).filter (fun G => ¬ (ground D₀₀ \ G ⊆ X₂) ∧ ¬ G ⊆ E')
    have hUB_inj : UB.card ≤ ((F₁₀).filter (fun A => ¬ A ⊆ E')).card := by
      obtain ⟨hX₂F, hxX₂, hyX₂⟩ := mem_filter.1 hX₂
      refine card_le_card_of_injOn (fun G => X₂ ∪ G) ?_ ?_
      · intro G hG
        obtain ⟨hGe, -, hGE'⟩ := mem_filter.1 (mem_coe.1 hG)
        obtain ⟨hGF, -, hyG⟩ := mem_filter.1 (mem_filter.1 (mem_of_mem_erase hGe)).1
        exact mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨hF.counterexample.closed _ hX₂F _ hGF,
          mem_union_left _ hxX₂, by rw [mem_union, not_or]; exact ⟨hyX₂, hyG⟩⟩,
          fun h' => hGE' (subset_union_right.trans h')⟩)
      · intro G₁ hG₁ G₂ hG₂ heq
        by_contra hne
        obtain ⟨hG₁e, hnotX, -⟩ := mem_filter.1 (mem_coe.1 hG₁)
        obtain ⟨hG₂e, -, -⟩ := mem_filter.1 (mem_coe.1 hG₂)
        obtain ⟨z, hz1, hzX⟩ := not_subset.1 hnotX
        obtain ⟨hzA, hzG₁⟩ := mem_sdiff.1 hz1
        have hU := union_eq_ground_of_heightLE_two hcl₁ hh₁ (mem_of_mem_erase hG₁e)
          (mem_of_mem_erase hG₂e) hne
        have hzG₂ : z ∈ G₂ := by
          have : z ∈ G₁ ∪ G₂ := hU.symm ▸ hzA
          rcases mem_union.1 this with h' | h'
          · exact (hzG₁ h').elim
          · exact h'
        dsimp only at heq
        have hzL : z ∈ X₂ ∪ G₁ := heq ▸ mem_union_right _ hzG₂
        rcases mem_union.1 hzL with h' | h'
        · exact hzX h'
        · exact hzG₁ h'
    have hsub_all : (D₀₀).erase (ground D₀₀) ⊆
        UB ∪ (((D₀₀).erase (ground D₀₀)).filter (fun G => ground D₀₀ \ G ⊆ X₂)) ∪
          (((D₀₀).erase (ground D₀₀)).filter (fun G => G ⊆ E')) := by
      intro G hG
      by_cases h1 : ground D₀₀ \ G ⊆ X₂
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hG, h1⟩))
      · by_cases h2 : G ⊆ E'
        · exact mem_union_right _ (mem_filter.2 ⟨hG, h2⟩)
        · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hG, h1, h2⟩))
    have hc_all := card_le_card hsub_all
    have hc_u1 := card_union_le (UB ∪ (((D₀₀).erase (ground D₀₀)).filter
      (fun G => ground D₀₀ \ G ⊆ X₂))) (((D₀₀).erase (ground D₀₀)).filter (fun G => G ⊆ E'))
    have hc_u2 := card_union_le UB
      (((D₀₀).erase (ground D₀₀)).filter (fun G => ground D₀₀ \ G ⊆ X₂))
    have hc_om : (((D₀₀).erase (ground D₀₀)).filter (fun G => ground D₀₀ \ G ⊆ X₂)).card ≤
        (ground D₀₀ ∩ E').card :=
      (card_omissions_subset_le hcl₁ hh₁ X₂).trans
        (card_le_card (inter_subset_inter (subset_refl _) hX₂E'))
    have hc_ov : (((D₀₀).erase (ground D₀₀)).filter (fun G => G ⊆ E')).card ≤ 1 := by
      refine (card_le_card ?_).trans (ht.inter_D00_card_le_one hF hlarge hX₁ hX₁E hmeet)
      intro G hG
      obtain ⟨hGe, hGE'⟩ := mem_filter.1 hG
      have hGD := mem_of_mem_erase hGe
      exact mem_inter.2 ⟨hGD, mem_filter.2 ⟨(mem_filter.1 hGD).1, hGE'⟩⟩
    have he := card_erase_add_one hA₁_mem
    omega

/-- Both-atomic `n ≥ 1024` exclusion with `d_C ≤ d_B`. -/
theorem incomparable_both_atomic_large_le (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h1024 : 1024 ≤ (ground F).card)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hat : AtomicBlock F E) (hat' : AtomicBlock F E')
    (h4 : 4 ≤ (ground F \ E).card ∨ 4 ≤ (ground F \ E').card)
    (hdle : ((F₀₀).filter (fun A => A ⊆ E')).card ≤ (D₀₀).card) : False := by
  obtain ⟨X₁, hX₁, Y₁, hY₁, hrealE, X₂, hX₂, Y₂, hY₂, hrealE', hlarge, hlarge'⟩ :=
    ht.realized_both hF hk3 hk4 (by omega)
  obtain ⟨R, hR⟩ : ∃ R, R + 2 = (ground F).card + k := ⟨(ground F).card + k - 2, by omega⟩
  have hpack := ht.sum_packing_incomparable hF hinc hlarge hlarge'
    hX₁ hY₁ hrealE hX₂ hY₂ hrealE' hR
  have hc10 := card_filter_add_card_filter_not (s := F₁₀) (fun A => A ⊆ E)
  have hc01 := card_filter_add_card_filter_not (s := F₀₁) (fun A => A ⊆ E)
  have hc00 := card_filter_add_card_filter_not (s := F₀₀) (fun A => A ⊆ E)
  have hc10' := card_filter_add_card_filter_not (s := F₁₀) (fun A => A ⊆ E')
  have hc01' := card_filter_add_card_filter_not (s := F₀₁) (fun A => A ⊆ E')
  have hc00' := card_filter_add_card_filter_not (s := F₀₀) (fun A => A ⊆ E')
  have hincB_raw := ht.incidence_three_cells hF hinc.2 hat
  have hincC_raw := ht.swap.incidence_three_cells hF hinc.1 hat'
  have hhB : ((ground F \ E) \ E').card ≤ 1 :=
    ht.trace_of_not_subset hF hinc.2 hat ht.swap.E_mem hinc.1
  have hhC : ((ground F \ E') \ E).card ≤ 1 :=
    ht.swap.trace_of_not_subset hF hinc.1 hat' ht.E_mem hinc.2
  have hincB : ((ground F \ E).card - 1) *
      (2 * ((ground F).card + k - 1) - ((R₁₀).card + (R₀₁).card) +
        ((ground F).card + 1 - (D₀₀).card)) ≤
      (ground F \ E).card * ((ground F).card + 1 + k) + 1 := by
    have := ht.c10; have := ht.c01; have := ht.c00
    have heq : ((F₁₀).filter (fun G => ¬ G ⊆ E)).card +
        ((F₀₁).filter (fun G => ¬ G ⊆ E)).card + ((F₀₀).filter (fun G => ¬ G ⊆ E)).card =
        2 * ((ground F).card + k - 1) - ((R₁₀).card + (R₀₁).card) +
          ((ground F).card + 1 - (D₀₀).card) := by omega
    rw [heq] at hincB_raw; omega
  have hincC : ((ground F \ E').card - 1) *
      (2 * ((ground F).card + k - 1) -
        (((F₁₀).filter (fun A => A ⊆ E')).card + ((F₀₁).filter (fun A => A ⊆ E')).card) +
        ((ground F).card + 1 - ((F₀₀).filter (fun A => A ⊆ E')).card)) ≤
      (ground F \ E').card * ((ground F).card + 1 + k) + 1 := by
    have := ht.c10; have := ht.c01; have := ht.c00
    have heq : ((F₁₀).filter (fun G => ¬ G ⊆ E')).card +
        ((F₀₁).filter (fun G => ¬ G ⊆ E')).card + ((F₀₀).filter (fun G => ¬ G ⊆ E')).card =
        2 * ((ground F).card + k - 1) -
          (((F₁₀).filter (fun A => A ⊆ E')).card + ((F₀₁).filter (fun A => A ⊆ E')).card) +
          ((ground F).card + 1 - ((F₀₀).filter (fun A => A ⊆ E')).card) := by omega
    rw [heq] at hincC_raw; omega
  have hdsum := both_atomic_dsum_arith hlarge hlarge' h4 hR (by omega)
    (by omega) (by have := ht.c10; have := ht.c01; omega)
    (by have := ht.c10; have := ht.c01; omega)
    (by have := ht.c00; omega) (by have := ht.c00; omega) hincB hincC
  have hne₁ : (D₀₀).Nonempty := by rw [← card_pos]; omega
  -- `A_B` meets `C = U \ E'`
  have hmeet : ¬ ground D₀₀ ⊆ E' := by
    intro hsubE'
    have hDsub : D₀₀ ⊆ (F₀₀).filter (fun A => A ⊆ E') := fun G hG =>
      mem_filter.2 ⟨(mem_filter.1 hG).1, (subset_ground hG).trans hsubE'⟩
    have hEq : (D₀₀).card = ((F₀₀).filter (fun A => A ⊆ E')).card :=
      le_antisymm (card_le_card hDsub) hdle
    have hsq := sq_le_sum_card_of_heightLE_two (LargeCross.unionClosed_D00 hF)
      (ht.heightLE_D00_two hF hlarge hX₁ (hrealE ▸ subset_union_left))
    have hcard_le : ∑ G ∈ D₀₀, G.card ≤ ∑ z ∈ E ∩ E', freq F₀₀ z := by
      rw [sum_freq_eq_sum_card_inter]
      refine (sum_le_sum fun G hG => ?_).trans (sum_le_sum_of_subset (filter_subset _ _))
      have hGEE' : G ⊆ E ∩ E' :=
        subset_inter (mem_filter.1 hG).2 ((subset_ground hG).trans hsubE')
      rw [inter_eq_right.2 hGEE']
    have h2R := ht.wout_bc_le hF hinc hlarge hlarge' hR (by omega)
    rw [← hEq] at hdsum
    exact both_atomic_top_meets_arith h1024 hk3 hk4 hR hdsum (hsq.trans (hcard_le.trans h2R))
  -- Upper bound `d_C ≤ 29`
  have hdC29 : ((F₀₀).filter (fun A => A ⊆ E')).card ≤ 29 := by
    by_cases hne₂ : ((F₀₀).filter (fun A => A ⊆ E')).Nonempty
    · obtain ⟨hI, hprod⟩ := ht.joint_top_bound hF hinc hlarge hlarge'
        hX₁ (hrealE ▸ subset_union_left) hX₂ (hrealE' ▸ subset_union_left) hR (by omega)
        hne₁ hne₂ hmeet
      exact both_atomic_dC_ub_arith h1024 hk3 hk4 hR hdsum hdle hI hprod
    · rw [not_nonempty_iff_eq_empty.1 hne₂, card_empty]; omega
  -- Bootstrap `c - 1 ≥ n/78`
  have hsqB : ((D₀₀).card - 1) ^ 2 ≤ (ground F \ E').card * (R + 1) :=
    (ht.sq_le_wout hF hlarge hX₁ (hrealE ▸ subset_union_left)).trans
      (ht.wout_b_le_mul hF hinc hlarge hlarge' hR (by omega))
  obtain ⟨-, hc79⟩ := both_atomic_c_lb_arith h1024 hk3 hk4 hR hdsum hdC29 hsqB
  -- Direct join + atomic two-cell cap on `C`
  obtain ⟨hO, hjoin⟩ := ht.direct_join_lower hF hinc hlarge hlarge'
    hX₁ (hrealE ▸ subset_union_left) hX₂ (hrealE' ▸ subset_union_left) hR (by omega) hne₁ hmeet
  have hcapC_raw := ht.swap.incidence_two_cells_left hF hinc.1 hat'
  have hcapC : ((ground F \ E').card - 1) *
      (((ground F).card + k - 1) - ((F₁₀).filter (fun A => A ⊆ E')).card +
        ((ground F).card + 1 - ((F₀₀).filter (fun A => A ⊆ E')).card)) ≤
      (ground F \ E').card * ((ground F).card + k - 1) := by
    have := ht.c10; have := ht.c00
    have h1 : ((F₁₀).filter (fun G => ¬ G ⊆ E')).card =
        (ground F).card + k - 1 - ((F₁₀).filter (fun A => A ⊆ E')).card := by omega
    have h2 : ((F₀₀).filter (fun G => ¬ G ⊆ E')).card =
        (ground F).card + 1 - ((F₀₀).filter (fun A => A ⊆ E')).card := by omega
    rw [h1, h2] at hcapC_raw; exact hcapC_raw
  have hjoin' : (D₀₀).card ≤ ((ground F).card + k - 1) - ((F₁₀).filter (fun A => A ⊆ E')).card +
      2 + (ground D₀₀ ∩ E').card := by have := ht.c10; omega
  exact both_atomic_finish_arith h1024 hk3 hk4 hR (by omega) hlarge hlarge' hdC29 hc79
    (by omega) (by have := ht.c10; have := ht.c01; omega)
    (by have := ht.c10; have := ht.c01; omega)
    (by have := ht.c00; omega) (by have := ht.c00; omega)
    hincB hincC (by have := ht.c10; omega) hcapC hO hjoin'

/-- **Both-atomic `n ≥ 1024` exclusion.** In an incomparable `TwoZero` pair in bands `k = 3, 4`
with both complements atomic, `n < 1024`. -/
theorem incomparable_both_atomic_large_absurd (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h1024 : 1024 ≤ (ground F).card)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hat : AtomicBlock F E) (hat' : AtomicBlock F E') : False := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hlarge, hlarge'⟩ := ht.realized_both hF hk3 hk4 (by omega)
  have h4 : 4 ≤ (ground F \ E).card ∨ 4 ≤ (ground F \ E').card := by
    by_contra hno
    push Not at hno
    exact ht.incomparable_three_absurd hF hk3 hk4 (by omega) htri hinc (by omega) (by omega)
  rcases le_total ((F₀₀).filter (fun A => A ⊆ E')).card (D₀₀).card with hle | hle
  · exact ht.incomparable_both_atomic_large_le hF hk3 hk4 h1024 hinc hat hat' h4 hle
  · exact ht.swap.incomparable_both_atomic_large_le hF hk3 hk4 h1024 ⟨hinc.2, hinc.1⟩ hat' hat
      h4.symm hle

end TwoZero

end FranklHeightSix
