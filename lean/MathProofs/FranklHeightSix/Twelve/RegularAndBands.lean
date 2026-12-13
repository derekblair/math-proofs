import MathProofs.FranklHeightSix.Band.BoundedResidual

/-!
# The `n = 12` height-six bands 5 and 6: regular, `(1, 0)`, `(1, 1)` and one-large reductions

When a minimum height-six counterexample has universe size `n = 12` (the only case below `n = 13`
left open by the Bošnjak–Marković `n ≤ 11` theorem `FranklHeightSix.franklEleven`), the first four
size bands (`|F| ≤ 4n + 4`) are already excluded by the existing `n ≥ 8` theorems. This module
discharges, at `n = 12` for bands `k = 3, 4` (`|F| = 54, 56`), all non-residual configurations:

* `BandPair.not_caseD_twelve`: the staircase case `(N11, N01) = (11, 15)` at `k = 4`, where
  `|F10 \ {C_y}| = 16 = 2^4` forces `F10 \ {C_y}` to be order-isomorphic to the Boolean cube
  `2^4`, yielding a seven-element chain `A₀ ⊂ A₁ ⊂ A₂ ⊂ A₃ ⊂ A₄ ⊂ C_y ⊂ U` against `HeightLE F 6`;
* `BandPair.fifth_stair_absurd_twelve` and `BandPair.sixth_stair_absurd_twelve`: all staircase
  cases (`p = 0`);
* `BandPair.fifth_one_absurd_twelve` and `BandPair.sixth_one_absurd_twelve`: the case `(1, 0)`
  using Vaughan's weight bound `W_t ≥ 46`;
* `BandPair.one_one_absurd_twelve` and `CriticalPair.card_add_le_of_le_twelve`: the case `(1, 1)`;
* `CriticalPair.ground_lt_both_twelve`, `IsMinimum.freq_avoid_lt_twelve`,
  `CriticalPair.exists_twoZero_twelve`: reduction of every critical pair to `TwoZero`;
* `TwoZero.not_only_large_twelve`, `TwoZero.two_large_twelve`, `TwoZero.realized_both_twelve`:
  both exceptional members are realized and large;
* `TwoZero.nested_gap_five_absurd_twelve`, `TwoZero.nestedGapSmall_twelve`, and
  `TwoZero.incomparable_three_absurd_twelve`: nested gap at most four and not both size three.
-/

namespace FranklHeightSix

open Finset

open scoped PairCells

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}

/-! ### Staircase case `D` at `n = 12, k = 4` (`2^4 = 16`) -/

namespace BandPair

variable {x y : α}

/-- Case `(N11, N01) = (11, 15)` at `n = 12, k = 4`: the 16 members of `F10 \ {C_y}` surject onto
the full powerset of `T00 ∩ M` (size 4) while agreeing outside `T00`, producing a 5-element chain
inside `F10 \ {C_y}` and hence a 7-element chain with `C_y` and `U`, contradicting `HeightLE F 6`.
-/
theorem not_caseD_twelve (hp : BandPair F x y 4) (hF : IsMinimum 6 F) (h12 : (ground F).card = 12)
    (h11 : (F₁₁).card + 1 = 12) (h10 : (F₁₀).card = 17) (h01 : (F₀₁).card + 1 = 16)
    (h00 : (F₀₀).card = 13) : False := by
  have hS := hp.both_eq_stair hF (by omega)
  have hy10 := card_erase_add_one (hp.cy_mem hF)
  have hm := card_ground_cell00_add_two_le (F := F) hp.x_mem hp.y_mem hp.ne
  have htop := hF.cell00_top_weight (x := x) (y := y) (by omega)
  set T := ground F₀₀
  set S10 := (F₁₀).erase (avoidTop F y)
  have key : ∀ A ∈ S10, (T.filter (· ∈ A)).card + 14 ≤ T.card + 8 := by
    intro A hA
    have hA1 := card_erase_add_one hA
    have hW := avg_bound (V := T) (c := 2) (P := S10.erase A) (Q := F₀₁) (r := 15)
      (freq F₀₀) (fun z => if z ∈ A then 1 else 2) (by omega) (by omega) (by omega)
      (fun z hz hpos => by
        have := hp.point_miss hF (ground_cell00_subset hz)
        rw [hS] at this
        have hmiss : ((S10.erase A).filter (z ∉ ·)).card + (if z ∈ A then 0 else 1) =
            ((F₁₀).filter (z ∉ ·)).card := by
          rw [filter_erase, ← trim_cell10 hpos]
          split_ifs with hzA
          · have hA' : A ∉ S10.filter (z ∉ ·) := fun h => (mem_filter.1 h).2 hzA
            rw [erase_eq_of_notMem hA', add_zero]
          · exact card_erase_add_one (mem_filter.2 ⟨hA, hzA⟩)
        split_ifs at hmiss ⊢ <;> omega)
      (fun X hX Y hY => by
        have hX' := mem_of_mem_erase (mem_of_mem_erase hX)
        refine le_trans (card_le_card fun z hz => ?_)
          (hp.pair_le_two hF (by omega) hX' (by rw [← hS]; exact union_mem_both hF hX' hY))
        obtain ⟨hzV, hz⟩ := mem_filter.1 hz
        exact mem_filter.2 ⟨ground_cell00_subset hzV, hz⟩)
    simp only [sum_ite, sum_const, smul_eq_mul, mul_one] at hW
    have hsplit : (T.filter (· ∈ A)).card + (T.filter (fun z => ¬ z ∈ A)).card = T.card :=
      card_filter_add_card_filter_not _
    omega
  have hcl00 : UnionClosed F₀₀ := hF.unionClosed_cell00
  obtain ⟨hTF, -, hyT⟩ := mem_filter.1 (hcl00.ground_mem (card_pos.1 (by omega)))
  have hTC : T ⊆ avoidTop F y := subset_avoidTop hTF hyT
  have hfull : ∀ A ∈ S10, A ∪ T = avoidTop F y := by
    intro A hA
    obtain ⟨hAF, hxA, hyA⟩ := mem_filter.1 (mem_of_mem_erase hA)
    by_contra hne
    have hmem : A ∪ T ∈ S10 := mem_erase.2 ⟨hne, mem_filter.2 ⟨hF.counterexample.closed A hAF _ hTF,
      mem_union_left _ hxA, by rw [mem_union, not_or]; exact ⟨hyA, hyT⟩⟩⟩
    have h2 := key _ hmem
    rw [filter_true_of_mem fun z hz => mem_union_right _ hz] at h2
    omega
  have hcl : UnionClosed S10 := by
    intro A hA A' hA'
    obtain ⟨hAF, hxA, hyA⟩ := mem_filter.1 (mem_of_mem_erase hA)
    obtain ⟨hA'F, -, hyA'⟩ := mem_filter.1 (mem_of_mem_erase hA')
    refine mem_erase.2 ⟨fun he => ?_, mem_filter.2 ⟨hF.counterexample.closed A hAF A' hA'F,
      mem_union_left _ hxA, by rw [mem_union, not_or]; exact ⟨hyA, hyA'⟩⟩⟩
    have hsub : T ⊆ T.filter (· ∈ A) ∪ T.filter (· ∈ A') := fun z hz => by
      have hz' : z ∈ A ∪ A' := he ▸ hTC hz
      rcases mem_union.1 hz' with h' | h'
      · exact mem_union_left _ (mem_filter.2 ⟨hz, h'⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hz, h'⟩)
    have := (card_le_card hsub).trans (card_union_le _ _)
    have := key A hA; have := key A' hA'
    omega
  have hM : ground S10 ∈ S10 := hcl.ground_mem (card_pos.1 (by omega))
  set Q := T.filter (· ∈ ground S10)
  have hQle : Q.card ≤ 4 := by have := key _ hM; dsimp only [Q]; omega
  let f : Finset α → Finset α := fun A => T.filter (· ∈ A)
  have hfsub : S10.image f ⊆ Q.powerset := fun P hP => by
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hP
    exact mem_powerset.2 fun z hz => mem_filter.2 ⟨(mem_filter.1 hz).1,
      subset_ground hA (mem_filter.1 hz).2⟩
  have hmono : ∀ A ∈ S10, ∀ B ∈ S10, f A ⊆ f B → A ⊆ B := fun A hA B hB hsub z hzA => by
    by_cases hzT : z ∈ T
    · exact (mem_filter.1 (hsub (mem_filter.2 ⟨hzT, hzA⟩))).2
    · have : z ∈ B ∪ T := by rw [hfull B hB, ← hfull A hA]; exact mem_union_left _ hzA
      exact (mem_union.1 this).resolve_right hzT
  have hinj : Set.InjOn f S10 := fun A hA B hB he =>
    Subset.antisymm (hmono A hA B hB he.le) (hmono B hB A hA he.symm.le)
  have himg_card : (S10.image f).card = 16 := by rw [card_image_of_injOn hinj]; omega
  have hQpow_le : Q.powerset.card ≤ 16 := by
    rw [card_powerset]
    exact (Nat.pow_le_pow_right (by norm_num : 0 < 2) hQle).trans_eq (by norm_num)
  have hQcard : Q.card = 4 := by
    have := (card_le_card hfsub).trans_eq (card_powerset Q)
    have h4 : 2 ^ 3 < 2 ^ Q.card := by omega
    have hgt : 3 < Q.card := by
      by_contra hle
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show Q.card ≤ 3 by omega)
      omega
    omega
  have himg_eq : S10.image f = Q.powerset :=
    eq_of_subset_of_card_le hfsub (by rw [himg_card, card_powerset, hQcard]; decide)
  -- Extract 4 distinct points `q1, q2, q3, q4` of `Q` and pull back a 5-chain
  obtain ⟨q1, hq1⟩ := card_pos.1 (by omega : 0 < Q.card)
  obtain ⟨q2, hq2⟩ := card_pos.1 (by rw [card_erase_of_mem hq1, hQcard]; decide)
  obtain ⟨q3, hq3⟩ := card_pos.1 (by
    rw [card_erase_of_mem hq2, card_erase_of_mem hq1, hQcard]; decide)
  obtain ⟨q4, hq4⟩ := card_pos.1 (by
    rw [card_erase_of_mem hq3, card_erase_of_mem hq2, card_erase_of_mem hq1, hQcard]; decide)
  have h12 : q2 ≠ q1 := (mem_erase.1 hq2).1
  have hq2Q : q2 ∈ Q := (mem_erase.1 hq2).2
  have h23 : q3 ≠ q2 := (mem_erase.1 hq3).1
  have h13 : q3 ≠ q1 := (mem_erase.1 (mem_erase.1 hq3).2).1
  have hq3Q : q3 ∈ Q := (mem_erase.1 (mem_erase.1 hq3).2).2
  have h34 : q4 ≠ q3 := (mem_erase.1 hq4).1
  have h24 : q4 ≠ q2 := (mem_erase.1 (mem_erase.1 hq4).2).1
  have h14 : q4 ≠ q1 := (mem_erase.1 (mem_erase.1 (mem_erase.1 hq4).2).2).1
  have hq4Q : q4 ∈ Q := (mem_erase.1 (mem_erase.1 (mem_erase.1 hq4).2).2).2
  have hex : ∀ P ⊆ Q, ∃ A ∈ S10, f A = P := fun P hP => by
    have : P ∈ S10.image f := himg_eq.symm ▸ mem_powerset.2 hP
    exact mem_image.1 this
  obtain ⟨A0, hA0, hf0⟩ := hex ∅ (empty_subset Q)
  obtain ⟨A1, hA1, hf1⟩ := hex {q1} (by intro z hz; rw [mem_singleton.1 hz]; exact hq1)
  obtain ⟨A2, hA2, hf2⟩ := hex {q1, q2} (by
    intro z hz; rcases mem_insert.1 hz with rfl | hz
    · exact hq1
    · rw [mem_singleton.1 hz]; exact hq2Q)
  obtain ⟨A3, hA3, hf3⟩ := hex {q1, q2, q3} (by
    intro z hz; rcases mem_insert.1 hz with rfl | hz
    · exact hq1
    · rcases mem_insert.1 hz with rfl | hz
      · exact hq2Q
      · rw [mem_singleton.1 hz]; exact hq3Q)
  obtain ⟨A4, hA4, hf4⟩ := hex {q1, q2, q3, q4} (by
    intro z hz; rcases mem_insert.1 hz with rfl | hz
    · exact hq1
    · rcases mem_insert.1 hz with rfl | hz
      · exact hq2Q
      · rcases mem_insert.1 hz with rfl | hz
        · exact hq3Q
        · rw [mem_singleton.1 hz]; exact hq4Q)
  have hsub01 : A0 ⊂ A1 := Finset.ssubset_iff_subset_ne.2
    ⟨hmono A0 hA0 A1 hA1 (by rw [hf0, hf1]; exact empty_subset _), fun h => by
      have := congrArg f h; rw [hf0, hf1] at this; exact (singleton_ne_empty q1) this.symm⟩
  have hsub12 : A1 ⊂ A2 := Finset.ssubset_iff_subset_ne.2
    ⟨hmono A1 hA1 A2 hA2 (by rw [hf1, hf2]; intro z hz; simp [mem_singleton.1 hz]), fun h => by
      have := congrArg (fun S => q2 ∈ f S) h; rw [hf1, hf2] at this; simp [h12] at this⟩
  have hsub23 : A2 ⊂ A3 := Finset.ssubset_iff_subset_ne.2
    ⟨hmono A2 hA2 A3 hA3 (by
      rw [hf2, hf3]; intro z hz; rcases mem_insert.1 hz with rfl | hz
      · simp
      · simp [mem_singleton.1 hz]), fun h => by
      have := congrArg (fun S => q3 ∈ f S) h; rw [hf2, hf3] at this; simp [h13, h23] at this⟩
  have hsub34 : A3 ⊂ A4 := Finset.ssubset_iff_subset_ne.2
    ⟨hmono A3 hA3 A4 hA4 (by
      rw [hf3, hf4]; intro z hz; rcases mem_insert.1 hz with rfl | hz
      · simp
      · rcases mem_insert.1 hz with rfl | hz
        · simp
        · simp [mem_singleton.1 hz]), fun h => by
      have := congrArg (fun S => q4 ∈ f S) h
      rw [hf3, hf4] at this; simp [h14, h24, h34] at this⟩
  have hsub4C : A4 ⊂ avoidTop F y := Finset.ssubset_iff_subset_ne.2
    ⟨by rw [← hfull A4 hA4]; exact subset_union_left, (mem_erase.1 hA4).1⟩
  have hsubCU : avoidTop F y ⊂ ground F := Finset.ssubset_iff_subset_ne.2
    ⟨avoidTop_subset_ground y, avoidTop_ne_ground hp.y_mem⟩
  have hcardLt : A0.card < A1.card ∧ A1.card < A2.card ∧ A2.card < A3.card ∧
      A3.card < A4.card ∧ A4.card < (avoidTop F y).card ∧ (avoidTop F y).card < (ground F).card :=
    ⟨card_lt_card hsub01, card_lt_card hsub12, card_lt_card hsub23, card_lt_card hsub34,
      card_lt_card hsub4C, card_lt_card hsubCU⟩
  let C : Finset (Finset α) := {A0, A1, A2, A3, A4, avoidTop F y, ground F}
  have hCF : C ⊆ F := by
    intro B hB
    simp only [C, mem_insert, mem_singleton] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (mem_filter.1 (mem_of_mem_erase hA0)).1
    · exact (mem_filter.1 (mem_of_mem_erase hA1)).1
    · exact (mem_filter.1 (mem_of_mem_erase hA2)).1
    · exact (mem_filter.1 (mem_of_mem_erase hA3)).1
    · exact (mem_filter.1 (mem_of_mem_erase hA4)).1
    · exact hF.avoidTop_mem y
    · exact hF.counterexample.closed.ground_mem hF.counterexample.nonempty
  have hchain : IsChain (· ⊆ ·) (C : Set (Finset α)) := by
    intro X hX Y hY _
    simp only [C, mem_coe, mem_insert, mem_singleton] at hX hY
    have s01 := hsub01.subset; have s12 := hsub12.subset; have s23 := hsub23.subset
    have s34 := hsub34.subset; have s4C := hsub4C.subset; have sCU := hsubCU.subset
    rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hY with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact Or.inl Subset.rfl
      | exact Or.inl s01 | exact Or.inr s01
      | exact Or.inl s12 | exact Or.inr s12
      | exact Or.inl s23 | exact Or.inr s23
      | exact Or.inl s34 | exact Or.inr s34
      | exact Or.inl s4C | exact Or.inr s4C
      | exact Or.inl sCU | exact Or.inr sCU
      | exact Or.inl (s01.trans s12) | exact Or.inr (s01.trans s12)
      | exact Or.inl ((s01.trans s12).trans s23) | exact Or.inr ((s01.trans s12).trans s23)
      | exact Or.inl (((s01.trans s12).trans s23).trans s34)
      | exact Or.inr (((s01.trans s12).trans s23).trans s34)
      | exact Or.inl ((((s01.trans s12).trans s23).trans s34).trans s4C)
      | exact Or.inr ((((s01.trans s12).trans s23).trans s34).trans s4C)
      | exact Or.inl (((((s01.trans s12).trans s23).trans s34).trans s4C).trans sCU)
      | exact Or.inr (((((s01.trans s12).trans s23).trans s34).trans s4C).trans sCU)
      | exact Or.inl (s12.trans s23) | exact Or.inr (s12.trans s23)
      | exact Or.inl ((s12.trans s23).trans s34) | exact Or.inr ((s12.trans s23).trans s34)
      | exact Or.inl (((s12.trans s23).trans s34).trans s4C)
      | exact Or.inr (((s12.trans s23).trans s34).trans s4C)
      | exact Or.inl ((((s12.trans s23).trans s34).trans s4C).trans sCU)
      | exact Or.inr ((((s12.trans s23).trans s34).trans s4C).trans sCU)
      | exact Or.inl (s23.trans s34) | exact Or.inr (s23.trans s34)
      | exact Or.inl ((s23.trans s34).trans s4C) | exact Or.inr ((s23.trans s34).trans s4C)
      | exact Or.inl (((s23.trans s34).trans s4C).trans sCU)
      | exact Or.inr (((s23.trans s34).trans s4C).trans sCU)
      | exact Or.inl (s34.trans s4C) | exact Or.inr (s34.trans s4C)
      | exact Or.inl ((s34.trans s4C).trans sCU) | exact Or.inr ((s34.trans s4C).trans sCU)
      | exact Or.inl (s4C.trans sCU) | exact Or.inr (s4C.trans sCU)
  have hC7 : C.card = 7 := by
    have hne : ∀ {P Q : Finset α}, P.card < Q.card → P ≠ Q := fun h he => by subst he; omega
    simp only [C]
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
      card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp only [mem_singleton]; exact hne hcardLt.2.2.2.2.2
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hne hcardLt.2.2.2.2.1, hne (by omega)⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hne hcardLt.2.2.2.1, hne (by omega), hne (by omega)⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hne hcardLt.2.2.1, hne (by omega), hne (by omega), hne (by omega)⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hne hcardLt.2.1, hne (by omega), hne (by omega), hne (by omega), hne (by omega)⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hne hcardLt.1, hne (by omega), hne (by omega), hne (by omega), hne (by omega),
        hne (by omega)⟩
  have hle6 := hF.counterexample.height C hCF hchain
  omega

/-- The three staircase cases (`p = 0`) of the fifth band at `n = 12`. -/
theorem fifth_stair_absurd_twelve (hp : BandPair F x y 3) (hF : IsMinimum 6 F)
    (h12 : (ground F).card = 12) (h11 : (F₁₁).card + 1 = 12)
    (h1 : (F₁₁).card + (F₁₀).card = 27) (h2 : (F₀₁).card + (F₀₀).card = 27)
    (h3 : 27 < 2 * (F₀₁).card) (h4 : (F₁₁).card + (F₀₁).card ≤ 27) : False := by
  rcases Nat.lt_or_ge (F₀₁).card 15 with h01 | h01
  · exact hp.not_caseD hF (by omega) (by norm_num) (by norm_num; omega) (by omega) (by omega)
      (by omega) (by omega)
  · rcases Nat.lt_or_ge (F₀₁).card 16 with h01' | h01'
    · exact hp.not_caseB hF (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact hp.not_caseA hF (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- The three staircase cases (`p = 0`) of the sixth band at `n = 12`. -/
theorem sixth_stair_absurd_twelve (hp : BandPair F x y 4) (hF : IsMinimum 6 F)
    (h12 : (ground F).card = 12) (h11 : (F₁₁).card + 1 = 12)
    (h1 : (F₁₁).card + (F₁₀).card = 28) (h2 : (F₀₁).card + (F₀₀).card = 28)
    (h3 : 28 < 2 * (F₀₁).card) (h4 : (F₁₁).card + (F₀₁).card ≤ 28) : False := by
  rcases Nat.lt_or_ge (F₀₁).card 16 with h01 | h01
  · exact hp.not_caseD_twelve hF h12 h11 (by omega) (by omega) (by omega)
  · rcases Nat.lt_or_ge (F₀₁).card 17 with h01' | h01'
    · exact hp.not_caseB hF (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact hp.not_caseA hF (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end BandPair

/-! ### The case `(p, q) = (1, 0)` at `n = 12` (`k = 3, 4`) -/

/-- Pure arithmetic refuting the exceptional `(1, 0)` case at `n = 12`, `k ∈ {3, 4}`, using
Vaughan's weight bound `46 ≤ Wt`. -/
theorem one_zero_twelve_absurd {k b d u v W Wt T : ℕ} (hk3 : 3 ≤ k) (hk4 : k ≤ 4)
    (hb : 3 ≤ b) (hd : d + b + 1 ≤ 12)
    (hW1 : (11 + k) * Wt + u * v * 2 ≤ u * v * b + (11 + k) * (11 + k) * 2 + (11 + k) * b)
    (hV : 46 ≤ Wt) (hout : (11 + k) * W + u * v * 2 ≤ (11 + k) * (11 + k) * 2)
    (h2 : 7 * (12 + k) < 6 * (u + v) → 24 + d ≤ W)
    (h1 : 12 + k < u + v → 12 + 2 * d ≤ W) (hsq : (d - 1) ^ 2 ≤ W)
    (hT : T + (u + v + d) = 36 + 2 * k) (hinc : (b - 2) * T ≤ b * (14 + k))
    (hsplit : (u + v + b ≤ 12 ∧ d ≤ 1) ∨
      ((b - 1) * T ≤ b * (14 + k) ∧ W + (b - 1) * (12 - d) ≤ Wt)) : False := by
  rcases Nat.lt_or_ge b 5 with hb5 | hb5
  · have hP : 90 ≤ u * v := by
      rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
        rcases (show b = 3 ∨ b = 4 by omega) with rfl | rfl <;> nlinarith
    have hS : 7 * (12 + k) < 6 * (u + v) := by
      by_contra hle
      have hsqS : 4 * (u * v) ≤ (u + v) * (u + v) := by nlinarith [sq_nonneg ((u : ℤ) - v)]
      rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;> nlinarith
    have := h2 hS
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;> nlinarith
  · rcases hsplit with ⟨hatt, hd1⟩ | ⟨hinc1, htr1⟩
    · rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
      · exact fifth_attached hb5 hatt hd1 hT hinc
      · exact sixth_attached hb5 hatt hd1 hT hinc
    · have hk := trace_key (R := 11 + k) (b := b) (by omega) (by omega) hW1 hout htr1
      obtain ⟨c, rfl⟩ : ∃ c, b = c + 5 := ⟨b - 5, by omega⟩
      rw [show c + 5 - 1 = c + 4 by omega] at hk hinc1
      rcases Nat.lt_or_ge (7 * (12 + k)) (6 * (u + v)) with hS2 | hS2
      · have hW := h2 hS2
        have hmul := Nat.mul_le_mul_left (c + 5) hW
        have hd6 : d ≤ 6 := by omega
        have h12d : 12 - d + d = 12 := by omega
        have hcd : c * d ≤ c * 6 := Nat.mul_le_mul_left c hd6
        rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
          nlinarith only [hk, hmul, hd6, hcd, h12d]
      rcases Nat.lt_or_ge (12 + k) (u + v) with hS1 | hS1
      · have hW := h1 hS1
        have hmul := Nat.mul_le_mul_left (c + 5) hW
        have h12d : 12 - d + d = 12 := by omega
        have hkey : (c + 5) * (12 + 2 * d) + 2 * (c + 4) * (12 - d) ≤ 2 * (c + 5) * (12 + k) := by
          linarith only [hk, hmul]
        rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
        · nlinarith only [hkey, h12d]
        · have hc1 : c ≤ 1 := by nlinarith only [hkey, h12d]
          rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;>
            (norm_num at hkey hS2 hT hinc1; omega)
      · have hc0 : c = 0 := by
          by_contra hne
          have h1c : 1 ≤ c := Nat.one_le_iff_ne_zero.2 hne
          have hT' : 24 + k - d ≤ T := by omega
          have hmT := Nat.mul_le_mul_left (c + 4) hT'
          have hcd : c + d ≤ 6 := by omega
          have hsub : 24 + k - d + d = 24 + k := by omega
          rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;>
            nlinarith only [hinc1, hmT, h1c, hcd, hsub]
        subst hc0
        have hd6 : d = 6 := by
          have hT' : 24 + k - d ≤ T := by omega
          rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;> omega
        subst hd6
        norm_num at hsq hk
        rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;> omega

namespace BandPair

/-- The case `(p, q) = (1, 0)` of bands `k = 3, 4` at `n = 12` (using Vaughan's theorem). -/
theorem one_zero_absurd_twelve {k : ℕ} (hp : BandPair F x y k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h12 : (ground F).card = 12)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (h11 : (F₁₁).card = 12) (h10 : (F₁₀).card = 12 + k) (h01 : (F₀₁).card = 12 + k)
    (h00 : (F₀₀).card = 12) : False := by
  obtain ⟨E, hEn, hboth⟩ := hp.exists_both_eq_insert hF (by omega)
  rcases Nat.lt_or_ge (ground F \ E).card 3 with hb | hb
  · exact hp.not_caseC hF (by omega) hEn hboth (by omega) (by omega) (by omega)
      (R := 11 + k) (c := 2) (by omega) le_rfl (by omega) (by omega)
  · have he : Exceptional F x y E k :=
      ⟨⟨hp, hboth, hEn, hb, by omega⟩, by omega, by omega, by omega⟩
    have hV := hF.cell00_triple_weight_four (x := x) (y := y) htri (by omega)
    rw [h00] at hV
    obtain ⟨X₀, hX₀, hX₀E⟩ := he.exists_inside_of_weight hF
      (by have := he.card_E; have := he.two_le_card_E; omega)
    have hB := he.bounds_of_inside hF hX₀ hX₀E (R := 11 + k) (by omega)
    rw [h12] at hB
    exact one_zero_twelve_absurd hk3 hk4 hB.three_le hB.d_le hB.avg_total (by omega) hB.avg_inside
      (fun h => by have := hB.quota_two (by omega); omega)
      (fun h => by have := hB.quota_one (by omega); omega)
      hB.sq_le (by convert hB.outside using 1; omega)
      (by convert hB.incidence using 2; omega)
      (hB.split.imp_right fun h => ⟨by convert h.1 using 2; omega, h.2⟩)

end BandPair

/-! ### The case `(p, q) = (1, 1)` at `n = 12` (`k = 3, 4`) -/

/-- Pure arithmetic refuting `OneOneBounds` at `n = 12`, `R ∈ {14, 15}`. -/
theorem one_one_twelve_absurd {R b d u v o h0 wd W Wt T : ℕ}
    (hR2 : 14 ≤ R) (hR3 : R ≤ 15) (hB : OneOneBounds 12 R b d u v o h0 wd W Wt T) : False := by
  have hb := hB.three_le
  have hd := hB.d_le
  have ho := hB.o_le
  have hh0 := hB.h0_le
  have hV := hB.vaughan
  have hout := hB.outside
  have hinc := hB.incidence
  rcases hB.split with ⟨hatt, hd1⟩ | ⟨hinc1, htr1, hh1⟩
  · rcases Nat.lt_or_ge b 5 with hb5 | hb5
    · have hP : 4 * (u * v) ≤ (u + v) * (u + v) := by nlinarith [sq_nonneg ((u : ℤ) - v)]
      have htot := hB.total
      rcases (show b = 3 ∨ b = 4 by omega) with rfl | rfl
      · have huv : u * v ≤ 20 := by nlinarith
        have hph : u * v * h0 ≤ u * v * 3 := Nat.mul_le_mul_left _ hh0
        rcases (show R = 14 ∨ R = 15 by omega) with rfl | rfl <;> nlinarith
      · have huv : u * v ≤ 16 := by nlinarith
        have hph : u * v * h0 ≤ u * v * 4 := Nat.mul_le_mul_left _ hh0
        rcases (show R = 14 ∨ R = 15 by omega) with rfl | rfl <;> nlinarith
    · obtain ⟨c, rfl⟩ : ∃ c, b = c + 5 := ⟨b - 5, by omega⟩
      rw [show c + 5 - 2 = c + 3 by omega] at hinc
      have h1 := Nat.mul_le_mul_left (c + 3) (show 2 * R + c + 6 ≤ T by omega)
      nlinarith
  · obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
    obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by have := hB.u_pos; omega⟩
    have ht2 := hB.total_two
    have hi2 := hB.inside_two
    simp only [Nat.add_sub_cancel] at ht2 hi2
    obtain ⟨X, rfl⟩ : ∃ X, W = X + o := ⟨W - o, by have := hB.w_ge; omega⟩
    have hin : R' * X + u' * v * 2 ≤ R' * R' * 2 := by linarith
    have hY := Nat.mul_le_mul_left R' htr1
    have hK1 := one_one_key (Y := (b - 1) * (13 - d)) (h := h0) (by omega) (by omega) hin
      (by linarith)
    have hK2 := one_one_vkey (n := 12) (h := h0) (by omega) (by omega) hin (by linarith) hV
    have hX3 : 3 * d ≤ X := by have := hB.wd_three; have := hB.w_ge; omega
    have hXsq : (d - 1) ^ 2 ≤ X := hB.wd_sq.trans (by have := hB.w_ge; omega)
    have hX1 : 2 * (R' + 2) < 2 * (u' + 1 + v) + 1 → 12 + 2 * d ≤ X := fun hS => by
      have := hB.quota_one (by omega); have := hB.wd_three; omega
    have hX2 : 7 * (R' + 2) < 6 * (u' + 1 + v) + 3 → 24 + d ≤ X := fun hS => by
      have := hB.quota_two (by omega); have := hB.wd_three; omega
    have hP2 : 4 * (u' * v) ≤ (u' + v) * (u' + v) := by nlinarith [sq_nonneg ((u' : ℤ) - v)]
    rcases (show b = h0 + 1 ∨ b = h0 by omega) with rfl | rfl
    · rw [Nat.add_sub_cancel] at hK1 hinc1
      have hXe : X + 2 * (13 - d) ≤ 2 * (R' + 2) :=
        Nat.le_of_mul_le_mul_left (c := h0) (by linarith) (by omega)
      have hS : u' + 1 + v ≤ R' + 1 := by
        by_contra hgt; have := hX1 (by omega); omega
      rcases (show h0 = 2 ∨ h0 = 3 ∨ 4 ≤ h0 by omega) with rfl | rfl | h4
      · norm_num at hK2; omega
      · norm_num at hK2 hinc1; omega
      · have hd5 : d ≤ 5 := by
          by_contra hc
          have : d = 6 := by omega
          subst this; norm_num at hXsq; omega
        have hT' : R' + 10 ≤ T := by omega
        have hmT := Nat.mul_le_mul_left h0 hT'
        nlinarith only [hinc1, hmT, h4, hR3]
    · rcases (show b = 3 ∨ b = 4 ∨ 5 ≤ b by omega) with rfl | rfl | h5
      · norm_num at hK2 hinc1 ht2
        have hS : u' + 1 + v ≤ R' + 1 := by
          by_contra hgt; have := hX1 (by omega); omega
        have huv : u' * v ≤ 49 := by nlinarith only [hP2, hS, hR3]
        rcases (show R' = 13 ∨ R' = 14 by omega) with rfl | rfl <;>
          nlinarith only [ht2, hV, huv, ho]
      · norm_num at hK1 hinc1 ht2
        rcases Nat.lt_or_ge (7 * (R' + 2)) (6 * (u' + 1 + v) + 3) with hS2 | hS2
        · have := hX2 hS2; omega
        rcases Nat.lt_or_ge (2 * (R' + 2)) (2 * (u' + 1 + v) + 1) with hS1 | hS1
        · have := hX1 hS1; omega
        · have hs14 : u' + v ≤ 14 := by omega
          have huv : u' * v ≤ 49 := by nlinarith only [hP2, hs14]
          rcases (show R' = 13 ∨ R' = 14 by omega) with rfl | rfl <;>
            nlinarith only [ht2, hV, huv, ho]
      · obtain ⟨c, rfl⟩ : ∃ c, b = c + 5 := ⟨b - 5, by omega⟩
        rw [show c + 5 - 1 = c + 4 by omega] at hK1 hinc1
        have h13d : 13 - d + d = 13 := by omega
        rcases Nat.lt_or_ge (7 * (R' + 2)) (6 * (u' + 1 + v) + 3) with hS2 | hS2
        · have h1 := Nat.mul_le_mul_left (c + 5) (hX2 hS2)
          have hcd : c * d ≤ c * 6 := Nat.mul_le_mul_left c (by omega)
          nlinarith only [hK1, h1, hcd, h13d, hR3, hd]
        rcases Nat.lt_or_ge (2 * (R' + 2)) (2 * (u' + 1 + v) + 1) with hS1 | hS1
        · have h1 := Nat.mul_le_mul_left (c + 5) (hX1 hS1)
          nlinarith only [hK1, h1, h13d, hR3]
        · have hT' : 13 + (R' + 2) - d ≤ T := by omega
          have h1 := Nat.mul_le_mul_left (c + 4) hT'
          have hsub : 13 + (R' + 2) - d + d = 15 + R' := by omega
          have hd6 : d + c ≤ 6 := by omega
          nlinarith only [hinc1, h1, hsub, hd6, hR3]

theorem OneOne.exists_inside_twelve {x y : α} {E : Finset α} {k : ℕ} (he : OneOne F x y E k)
    (hF : IsMinimum 6 F) (hk : k ≤ 4) (h12 : (ground F).card = 12)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2) : ∃ X₀ ∈ F₁₀, X₀ ⊆ E := by
  by_contra hno
  have h1 := he.avg_one hF (R := 11 + k) (by omega)
  have h0 : ((P₁₀).filter (fun A => A ⊆ E)).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro X hX hXE
    exact hno ⟨X, mem_of_mem_erase hX, hXE⟩
  simp only [h0, zero_mul, add_zero, zero_add] at h1
  have hle : ∑ z ∈ ground F, freq F₀₀ z ≤
      2 * (11 + k) + ((ground F₀₀).card + (ground F₀₀ \ E).card) :=
    Nat.le_of_mul_le_mul_left (c := 11 + k) (by linarith) (by omega)
  have hV := hF.cell00_triple_weight (x := x) (y := y) htri (by rw [he.c00]; omega)
  rw [he.c00] at hV
  have hm := card_ground_cell00_add_two_le he.x_mem he.y_mem he.ne
  have hh := card_le_card (sdiff_subset (s := ground F₀₀) (t := E))
  omega

theorem BandPair.one_one_absurd_twelve {x y : α} {k : ℕ} (hp : BandPair F x y k)
    (hF : IsMinimum 6 F) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h12 : (ground F).card = 12)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (h11 : (F₁₁).card = 12) (h10 : (F₁₀).card = 12 + k) (h01 : (F₀₁).card + 1 = 12 + k)
    (h00 : (F₀₀).card = 13) : False := by
  obtain ⟨E, hEn, hboth⟩ := hp.exists_both_eq_insert hF (by omega)
  rcases Nat.lt_or_ge (ground F \ E).card 3 with hb | hb
  · exact hp.one_one_small hF (by omega) hEn hboth (by omega) (by omega) (by omega) (by omega)
  · have he : OneOne F x y E k :=
      ⟨⟨hp, hboth, hEn, hb, by omega⟩, by omega, by omega, by omega⟩
    obtain ⟨X₀, hX₀, hX₀E⟩ := he.exists_inside_twelve hF hk4 h12 htri
    have hB := he.bounds_of_inside hF htri hX₀ hX₀E (R := 11 + k) (by omega)
    rw [h12] at hB
    exact one_one_twelve_absurd (by omega) (by omega) hB

theorem CriticalPair.card_add_le_of_le_twelve {x y : α} {k : ℕ} (hc : CriticalPair F x y k)
    (hF : IsMinimum 6 F) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h12 : (ground F).card = 12)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (h11 : (F₁₁).card ≤ 12) : (F₁₁).card + (F₀₀).card ≤ 24 := by
  have hcrit := hc.critical; have hmaj := hc.majority; have havoid := hc.avoid_cells
  have hy := freq_eq_cells F x y; have hyt := hF.counterexample.noMajority y
  have hcard := hc.card
  by_contra hgt
  exact hc.toBandPair.one_one_absurd_twelve hF hk3 hk4 h12 htri (by omega) (by omega)
    (by omega) (by omega)

/-! ### Reduction to `TwoZero` at `n = 12` -/

theorem CriticalPair.ground_lt_both_twelve {x y : α} {k : ℕ} (hc : CriticalPair F x y k)
    (hF : IsMinimum 6 F) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h12 : (ground F).card = 12)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2) :
    12 < (F₁₁).card := by
  by_contra hle; rw [not_lt] at hle
  have h2 := hc.card_add_le_of_le_twelve hF hk3 hk4 h12 htri hle
  have hcrit := hc.critical; have hmaj := hc.majority; have havoid := hc.avoid_cells
  have hy := freq_eq_cells F x y; have hyt := hF.counterexample.noMajority y
  have hcard := hc.card
  have hS := card_le_card (hc.toBandPair.stair_subset_both hF)
  have hst := hF.card_stair hc.x_mem hc.y_mem hc.ne
  obtain rfl | rfl : k = 3 ∨ k = 4 := by omega
  · rcases Nat.lt_or_ge (F₁₁).card 12 with hlt | hge
    · exact hc.toBandPair.fifth_stair_absurd_twelve hF h12 (by omega) (by omega) (by omega)
        (by omega) (by omega)
    · exact hc.toBandPair.one_zero_absurd_twelve hF le_rfl (by norm_num) h12 htri (by omega)
        (by omega) (by omega) (by omega)
  · rcases Nat.lt_or_ge (F₁₁).card 12 with hlt | hge
    · exact hc.toBandPair.sixth_stair_absurd_twelve hF h12 (by omega) (by omega) (by omega)
        (by omega) (by omega)
    · exact hc.toBandPair.one_zero_absurd_twelve hF (by norm_num) le_rfl h12 htri (by omega)
        (by omega) (by omega) (by omega)

theorem IsMinimum.freq_avoid_lt_twelve (hF : IsMinimum 6 F) {k : ℕ} (hk3 : 3 ≤ k) (hk4 : k ≤ 4)
    (h12 : (ground F).card = 12)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (hcard : F.card = 4 * 12 + 2 * k) {c : α} (hcrit : 2 * freq F c = F.card) (z : α) :
    freq (F.filter (c ∉ ·)) z < 12 + k := by
  by_contra hge; rw [not_lt] at hge
  have hz : z ∈ ground F :=
    freq_pos_mem_ground (G := F) ((by omega : 0 < freq (F.filter (c ∉ ·)) z).trans_le
      (freq_mono (filter_subset _ _) z))
  obtain ⟨w, hw, hwu, hdom⟩ := hF.exists_undominated_dom hz
  have hzw : freq (F.filter (c ∉ ·)) z ≤ freq (F.filter (c ∉ ·)) w :=
    freq_le_of_dom fun A hA hzA => hdom A (mem_filter.1 hA).1 hzA
  have hcg : c ∈ ground F := freq_pos_mem_ground (G := F) (by omega)
  have hcw : c ≠ w := by
    rintro rfl
    have : freq (F.filter (c ∉ ·)) c = 0 := by
      unfold freq; rw [card_eq_zero, filter_eq_empty_iff]; exact fun _ hA => (mem_filter.1 hA).2
    omega
  have hBw : freq (F.filter (c ∉ ·)) w = (F.filter (fun A => c ∉ A ∧ w ∈ A)).card := by
    unfold freq; rw [filter_filter]
  have hsplit := card_filter_split F (c ∈ ·) (w ∈ ·)
  have hfc : freq F c = (F.filter (c ∈ ·)).card := rfl
  have hcp : CriticalPair F c w k :=
    ⟨⟨hcg, hw, hcw, hF.undominated_of_critical hcrit hcg, hwu, by omega⟩, by omega, by omega⟩
  have h11 := hcp.ground_lt_both_twelve hF hk3 hk4 h12 htri
  have hy := freq_eq_cells F c w; have hyt := hF.counterexample.noMajority w
  omega

theorem CriticalPair.exists_twoZero_twelve {x y : α} {k : ℕ} (hc : CriticalPair F x y k)
    (hF : IsMinimum 6 F) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h12 : (ground F).card = 12)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2) :
    ∃ E E', TwoZero F x y E E' k := by
  have h11 := hc.ground_lt_both_twelve hF hk3 hk4 h12 htri
  have hcrit := hc.critical; have hmaj := hc.majority; have havoid := hc.avoid_cells
  have hy := freq_eq_cells F x y; have hyt := hF.counterexample.noMajority y
  have hcard := hc.card; have hsplit := card_filter_split F (x ∈ ·) (y ∈ ·)
  have hfx : freq F x = (F.filter (x ∈ ·)).card := rfl
  obtain ⟨E, E', hne, hE, hE', hboth⟩ :=
    hc.toBandPair.exists_both_eq_insert_two hF (by omega)
  exact ⟨E, E',
    { toBandPair := hc.toBandPair
      both := hboth
      ne_extra := hne
      not_stair := hE
      not_stair' := hE'
      c10 := by omega
      c01 := by omega
      c00 := by omega
      cap_x := fun z => by
        rw [h12]
        exact hF.freq_avoid_lt_twelve hk3 hk4 h12 htri (by omega) (c := x) (by omega) z
      cap_y := fun z => by
        rw [h12]
        exact hF.freq_avoid_lt_twelve hk3 hk4 h12 htri (by omega) (c := y) (by omega) z }⟩

/-! ### One large cross union, nested gap `≥ 5`, and incomparable `(3, 3)` at `n = 12` -/

/-- Pure arithmetic refuting `TwoZeroBounds` at `n = 12`, `R ∈ {13, 14}`. -/
theorem two_zero_one_large_twelve_absurd {R b d u v W Wb : ℕ} (hR : R = 13 ∨ R = 14)
    (hB : TwoZeroBounds 12 R b d u v W Wb) : False := by
  have hb := hB.three_le; have hd := hB.d_le; have htot := hB.total; have hin := hB.inside
  have hlow := hB.low; have h3d := hB.three_d
  have hS0 : 4 * (u * v) ≤ (u + v) * (u + v) := by nlinarith [sq_nonneg ((u : ℤ) - v)]
  rcases Nat.lt_or_ge (R + 1) (u + v) with hq | hq
  · rcases hB.split with htr | ⟨-, hs, -⟩
    · have hW := hB.quota hq
      obtain ⟨c, rfl⟩ : ∃ c, b = c + 3 := ⟨b - 3, by omega⟩
      rw [show c + 3 - 1 = c + 2 by omega] at htr
      have h1 := Nat.mul_le_mul_left (c + 1) hin
      have hE : (c + 3) * R * W + 2 * R * Wb ≤ 2 * (c + 3) * R * R + (c + 3) * W + 4 * Wb := by
        linarith
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · rcases hR with rfl | rfl <;> nlinarith
      · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
        obtain ⟨e, he⟩ : ∃ e, d + e = 13 := ⟨13 - d, by omega⟩
        rw [show 13 - d = e by omega] at htr
        rcases hR with rfl | rfl
        · have h2 := Nat.mul_le_mul_left ((c' + 4) * 12) hW
          have h3 := Nat.mul_le_mul_left 22 htr
          have h4 : 22 * (c' + 3) * (d + e) = 22 * (c' + 3) * 13 := by rw [he]
          nlinarith [Nat.zero_le (c' * d)]
        · have h2 := Nat.mul_le_mul_left ((c' + 4) * 13) hW
          have h3 := Nat.mul_le_mul_left 24 htr
          have h4 : 24 * (c' + 3) * (d + e) = 24 * (c' + 3) * 13 := by rw [he]
          nlinarith [Nat.zero_le (c' * d)]
    · omega
  · have huv : u * v ≤ 56 := by rcases hR with rfl | rfl <;> nlinarith
    rcases Nat.lt_or_ge b 5 with hb5 | hb5
    · have h1 : u * v * b ≤ u * v * 4 := Nat.mul_le_mul_left _ (by omega)
      rcases hR with rfl | rfl <;> nlinarith
    · obtain ⟨c, rfl⟩ : ∃ c, b = c + 5 := ⟨b - 5, by omega⟩
      rcases hB.split with htr | ⟨htr, hs, hd1⟩
      · rw [show c + 5 - 1 = c + 4 by omega] at htr
        by_cases hd7 : d ≤ 7
        · have h13d : 13 - d + d = 13 := by omega
          have h5 : c * 6 ≤ c * (13 - d) := Nat.mul_le_mul_left c (by omega)
          rcases hR with rfl | rfl
          · have huv49 : u * v ≤ 49 := by nlinarith only [hS0, hq]
            have h2 : u * v * (c + 3) ≤ 49 * (c + 3) := Nat.mul_le_mul_right _ huv49
            have h3 : 11 * ((c + 4) * (13 - d)) ≤ 11 * Wb := Nat.mul_le_mul_left 11 htr
            nlinarith only [htot, h3d, h2, h3, h5, h13d, hd7]
          · have h2 : u * v * (c + 3) ≤ 56 * (c + 3) := Nat.mul_le_mul_right _ huv
            have h3 : 12 * ((c + 4) * (13 - d)) ≤ 12 * Wb := Nat.mul_le_mul_left 12 htr
            nlinarith only [htot, h3d, h2, h3, h5, h13d, hd7]
        · have hd8 : 8 ≤ d := by omega
          have h1 := Nat.mul_le_mul_left (c + 3) hin
          have hE : (c + 5) * (R - 1) * W + 2 * (R - 2) * Wb ≤ 2 * (c + 5) * (R * R) := by
            rcases hR with rfl | rfl <;> linarith
          obtain ⟨e, he⟩ : ∃ e, d + e = 13 := ⟨13 - d, by omega⟩
          rw [show 13 - d = e by omega] at htr
          rcases hR with rfl | rfl
          · have h2 := Nat.mul_le_mul_left ((c + 5) * 12) h3d
            have h3 := Nat.mul_le_mul_left 22 htr
            have h4 : 22 * (c + 4) * (d + e) = 22 * (c + 4) * 13 := by rw [he]
            nlinarith [Nat.mul_le_mul_left c hd8]
          · have h2 := Nat.mul_le_mul_left ((c + 5) * 13) h3d
            have h3 := Nat.mul_le_mul_left 24 htr
            have h4 : 24 * (c + 4) * (d + e) = 24 * (c + 4) * 13 := by rw [he]
            nlinarith [Nat.mul_le_mul_left c hd8]
      · rw [show c + 5 - 2 = c + 3 by omega] at htr
        have huv12 : u * v ≤ 12 := by nlinarith
        have h1 : (c + 3) * 12 ≤ Wb := (Nat.mul_le_mul_left _ (by omega)).trans htr
        have h2 : u * v * (c + 3) ≤ 12 * (c + 3) := Nat.mul_le_mul_right _ huv12
        rcases hR with rfl | rfl <;>
          nlinarith [Nat.mul_le_mul_left 11 h1, Nat.mul_le_mul_left 12 h1]

namespace TwoZero

variable {x y : α} {E E' : Finset α} {k : ℕ}

theorem not_only_large_twelve (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h12 : (ground F).card = 12) {X₀ Y₀ : Finset α}
    (hX₀ : X₀ ∈ F₁₀) (hY₀ : Y₀ ∈ F₀₁) (h3 : 3 ≤ (ground F \ (X₀ ∪ Y₀)).card)
    (honly : ∀ X ∈ F₁₀, ∀ Y ∈ F₀₁, 3 ≤ (ground F \ (X ∪ Y)).card → X ∪ Y = X₀ ∪ Y₀) : False := by
  obtain ⟨R, hR⟩ : ∃ R, R + 2 = 12 + k := ⟨10 + k, by omega⟩
  have hR' : R = 13 ∨ R = 14 := by omega
  have hmem := union_mem_both hF hX₀ hY₀
  have hns : X₀ ∪ Y₀ ∉ stair F x y := fun hS => by
    have := ht.toBandPair.pair_le_two hF (by rw [ht.card_both hF]; omega) hX₀ hS
    rw [filter_not_mem_and] at this; omega
  have hc : LargeCross F x y (X₀ ∪ Y₀) k :=
    { toBandPair := ht.toBandPair, mem_both := hmem, not_stair := hns, three_le := h3,
      small := fun X hX Y hY hne => by
        rw [filter_not_mem_and]; by_contra hgt; exact hne (honly X hX Y hY (by omega)) }
  rw [ht.both] at hmem
  rcases mem_insert.1 hmem with h' | h'
  · rw [h'] at hc
    have hB := ht.bounds hF hc hX₀ hY₀ h' (by omega) (R := R) (by omega)
    rw [h12] at hB
    exact two_zero_one_large_twelve_absurd hR' hB
  · rcases mem_insert.1 h' with h'' | h''
    · rw [h''] at hc
      have hB := ht.swap.bounds hF hc hX₀ hY₀ h'' (by omega) (R := R) (by omega)
      rw [h12] at hB
      exact two_zero_one_large_twelve_absurd hR' hB
    · exact hns h''

theorem two_large_twelve (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h12 : (ground F).card = 12) :
    ∃ X₁ ∈ F₁₀, ∃ Y₁ ∈ F₀₁, ∃ X₂ ∈ F₁₀, ∃ Y₂ ∈ F₀₁, X₁ ∪ Y₁ ≠ X₂ ∪ Y₂ ∧
      3 ≤ (ground F \ (X₁ ∪ Y₁)).card ∧ 3 ≤ (ground F \ (X₂ ∪ Y₂)).card := by
  obtain ⟨X₀, hX₀, Y₀, hY₀, h3⟩ := ht.exists_large hF hk3 hk4 (by omega)
  by_contra hno
  refine ht.not_only_large_twelve hF hk3 hk4 h12 hX₀ hY₀ h3 fun X hX Y hY hXY => ?_
  by_contra hne
  exact hno ⟨X, hX, Y, hY, X₀, hX₀, Y₀, hY₀, hne, hXY, h3⟩

theorem realized_both_twelve (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h12 : (ground F).card = 12) :
    ∃ X₁ ∈ F₁₀, ∃ Y₁ ∈ F₀₁, X₁ ∪ Y₁ = E ∧
      ∃ X₂ ∈ F₁₀, ∃ Y₂ ∈ F₀₁, X₂ ∪ Y₂ = E' ∧
        3 ≤ (ground F \ E).card ∧ 3 ≤ (ground F \ E').card := by
  obtain ⟨X₁, hX₁, Y₁, hY₁, X₂, hX₂, Y₂, hY₂, hne, h1, h2⟩ :=
    ht.two_large_twelve hF hk3 hk4 h12
  have hcross : ∀ {X Y : Finset α}, X ∈ F₁₀ → Y ∈ F₀₁ →
      3 ≤ (ground F \ (X ∪ Y)).card → X ∪ Y = E ∨ X ∪ Y = E' := fun hX hY hlarge => by
    have hm := union_mem_both hF hX hY
    rw [ht.both] at hm
    rcases mem_insert.1 hm with hE | hm
    · exact Or.inl hE
    rcases mem_insert.1 hm with hE' | hstair
    · exact Or.inr hE'
    · have hs := ht.toBandPair.pair_le_two hF (by rw [ht.card_both hF]; omega) hX hstair
      rw [filter_not_mem_and] at hs; omega
  rcases hcross hX₁ hY₁ h1 with h1E | h1E' <;> rcases hcross hX₂ hY₂ h2 with h2E | h2E'
  · exact (hne (h1E.trans h2E.symm)).elim
  · exact ⟨X₁, hX₁, Y₁, hY₁, h1E, X₂, hX₂, Y₂, hY₂, h2E', by rwa [← h1E], by rwa [← h2E']⟩
  · exact ⟨X₂, hX₂, Y₂, hY₂, h2E, X₁, hX₁, Y₁, hY₁, h1E', by rwa [← h2E], by rwa [← h1E']⟩
  · exact (hne (h1E'.trans h2E'.symm)).elim

theorem nested_gap_five_absurd_twelve (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (_hk4 : k ≤ 4) (h12 : (ground F).card = 12) (hsub : E' ⊂ E)
    (hlarge : 3 ≤ (ground F \ E').card) {X₀ Y₀ : Finset α} (hX₀ : X₀ ∈ F₁₀) (_hY₀ : Y₀ ∈ F₀₁)
    (hreal : X₀ ∪ Y₀ = E') (hgap : 5 ≤ (E \ E').card) : False := by
  have hE'mem : E' ∈ F₁₁ := ht.mem_both'
  have hEmem : E ∈ F₁₁ := ht.mem_both
  obtain ⟨hE'F, hxE', hyE'⟩ := mem_filter.1 hE'mem
  obtain ⟨hEF, -⟩ := mem_filter.1 hEmem
  obtain ⟨hX₀F, hxX₀, hyX₀⟩ := mem_filter.1 hX₀
  let Q := E \ E'
  have hQground : Q ⊆ ground F := fun z hz => subset_ground hEF (mem_sdiff.1 hz).1
  have htrace : ∀ A ∈ F, ¬ A ⊆ E' → (Q.filter (fun z => z ∉ A)).card ≤ 2 := fun A hA hact => by
    have hm : E' ∪ A ∈ F₁₁ := mem_filter.2 ⟨hF.counterexample.closed _ hE'F _ hA,
      mem_union_left _ hxE', mem_union_left _ hyE'⟩
    rw [ht.both] at hm
    rcases mem_insert.1 hm with hE | hm
    · have hempty : Q.filter (fun z => z ∉ A) = ∅ := filter_eq_empty_iff.2 fun z hzQ hzA => by
        obtain ⟨hzE, hzE'⟩ := mem_sdiff.1 hzQ
        exact (mem_union.1 (hE ▸ hzE)).elim hzE' hzA
      rw [hempty, card_empty]; exact Nat.zero_le _
    rcases mem_insert.1 hm with hE' | hstair
    · exact (hact (by rw [← hE']; exact subset_union_right)).elim
    · have hS : X₀ ∪ (Y₀ ∪ A) ∈ stair F x y := by rw [← union_assoc, hreal]; exact hstair
      refine le_trans (card_le_card ?_) (hF.cross_card_le_of_stair ht.x_mem ht.y_mem ht.ne
        ht.x_undom ht.y_undom (by rw [ht.card_both hF]; omega) hX₀F hxX₀ hyX₀ hS)
      intro z hz
      obtain ⟨hzQ, hzA⟩ := mem_filter.1 hz
      obtain ⟨hzE, hzE'⟩ := mem_sdiff.1 hzQ
      refine mem_sdiff.2 ⟨hQground (mem_sdiff.2 ⟨hzE, hzE'⟩), ?_⟩
      rw [mem_union, not_or]
      refine ⟨fun hzX => hzE' (hreal ▸ mem_union_left _ hzX), ?_⟩
      rw [mem_union, not_or]
      exact ⟨fun hzY => hzE' (hreal ▸ mem_union_right _ hzY), hzA⟩
  have hlower : ∀ T : Finset (Finset α), (∀ A ∈ T, A ∈ F ∧ ¬ A ⊆ E') →
      (Q.card - 2) * T.card ≤ ∑ z ∈ Q, freq T z := fun T hT => by
    rw [sum_freq_eq_sum_card_inter]
    have h := card_nsmul_le_sum T (fun A => (Q ∩ A).card) (Q.card - 2) fun A hA => by
      have hsplit := card_filter_add_card_filter_not (s := Q) (fun z => z ∈ A)
      have := htrace A (hT A hA).1 (hT A hA).2
      rw [filter_mem_eq_inter] at hsplit; omega
    simpa [smul_eq_mul, mul_comm] using h
  have hupper : ∑ z ∈ Q, (freq F₀₀ z + freq F₁₀ z + freq F₀₁ z) ≤ Q.card * (14 + k) := by
    calc ∑ z ∈ Q, (freq F₀₀ z + freq F₁₀ z + freq F₀₁ z)
        ≤ ∑ _z ∈ Q, (14 + k) := sum_le_sum fun z hz => by
          have hp := ht.toBandPair.point hF (hQground hz)
          have hs := freq_mono (ht.toBandPair.stair_subset_both hF) z; omega
      _ = Q.card * (14 + k) := by rw [sum_const, smul_eq_mul]
  have i00 : (Q.card - 2) * ((F₀₀).filter (fun A => ¬ A ⊆ E')).card ≤ ∑ z ∈ Q, freq F₀₀ z :=
    (hlower _ fun A hA => ⟨(mem_filter.1 (mem_filter.1 hA).1).1, (mem_filter.1 hA).2⟩).trans
      (sum_le_sum fun z _ => freq_mono (filter_subset _ _) z)
  have i10 : (Q.card - 2) * ((F₁₀).filter (fun A => ¬ A ⊆ E')).card ≤ ∑ z ∈ Q, freq F₁₀ z :=
    (hlower _ fun A hA => ⟨(mem_filter.1 (mem_filter.1 hA).1).1, (mem_filter.1 hA).2⟩).trans
      (sum_le_sum fun z _ => freq_mono (filter_subset _ _) z)
  have i01 : (Q.card - 2) * ((F₀₁).filter (fun A => ¬ A ⊆ E')).card ≤ ∑ z ∈ Q, freq F₀₁ z :=
    (hlower _ fun A hA => ⟨(mem_filter.1 (mem_filter.1 hA).1).1, (mem_filter.1 hA).2⟩).trans
      (sum_le_sum fun z _ => freq_mono (filter_subset _ _) z)
  have hinc : (Q.card - 2) * (((F₀₀).filter (fun A => ¬ A ⊆ E')).card +
      ((F₁₀).filter (fun A => ¬ A ⊆ E')).card + ((F₀₁).filter (fun A => ¬ A ⊆ E')).card) ≤
      Q.card * (14 + k) := by
    have hsum : (∑ z ∈ Q, freq F₀₀ z) + (∑ z ∈ Q, freq F₁₀ z) + (∑ z ∈ Q, freq F₀₁ z) =
        ∑ z ∈ Q, (freq F₀₀ z + freq F₁₀ z + freq F₀₁ z) := by
      rw [sum_add_distrib, sum_add_distrib]
    linarith [mul_add (Q.card - 2) (((F₀₀).filter (fun A => ¬ A ⊆ E')).card +
      ((F₁₀).filter (fun A => ¬ A ⊆ E')).card) ((F₀₁).filter (fun A => ¬ A ⊆ E')).card,
      mul_add (Q.card - 2) ((F₀₀).filter (fun A => ¬ A ⊆ E')).card
        ((F₁₀).filter (fun A => ¬ A ⊆ E')).card]
  have hd := ht.card_D00_nested_le_one hF hsub hX₀ (hreal ▸ subset_union_left)
  have hsides := ht.sides_of_nested hF hsub hlarge
  have c00 := card_filter_add_card_filter_not (s := F₀₀) (fun A => A ⊆ E')
  have c10 := card_filter_add_card_filter_not (s := F₁₀) (fun A => A ⊆ E')
  have c01 := card_filter_add_card_filter_not (s := F₀₁) (fun A => A ⊆ E')
  have hact : 25 + 2 * k ≤ ((F₀₀).filter (fun A => ¬ A ⊆ E')).card +
      ((F₁₀).filter (fun A => ¬ A ⊆ E')).card + ((F₀₁).filter (fun A => ¬ A ⊆ E')).card := by
    have := ht.c00; have := ht.c10; have := ht.c01; omega
  obtain ⟨j, hj⟩ : ∃ j, Q.card = j + 5 := ⟨Q.card - 5, by dsimp only [Q]; omega⟩
  rw [hj, show j + 5 - 2 = j + 3 by omega] at hinc
  have := Nat.mul_le_mul_left (j + 3) hact
  nlinarith

theorem nestedGapSmall_twelve (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h12 : (ground F).card = 12) : NestedGapSmall E E' := by
  obtain ⟨A, hA, B, hB, hrealE, C, hC, D, hD, hrealE', hlargeE, hlargeE'⟩ :=
    ht.realized_both_twelve hF hk3 hk4 h12
  constructor
  · intro hEE; by_contra hle
    have h5 : 5 ≤ (E' \ E).card := by omega
    have hstrict : E ⊂ E' := Finset.ssubset_iff_subset_ne.2 ⟨hEE, by rintro rfl; simp at h5⟩
    exact ht.swap.nested_gap_five_absurd_twelve hF hk3 hk4 h12 hstrict hlargeE hA hB hrealE h5
  · intro hEE; by_contra hle
    have h5 : 5 ≤ (E \ E').card := by omega
    have hstrict : E' ⊂ E := Finset.ssubset_iff_subset_ne.2 ⟨hEE, by rintro rfl; simp at h5⟩
    exact ht.nested_gap_five_absurd_twelve hF hk3 hk4 h12 hstrict hlargeE' hC hD hrealE' h5

theorem incomparable_three_absurd_twelve (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h12 : (ground F).card = 12)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hb : (ground F \ E).card = 3)
    (hc : (ground F \ E').card = 3) : False := by
  have hW := ht.weight_le_three hF hinc (R := 10 + k) (by omega) (by omega) hb hc
  have hV := hF.cell00_triple_weight (x := x) (y := y) htri (by rw [ht.c00]; omega)
  rw [ht.c00] at hV
  have h4 : 4 ≤ (ground F₀₀).card := four_le_card_ground
    (fun D hD => hF.counterexample.three_le_card (mem_filter.1 hD).1) (by rw [ht.c00]; omega)
  omega

end TwoZero

end FranklHeightSix
