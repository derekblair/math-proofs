import MathProofs.FranklHeightSix.Twelve.Cert
import MathProofs.FranklHeightSix.Twelve.RegularAndBands

/-!
# The `n = 12` height-six bands 5 and 6: complete `TwoZero` exclusion and `headline_of_twelve`

Completes the exclusion of bands 5 and 6 (`|F| = 54, 56`) for every minimum height-six
counterexample on `n = 12` points, discharging every residual `TwoZero` configuration:

* `TwoZero.nested_attached_absurd_twelve` and `TwoZero.nested_atomic_absurd_twelve` (nested);
* `TwoZero.incomparable_attached_five_absurd_twelve`,
  `TwoZero.incomparable_both_attached_absurd_twelve`,
  `TwoZero.incomparable_attached_three_absurd_twelve`,
  `TwoZero.incomparable_one_attached_absurd_twelve` (incomparable with an attached block);
* `TwoZero.incomparable_both_atomic_absurd_twelve` (incomparable, both blocks atomic);
* `TwoZero.absurd_twelve`, `CriticalPair.absurd_twelve`, and `headline_of_twelve`:
  every minimum height-six counterexample on `n = 12` points satisfies `4n + 10 ≤ |F|`.
-/

namespace FranklHeightSix

open Finset

open scoped PairCells

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}

/-! ### Elementary geometric helpers -/

/-- In a union-closed family of height at most two, every member has size at least `|D| - 2`. -/
theorem card_sub_two_le_of_heightLE_two {D : Finset (Finset α)} (hD : UnionClosed D)
    (hh : HeightLE D 2) {G : Finset α} (hG : G ∈ D) : D.card - 2 ≤ G.card := by
  by_cases hle2 : D.card ≤ 2
  · omega
  have hne : D.Nonempty := ⟨G, hG⟩
  set T := ground D
  have hTD : T ∈ D := hD.ground_mem hne
  have hunion : ∀ A ∈ D.erase T, ∀ B ∈ D.erase T, A ≠ B → A ∪ B = T := fun A hA B hB hAB => by
    have hAF := (mem_erase.1 hA).2; have hAT := (mem_erase.1 hA).1
    have hBF := (mem_erase.1 hB).2; have hBT := (mem_erase.1 hB).1
    have hABT : A ∪ B ⊆ T := union_subset (subset_ground hAF) (subset_ground hBF)
    have hnotAB : ¬ A ⊆ B := fun hsub => by
      have hC : ({A, B, T} : Finset (Finset α)) ⊆ D := by
        intro X hX; simp only [mem_insert, mem_singleton] at hX
        rcases hX with rfl | rfl | rfl <;> assumption
      have hch : IsChain (· ⊆ ·) (({A, B, T} : Finset (Finset α)) : Set (Finset α)) := by
        intro X hX Y hY _; simp only [mem_coe, mem_insert, mem_singleton] at hX hY
        rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
        all_goals first
          | exact Or.inl Subset.rfl | exact Or.inl hsub | exact Or.inr hsub
          | exact Or.inl (subset_ground hAF) | exact Or.inr (subset_ground hAF)
          | exact Or.inl (subset_ground hBF) | exact Or.inr (subset_ground hBF)
      have hc3 : ({A, B, T} : Finset (Finset α)).card = 3 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [hBT]
        · simp [hAB, hAT]
      have := hh _ hC hch; omega
    by_contra hneT
    have hneB : B ≠ A ∪ B := fun h => hnotAB (subset_union_left.trans h.symm.subset)
    have hC : ({B, A ∪ B, T} : Finset (Finset α)) ⊆ D := by
      intro X hX; simp only [mem_insert, mem_singleton] at hX
      rcases hX with rfl | rfl | rfl
      · exact hBF
      · exact hD A hAF B hBF
      · exact hTD
    have hch : IsChain (· ⊆ ·) (({B, A ∪ B, T} : Finset (Finset α)) : Set (Finset α)) := by
      intro X hX Y hY _; simp only [mem_coe, mem_insert, mem_singleton] at hX hY
      rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
      all_goals first
        | exact Or.inl Subset.rfl | exact Or.inl subset_union_right
        | exact Or.inr subset_union_right
        | exact Or.inl (subset_ground hBF) | exact Or.inr (subset_ground hBF)
        | exact Or.inl hABT | exact Or.inr hABT
    have hc3 : ({B, A ∪ B, T} : Finset (Finset α)).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hneT]
      · simp [hneB, hBT]
    have := hh _ hC hch; omega
  have hdisj : ((D.erase T) : Set (Finset α)).PairwiseDisjoint (fun A => T \ A) := by
    intro A hA B hB hAB
    rw [Function.onFun, disjoint_left]
    intro z hzA hzB
    obtain ⟨hzT, hznA⟩ := mem_sdiff.1 hzA; obtain ⟨-, hznB⟩ := mem_sdiff.1 hzB
    have : z ∈ A ∪ B := hunion A (mem_coe.1 hA) B (mem_coe.1 hB) hAB ▸ hzT
    exact (mem_union.1 this).elim hznA hznB
  have hpos : ∀ A ∈ D.erase T, 1 ≤ (T \ A).card := fun A hA => by
    obtain ⟨hAT, hAD⟩ := mem_erase.1 hA
    exact card_pos.2 (sdiff_nonempty.2 fun h => hAT (Subset.antisymm (subset_ground hAD) h))
  by_cases hGT : G = T
  · subst hGT
    have hsub : (D.erase T).biUnion (fun A => T \ A) ⊆ T :=
      biUnion_subset.2 fun _ _ => sdiff_subset
    have hsum : D.card - 1 ≤ ∑ A ∈ D.erase T, (T \ A).card := by
      calc D.card - 1 = (D.erase T).card := (card_erase_of_mem hTD).symm
        _ = ∑ _A ∈ D.erase T, 1 := by simp
        _ ≤ ∑ A ∈ D.erase T, (T \ A).card := sum_le_sum hpos
    have hcard := (card_biUnion hdisj).symm ▸ card_le_card hsub
    omega
  · have hGe : G ∈ D.erase T := mem_erase.2 ⟨hGT, hG⟩
    have hsub : ((D.erase T).erase G).biUnion (fun A => T \ A) ⊆ G :=
      biUnion_subset.2 fun A hA z hz => by
        obtain ⟨hAG, hAe⟩ := mem_erase.1 hA
        obtain ⟨hzT, hznA⟩ := mem_sdiff.1 hz
        have : z ∈ A ∪ G := hunion A hAe G hGe hAG ▸ hzT
        exact (mem_union.1 this).resolve_left hznA
    have hdisj' := hdisj.subset (coe_subset.2 (erase_subset G (D.erase T)))
    have hsum : D.card - 2 ≤ ∑ A ∈ (D.erase T).erase G, (T \ A).card := by
      calc D.card - 2 = ((D.erase T).erase G).card := by
            rw [card_erase_of_mem hGe, card_erase_of_mem hTD]; omega
        _ = ∑ _A ∈ (D.erase T).erase G, 1 := by simp
        _ ≤ ∑ A ∈ (D.erase T).erase G, (T \ A).card :=
            sum_le_sum fun A hA => hpos A (mem_of_mem_erase hA)
    have hcard := (card_biUnion hdisj').symm ▸ card_le_card hsub
    omega

namespace TwoZero

variable {x y : α} {E E' : Finset α} {k : ℕ}

private theorem sdiff_sdiff_comm (U A B : Finset α) : (U \ A) \ B = (U \ B) \ A := by
  ext z; simp only [mem_sdiff]; tauto

/-! ### Nested exclusions at `n = 12` -/

theorem nested_attached_absurd_twelve (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h12 : (ground F).card = 12)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (hsub : E' ⊂ E) (hatt : ¬ AtomicBlock F E) : False := by
  obtain ⟨X₁, hX₁, Y₁, hY₁, hrealE, X₂, hX₂, Y₂, hY₂, hrealE', hlarge, hlarge'⟩ :=
    ht.realized_both_twelve hF hk3 hk4 h12
  have hq4 : (E \ E').card ≤ 4 := (ht.nestedGapSmall_twelve hF hk3 hk4 h12).2 hsub.subset
  have hq1 : 1 ≤ (E \ E').card := by
    have := card_sdiff_add_card_eq_card hsub.subset; have := card_lt_card hsub; omega
  have hUV := ht.sides_of_attached_nested hF hsub hlarge hatt
  have hd1 := ht.card_D00_le_one_of_attached hF hatt hX₁ (hrealE ▸ subset_union_left)
  by_cases hb5 : 5 ≤ (ground F \ E).card
  · have hinc := ht.incidence_three_cells hF hsub.not_subset
      (ht.principal_le_two hF hX₁ (hrealE ▸ subset_union_left))
    have hdiff : ((ground F \ E) \ E').card ≤ (ground F \ E).card := card_le_card sdiff_subset
    have c10 := card_filter_add_card_filter_not (s := F₁₀) (fun A => A ⊆ E)
    have c01 := card_filter_add_card_filter_not (s := F₀₁) (fun A => A ⊆ E)
    have c00 := card_filter_add_card_filter_not (s := F₀₀) (fun A => A ⊆ E)
    have hT : 18 + (ground F \ E).card + 2 * k ≤
        ((F₁₀).filter (fun G => ¬ G ⊆ E)).card + ((F₀₁).filter (fun G => ¬ G ⊆ E)).card +
          ((F₀₀).filter (fun G => ¬ G ⊆ E)).card := by
      have := ht.c10; have := ht.c01; have := ht.c00; omega
    have hmul := Nat.mul_le_mul_left ((ground F \ E).card - 2) hT
    obtain ⟨c, hc⟩ : ∃ c, (ground F \ E).card = c + 5 := ⟨(ground F \ E).card - 5, by omega⟩
    rw [hc] at hinc hmul hdiff
    rw [show c + 5 - 2 = c + 3 by omega] at hinc hmul
    rw [h12] at hinc
    rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;> nlinarith only [hmul, hinc, hdiff]
  · obtain ⟨R, hR⟩ : ∃ R, R + 2 = 12 + k := ⟨10 + k, by omega⟩
    have hW := ht.nested_weight_le hF hsub hlarge hX₁ hY₁ hrealE hX₂ hY₂ hrealE' (R := R) (by omega)
    have huv := ht.sides_of_nested hF hsub hlarge'
    have hlEq : (ground F \ E').card = (ground F \ E).card + (E \ E').card := by
      have := card_sdiff_add_card_eq_card ht.E_subset
      have := card_sdiff_add_card_eq_card ht.swap.E_subset
      have := card_sdiff_add_card_eq_card hsub.subset; omega
    have hV := hF.cell00_triple_weight_four (x := x) (y := y) htri (by rw [ht.c00]; omega)
    rw [ht.c00] at hV
    have hPB : 4 * ((R₁₀).card * (R₀₁).card) ≤ ((R₁₀).card + (R₀₁).card) ^ 2 := by
      nlinarith [sq_nonneg (((R₁₀).card : ℤ) - (R₀₁).card)]
    have hpL : 4 * (((F₁₀).filter (fun A => A ⊆ E')).card *
        ((F₀₁).filter (fun A => A ⊆ E')).card) ≤
        (((F₁₀).filter (fun A => A ⊆ E')).card + ((F₀₁).filter (fun A => A ⊆ E')).card) ^ 2 := by
      nlinarith [sq_nonneg ((((F₁₀).filter (fun A => A ⊆ E')).card : ℤ) -
        ((F₀₁).filter (fun A => A ⊆ E')).card)]
    have hV' : 148 ≤ 3 * ∑ z ∈ ground F, freq F₀₀ z := by omega
    have hmR := Nat.mul_le_mul_left R hV'
    rcases (show (ground F \ E).card = 3 ∨ (ground F \ E).card = 4 by omega) with hb | hb <;>
      rcases (show (E \ E').card = 1 ∨ (E \ E').card = 2 ∨ (E \ E').card = 3 ∨
        (E \ E').card = 4 by omega) with hq | hq | hq | hq <;>
      rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
    all_goals
      rw [hb, hq] at hW hUV hlEq
      have hPB' : 4 * ((R₁₀).card * (R₀₁).card) ≤ (12 + (E \ E').card - (ground F \ E).card) ^ 2 :=
        by rw [hb, hq]; exact hPB.trans (Nat.pow_le_pow_left (by omega) 2)
      have hpL' : 4 * (((F₁₀).filter (fun A => A ⊆ E')).card *
          ((F₀₁).filter (fun A => A ⊆ E')).card) ≤
          (12 - (ground F \ E).card - (E \ E').card) ^ 2 :=
        by rw [hb, hq]; exact hpL.trans (Nat.pow_le_pow_left (by omega) 2)
      rw [hb, hq] at hPB' hpL'
      nlinarith only [hW, hmR, hPB', hpL', hR]

theorem nested_atomic_le_twelve (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h12 : (ground F).card = 12)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (hsub : E' ⊂ E) (hat : AtomicBlock F E)
    (hqle : projQ (11 + k) (R₀₁).card ≤ projQ (11 + k) (R₁₀).card) : False := by
  obtain ⟨X₁, hX₁, Y₁, hY₁, hrealE, X₂, hX₂, Y₂, hY₂, hrealE', hlarge, hlarge'⟩ :=
    ht.realized_both_twelve hF hk3 hk4 h12
  have hq4 : (E \ E').card ≤ 4 := (ht.nestedGapSmall_twelve hF hk3 hk4 h12).2 hsub.subset
  have hq1 : 1 ≤ (E \ E').card := by
    have := card_sdiff_add_card_eq_card hsub.subset; have := card_lt_card hsub; omega
  have hWB := ht.wout_B_nested_le hF hsub hlarge hX₁ hY₁ hrealE hX₂ hY₂ hrealE'
    (R := 10 + k) (by omega)
  have hW := ht.nested_weight_le hF hsub hlarge hX₁ hY₁ hrealE hX₂ hY₂ hrealE'
    (R := 10 + k) (by omega)
  have huv := ht.sides_of_nested hF hsub hlarge'
  have hlEq : (ground F \ E').card = (ground F \ E).card + (E \ E').card := by
    have := card_sdiff_add_card_eq_card ht.E_subset
    have := card_sdiff_add_card_eq_card ht.swap.E_subset
    have := card_sdiff_add_card_eq_card hsub.subset; omega
  have hbq : (ground F \ E).card + (E \ E').card + 2 ≤ 12 := by
    have := ht.swap.card_E; have := ht.swap.two_le_card_E; omega
  have hpL : 4 * (((F₁₀).filter (fun A => A ⊆ E')).card *
      ((F₀₁).filter (fun A => A ⊆ E')).card) ≤
      (12 - (ground F \ E).card - (E \ E').card) ^ 2 := by
    have h1 : 4 * (((F₁₀).filter (fun A => A ⊆ E')).card *
        ((F₀₁).filter (fun A => A ⊆ E')).card) ≤
        (((F₁₀).filter (fun A => A ⊆ E')).card + ((F₀₁).filter (fun A => A ⊆ E')).card) ^ 2 := by
      nlinarith [sq_nonneg ((((F₁₀).filter (fun A => A ⊆ E')).card : ℤ) -
        ((F₀₁).filter (fun A => A ⊆ E')).card)]
    exact h1.trans (Nat.pow_le_pow_left (by omega) 2)
  have hVau := hF.cell00_triple_weight_four (x := x) (y := y) htri (by rw [ht.c00]; omega)
  rw [ht.c00] at hVau
  have hlow := ht.wout_B_nested_ge hF hsub hlarge hX₁ (hrealE ▸ subset_union_left) hX₂ hY₂ hrealE'
  dsimp only at hlow
  have hr_eq : (ground F).card + k - 1 = 11 + k := by omega
  have hA_card : ((F₀₀).filter (fun G => ¬ G ⊆ E)).card = 13 - (D₀₀).card := by
    have h1 := card_filter_add_card_filter_not (s := F₀₀) (fun G => G ⊆ E)
    have := ht.c00; omega
  rw [hr_eq, hA_card] at hlow
  have hFle : (((F₀₀).filter (fun G => ¬ G ⊆ E)).filter (fun G => E \ E' ⊆ G)).card ≤
      13 - (D₀₀).card := by rw [← hA_card]; exact card_le_card (filter_subset _ _)
  have hinc_raw := ht.incidence_three_cells hF hsub.not_subset hat
  have hdiff : ((ground F \ E) \ E').card ≤ (ground F \ E).card := card_le_card sdiff_subset
  have hc10 := card_filter_add_card_filter_not (s := F₁₀) (fun G => G ⊆ E)
  have hc01 := card_filter_add_card_filter_not (s := F₀₁) (fun G => G ⊆ E)
  have hinc : ((ground F \ E).card - 1) *
      ((11 + k) - (R₁₀).card + ((11 + k) - (R₀₁).card) + (13 - (D₀₀).card)) ≤
      (ground F \ E).card * (14 + k) := by
    have := ht.c10; have := ht.c01; have := ht.c00
    have e1 : ((F₁₀).filter (fun G => ¬ G ⊆ E)).card = 11 + k - (R₁₀).card := by omega
    have e2 : ((F₀₁).filter (fun G => ¬ G ⊆ E)).card = 11 + k - (R₀₁).card := by omega
    rw [e1, e2, hA_card, h12] at hinc_raw
    nlinarith only [hinc_raw, hdiff]
  have hcapV_raw := ht.incidence_two_cells_right hF hsub.not_subset hat
  have hcapV : ((ground F \ E).card - 1) * ((11 + k) - (R₀₁).card + (13 - (D₀₀).card)) ≤
      (ground F \ E).card * (11 + k) := by
    have := ht.c01
    have e2 : ((F₀₁).filter (fun G => ¬ G ⊆ E)).card = 11 + k - (R₀₁).card := by omega
    rw [e2, hA_card, hr_eq] at hcapV_raw; exact hcapV_raw
  have hqf3 := ht.card_qfull_le_three_cell hF hsub hlarge hX₂ hY₂ hrealE'
  have hd_ub := ht.card_D00_le hF (ht.heightLE_D00_two hF hlarge hX₁ (hrealE ▸ subset_union_left))
  have hU1 : 1 ≤ (R₁₀).card := card_pos.2 ⟨X₁, mem_filter.2 ⟨hX₁, hrealE ▸ subset_union_left⟩⟩
  have hV1 : 1 ≤ (R₀₁).card := card_pos.2 ⟨Y₁, mem_filter.2 ⟨hY₁, hrealE ▸ subset_union_right⟩⟩
  exact TwelveCert.nested_atomic_twelve_absurd hk3 hk4 hlarge hq1 hq4 hbq hU1 hV1
    (by have := ht.c10; omega) (by have := ht.c01; omega) hqle (by omega) hFle hpL (by omega)
    hW hWB hinc hcapV (by omega) hlow

theorem nested_atomic_absurd_twelve (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h12 : (ground F).card = 12)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (hsub : E' ⊂ E) (hat : AtomicBlock F E) : False := by
  rcases le_total (projQ (11 + k) (R₀₁).card) (projQ (11 + k) (R₁₀).card) with hle | hle
  · exact ht.nested_atomic_le_twelve hF hk3 hk4 h12 htri hsub hat hle
  · refine ht.swap_xy.nested_atomic_le_twelve hF hk3 hk4 h12 htri hsub hat ?_
    have e1 : F.filter (fun A => y ∈ A ∧ x ∉ A) = F₀₁ := by ext A; simp only [mem_filter]; tauto
    have e2 : F.filter (fun A => y ∉ A ∧ x ∈ A) = F₁₀ := by ext A; simp only [mem_filter]; tauto
    rw [e1, e2]; exact hle

theorem nested_absurd_twelve (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h12 : (ground F).card = 12)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (hnested : E' ⊆ E ∨ E ⊆ E') : False := by
  rcases hnested with h1 | h2
  · have hsub : E' ⊂ E := Finset.ssubset_iff_subset_ne.2 ⟨h1, ht.ne_extra.symm⟩
    by_cases hat : AtomicBlock F E
    · exact ht.nested_atomic_absurd_twelve hF hk3 hk4 h12 htri hsub hat
    · exact ht.nested_attached_absurd_twelve hF hk3 hk4 h12 htri hsub hat
  · have hsub : E ⊂ E' := Finset.ssubset_iff_subset_ne.2 ⟨h2, ht.ne_extra⟩
    by_cases hat : AtomicBlock F E'
    · exact ht.swap.nested_atomic_absurd_twelve hF hk3 hk4 h12 htri hsub hat
    · exact ht.swap.nested_attached_absurd_twelve hF hk3 hk4 h12 htri hsub hat

/-! ### Incomparable attached exclusions at `n = 12` -/

theorem incomparable_attached_five_absurd_twelve (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h12 : (ground F).card = 12)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hatt : ¬ AtomicBlock F E)
    (hb5 : 5 ≤ (ground F \ E).card) : False := by
  obtain ⟨X₁, hX₁, _, _, hrealE, _, _, _, _, _, hlarge, _⟩ :=
    ht.realized_both_twelve hF hk3 hk4 h12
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

theorem incomparable_both_attached_absurd_twelve (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h12 : (ground F).card = 12)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hatt : ¬ AtomicBlock F E) (hatt' : ¬ AtomicBlock F E') :
    False := by
  obtain ⟨X₁, hX₁, Y₁, hY₁, hrealE, X₂, hX₂, Y₂, hY₂, hrealE', hlarge, hlarge'⟩ :=
    ht.realized_both_twelve hF hk3 hk4 h12
  have hb4 : (ground F \ E).card ≤ 4 := by
    by_contra h5
    exact ht.incomparable_attached_five_absurd_twelve hF hk3 hk4 h12 hinc hatt (by omega)
  have hc4 : (ground F \ E').card ≤ 4 := by
    by_contra h5
    exact ht.swap.incomparable_attached_five_absurd_twelve hF hk3 hk4 h12 ⟨hinc.2, hinc.1⟩ hatt'
      (by omega)
  have hsB := ht.sides_of_attached_incomparable hF hinc hlarge hatt
  have hsC := ht.swap.sides_of_attached_incomparable hF ⟨hinc.2, hinc.1⟩ hlarge' hatt'
  have hW := ht.incomparable_weight_le hF hinc hlarge hlarge' hX₁ hY₁ hrealE hX₂ hY₂ hrealE'
    (R := 10 + k) (by omega)
  have hV := hF.cell00_triple_weight_four (x := x) (y := y) htri (by rw [ht.c00]; omega)
  rw [ht.c00] at hV
  have hPB : 4 * ((R₁₀).card * (R₀₁).card) ≤ 81 := by
    have h1 : 4 * ((R₁₀).card * (R₀₁).card) ≤ ((R₁₀).card + (R₀₁).card) ^ 2 := by
      nlinarith [sq_nonneg (((R₁₀).card : ℤ) - (R₀₁).card)]
    exact h1.trans (Nat.pow_le_pow_left (show (R₁₀).card + (R₀₁).card ≤ 9 by omega) 2)
  have hPC : 4 * (((F₁₀).filter (fun A => A ⊆ E')).card *
      ((F₀₁).filter (fun A => A ⊆ E')).card) ≤ 81 := by
    have h1 : 4 * (((F₁₀).filter (fun A => A ⊆ E')).card *
        ((F₀₁).filter (fun A => A ⊆ E')).card) ≤
        (((F₁₀).filter (fun A => A ⊆ E')).card + ((F₀₁).filter (fun A => A ⊆ E')).card) ^ 2 := by
      nlinarith [sq_nonneg ((((F₁₀).filter (fun A => A ⊆ E')).card : ℤ) -
        ((F₀₁).filter (fun A => A ⊆ E')).card)]
    exact h1.trans (Nat.pow_le_pow_left
      (show ((F₁₀).filter (fun A => A ⊆ E')).card + ((F₀₁).filter (fun A => A ⊆ E')).card ≤ 9 by
        omega) 2)
  have hW' : (10 + k) * ∑ z ∈ ground F, freq F₀₀ z ≤
      2 * ((R₁₀).card * (R₀₁).card) +
      2 * (((F₁₀).filter (fun A => A ⊆ E')).card * ((F₀₁).filter (fun A => A ⊆ E')).card) +
      (10 + k) * (10 + k) * 2 + (10 + k) * 8 := by
    have hb' := Nat.mul_le_mul_right ((R₁₀).card * (R₀₁).card) hb4
    have hc' := Nat.mul_le_mul_right (((F₁₀).filter (fun A => A ⊆ E')).card *
      ((F₀₁).filter (fun A => A ⊆ E')).card) hc4
    have hbc := Nat.mul_le_mul_left (10 + k) (show (ground F \ E).card + (ground F \ E').card ≤ 8
      by omega)
    nlinarith only [hW, hb', hc', hbc]
  have hm := Nat.mul_le_mul_left (10 + k) (show 148 ≤ 3 * ∑ z ∈ ground F, freq F₀₀ z by omega)
  rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;> nlinarith only [hm, hW', hPB, hPC]

/-- At `n = 12`, an attached block `B` (`b = 4`) cannot pair with `c = 3`: using the disjoint
rectangle side `u_B + u_C ≤ R` and `u_B + v_B ≤ 8`, `u_B ≥ 1` gives `2 P_B + P_C ≤ R^2`, forcing
`W ≤ 49` against Vaughan's bound `148 ≤ 3 W`. -/
theorem incomparable_attached_three_absurd_twelve (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h12 : (ground F).card = 12)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hatt : ¬ AtomicBlock F E)
    (hc3 : (ground F \ E').card = 3) : False := by
  obtain ⟨X₁, hX₁, Y₁, hY₁, hrealE, X₂, hX₂, Y₂, hY₂, hrealE', hlarge, hlarge'⟩ :=
    ht.realized_both_twelve hF hk3 hk4 h12
  have hb4 : (ground F \ E).card ≤ 4 := by
    by_contra h5
    exact ht.incomparable_attached_five_absurd_twelve hF hk3 hk4 h12 hinc hatt (by omega)
  have hb_eq : (ground F \ E).card = 4 := by
    by_contra hne
    exact ht.incomparable_three_absurd_twelve hF hk3 hk4 h12 htri hinc (by omega) hc3
  have hsB := ht.sides_of_attached_incomparable hF hinc hlarge hatt
  set R := 10 + k
  have hR : R + 2 = (ground F).card + k := by omega
  have hW := ht.incomparable_weight_le hF hinc hlarge hlarge' hX₁ hY₁ hrealE hX₂ hY₂ hrealE' hR
  rw [hb_eq, hc3] at hW
  have eX1 := LargeCross.filter_P10 (x := x)
    (ht.not_cy_subset_of_large hF hlarge hX₁ (hrealE ▸ subset_union_left))
  have eY1 := LargeCross.filter_P01 (y := y)
    (ht.not_cx_subset_of_large hF hlarge hX₁ (hrealE ▸ subset_union_left))
  have eX2 := LargeCross.filter_P10 (x := x)
    (ht.swap.not_cy_subset_of_large hF hlarge' hX₂ (hrealE' ▸ subset_union_left))
  have eY2 := LargeCross.filter_P01 (y := y)
    (ht.swap.not_cx_subset_of_large hF hlarge' hX₂ (hrealE' ▸ subset_union_left))
  have huB1 : 1 ≤ (R₁₀).card := card_pos.2 ⟨X₁, mem_filter.2 ⟨hX₁, hrealE ▸ subset_union_left⟩⟩
  have hvB1 : 1 ≤ (R₀₁).card := card_pos.2 ⟨Y₁, mem_filter.2 ⟨hY₁, hrealE ▸ subset_union_right⟩⟩
  have huCR : ((F₁₀).filter (fun A => A ⊆ E')).card ≤ R := by
    rw [← eX2]; exact (card_le_card (filter_subset _ _)).trans_eq (ht.card_P10 hF hR)
  have hvCR : ((F₀₁).filter (fun A => A ⊆ E')).card ≤ R := by
    rw [← eY2]; exact (card_le_card (filter_subset _ _)).trans_eq (ht.card_P01 hF hR)
  have h2PB_PC : 2 * ((R₁₀).card * (R₀₁).card) +
      ((F₁₀).filter (fun A => A ⊆ E')).card * ((F₀₁).filter (fun A => A ⊆ E')).card ≤
      R * R + 8 * (14 - R) := by
    have hRdef : R = 10 + k := rfl
    rcases ht.sides_disjoint_incomparable hF hinc hlarge hlarge' with hdisj | hdisj
    · have hX : (R₁₀).card + ((F₁₀).filter (fun A => A ⊆ E')).card ≤ R := by
        have hc := card_le_card (union_subset (filter_subset (fun A => A ⊆ E) P₁₀)
          (filter_subset (fun A => A ⊆ E') P₁₀))
        rw [card_union_of_disjoint hdisj, eX1, eX2, ht.card_P10 hF hR] at hc; exact hc
      have h1 : ((F₁₀).filter (fun A => A ⊆ E')).card *
          ((F₀₁).filter (fun A => A ⊆ E')).card ≤ (R - (R₁₀).card) * R :=
        Nat.mul_le_mul (by omega) hvCR
      have h2 : (R - (R₁₀).card) * R + (R₁₀).card * R = R * R := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have h4 : (R₁₀).card + (R₀₁).card ≤ 8 := by omega
      have h3 : 2 * ((R₁₀).card * (R₀₁).card) ≤ 14 * (R₁₀).card := by
        nlinarith only [huB1, h4]
      have hsubR : 14 - R + R = 14 := by omega
      nlinarith only [h1, h2, h3, h4, hsubR]
    · have hY : (R₀₁).card + ((F₀₁).filter (fun A => A ⊆ E')).card ≤ R := by
        have hc := card_le_card (union_subset (filter_subset (fun A => A ⊆ E) P₀₁)
          (filter_subset (fun A => A ⊆ E') P₀₁))
        rw [card_union_of_disjoint hdisj, eY1, eY2, ht.card_P01 hF hR] at hc; exact hc
      have h1 : ((F₁₀).filter (fun A => A ⊆ E')).card *
          ((F₀₁).filter (fun A => A ⊆ E')).card ≤ R * (R - (R₀₁).card) :=
        Nat.mul_le_mul huCR (by omega)
      have h2 : R * (R - (R₀₁).card) + R * (R₀₁).card = R * R := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have h4 : (R₁₀).card + (R₀₁).card ≤ 8 := by omega
      have h3 : 2 * ((R₁₀).card * (R₀₁).card) ≤ 14 * (R₀₁).card := by
        nlinarith only [hvB1, h4]
      have hsubR : 14 - R + R = 14 := by omega
      nlinarith only [h1, h2, h3, h4, hsubR]
  have hV := hF.cell00_triple_weight_four (x := x) (y := y) htri (by rw [ht.c00]; omega)
  rw [ht.c00] at hV
  have hm := Nat.mul_le_mul_left R (show 148 ≤ 3 * ∑ z ∈ ground F, freq F₀₀ z by omega)
  have hRdef : R = 10 + k := rfl
  rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl
  · have hR13 : R = 13 := by omega
    have h14R : 14 - R = 1 := by omega
    nlinarith only [hm, hW, h2PB_PC, hR13, h14R]
  · have hR14 : R = 14 := by omega
    have h14R : 14 - R = 0 := by omega
    nlinarith only [hm, hW, h2PB_PC, hR14, h14R]

theorem incomparable_one_attached_le_twelve (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h12 : (ground F).card = 12)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hatt : ¬ AtomicBlock F E) (hat' : AtomicBlock F E')
    (hqle : projQ (11 + k) ((F₁₀).filter (fun A => A ⊆ E')).card ≤
      projQ (11 + k) ((F₀₁).filter (fun A => A ⊆ E')).card) : False := by
  obtain ⟨X₁, hX₁, Y₁, hY₁, hrealE, X₂, hX₂, Y₂, hY₂, hrealE', hlarge, hlarge'⟩ :=
    ht.realized_both_twelve hF hk3 hk4 h12
  have hb4 : (ground F \ E).card ≤ 4 := by
    by_contra h5
    exact ht.incomparable_attached_five_absurd_twelve hF hk3 hk4 h12 hinc hatt (by omega)
  have hc4 : 4 ≤ (ground F \ E').card := by
    by_contra hlt
    exact ht.incomparable_attached_three_absurd_twelve hF hk3 hk4 h12 htri hinc hatt (by omega)
  have hsB := ht.sides_of_attached_incomparable hF hinc hlarge hatt
  set R := 10 + k
  set r := 11 + k
  have hR : R + 2 = (ground F).card + k := by omega
  have hPB : 4 * ((R₁₀).card * (R₀₁).card) ≤ (12 - (ground F \ E).card) ^ 2 := by
    have h1 : 4 * ((R₁₀).card * (R₀₁).card) ≤ ((R₁₀).card + (R₀₁).card) ^ 2 := by
      nlinarith [sq_nonneg (((R₁₀).card : ℤ) - (R₀₁).card)]
    exact h1.trans (Nat.pow_le_pow_left (by omega) 2)
  have hW := ht.incomparable_weight_le hF hinc hlarge hlarge' hX₁ hY₁ hrealE hX₂ hY₂ hrealE' hR
  have hWC_raw := ht.swap.wout_incomparable_tight hF ⟨hinc.2, hinc.1⟩ hlarge' hlarge
    hX₂ hY₂ hrealE' hX₁ hY₁ hrealE hR
  have hE'E : (E' \ E).card ≤ (ground F \ E).card :=
    card_le_card (sdiff_subset_sdiff ht.swap.E_subset (subset_refl E))
  have hWC : R * ∑ z ∈ E', freq F₀₀ z +
      2 * ((R₁₀).card * (R₀₁).card +
        ((F₁₀).filter (fun A => A ⊆ E')).card * ((F₀₁).filter (fun A => A ⊆ E')).card) ≤
      (ground F \ E).card * ((R₁₀).card * (R₀₁).card) + R * R * 2 +
        R * (ground F \ E).card := by
    have h1 := Nat.mul_le_mul_right ((R₁₀).card * (R₀₁).card) hE'E
    have h2 := Nat.mul_le_mul_left R hE'E
    nlinarith only [hWC_raw, h1, h2]
  set uC := ((F₁₀).filter (fun A => A ⊆ E')).card
  set vC := ((F₀₁).filter (fun A => A ⊆ E')).card
  set dC := ((F₀₀).filter (fun A => A ⊆ E')).card
  have hV_raw := hF.cell00_triple_weight (x := x) (y := y) htri (by rw [ht.c00]; omega)
  rw [ht.c00] at hV_raw
  have h5 : 5 ≤ (ground F₀₀).card := five_le_card_ground
    (fun D hD => hF.counterexample.three_le_card (mem_filter.1 hD).1) (by rw [ht.c00]; omega)
  have hlow_raw := ht.swap.wout_ge_max_sq_three hF hlarge' hX₂ (hrealE' ▸ subset_union_left)
    (c := projQ r uC + projQ r vC) fun G hG hGE' => by
      have := ht.swap.projQ_le_inter_incomparable hF ⟨hinc.2, hinc.1⟩ hlarge' hG hGE'
      rwa [show (ground F).card + k - 1 = r by omega] at this
  have hc10' := card_filter_add_card_filter_not (s := F₁₀) (fun A => A ⊆ E')
  have hc01' := card_filter_add_card_filter_not (s := F₀₁) (fun A => A ⊆ E')
  have hc00' := card_filter_add_card_filter_not (s := F₀₀) (fun A => A ⊆ E')
  have hlow : max ((dC - 1) ^ 2) (3 * dC) + (13 - dC) * (projQ r uC + projQ r vC) ≤
      ∑ z ∈ E', freq F₀₀ z := by
    have e3 : ((F₀₀).filter (fun G => ¬ G ⊆ E')).card = 13 - dC := by have := ht.c00; omega
    rw [e3, mul_comm (projQ r uC + projQ r vC)] at hlow_raw; exact hlow_raw
  have hinc3 := ht.swap.incidence_three_cells hF hinc.1 hat'
  have hh1 : ((ground F \ E') \ E).card ≤ 1 :=
    ht.swap.trace_of_not_subset hF hinc.1 hat' ht.E_mem hinc.2
  have hinc' : ((ground F \ E').card - 1) * (r - uC + (r - vC) + (13 - dC)) ≤
      (ground F \ E').card * (13 + k) + 1 := by
    have := ht.c10; have := ht.c01; have := ht.c00
    have e1 : ((F₁₀).filter (fun G => ¬ G ⊆ E')).card = r - uC := by omega
    have e2 : ((F₀₁).filter (fun G => ¬ G ⊆ E')).card = r - vC := by omega
    have e3 : ((F₀₀).filter (fun G => ¬ G ⊆ E')).card = 13 - dC := by omega
    rw [e1, e2, e3, h12, show 12 + 1 + k = 13 + k by omega] at hinc3; omega
  have hcapU_raw := ht.swap.incidence_two_cells_left hF hinc.1 hat'
  have hcapU : ((ground F \ E').card - 1) * (r - uC + (13 - dC)) ≤
      (ground F \ E').card * r := by
    have := ht.c10; have := ht.c00
    have e1 : ((F₁₀).filter (fun G => ¬ G ⊆ E')).card = r - uC := by omega
    have e3 : ((F₀₀).filter (fun G => ¬ G ⊆ E')).card = 13 - dC := by omega
    rw [e1, e3, show (ground F).card + k - 1 = r by omega] at hcapU_raw; exact hcapU_raw
  -- Atomic trace lower bound on `C = U \ E'`: `W ≥ WC + (c - 1) * (13 - dC)`
  have hWlo : ∑ z ∈ E', freq F₀₀ z + ((ground F \ E').card - 1) * (13 - dC) ≤
      ∑ z ∈ ground F, freq F₀₀ z := by
    rw [← sum_sdiff ht.swap.E_subset, add_comm]
    refine Nat.add_le_add_right ?_ _
    rw [sum_freq_eq_sum_card_inter]
    refine le_trans ?_ (sum_le_sum_of_subset (filter_subset (fun G => ¬ G ⊆ E') F₀₀))
    have htr := card_nsmul_le_sum ((F₀₀).filter (fun G => ¬ G ⊆ E'))
      (fun G => ((ground F \ E') ∩ G).card) ((ground F \ E').card - 1) fun G hG => by
        obtain ⟨hG00, hGE'⟩ := mem_filter.1 hG
        have hm := ht.swap.trace_of_not_subset hF hinc.1 hat' (mem_filter.1 hG00).1 hGE'
        have hs := card_sdiff_add_card_inter (ground F \ E') G
        omega
    have e3 : ((F₀₀).filter (fun G => ¬ G ⊆ E')).card = 13 - dC := by have := ht.c00; omega
    rw [smul_eq_mul, e3, mul_comm] at htr; exact htr
  have hdC_ub := ht.swap.card_D00_le hF
    (ht.swap.heightLE_D00_two hF hlarge' hX₂ (hrealE' ▸ subset_union_left))
  have huC1 : 1 ≤ uC := card_pos.2 ⟨X₂, mem_filter.2 ⟨hX₂, hrealE' ▸ subset_union_left⟩⟩
  have hvC1 : 1 ≤ vC := card_pos.2 ⟨Y₂, mem_filter.2 ⟨hY₂, hrealE' ▸ subset_union_right⟩⟩
  have hc11 : (ground F \ E').card ≤ 11 := by
    have := ht.swap.card_E; have := ht.swap.two_le_card_E; omega
  exact TwelveCert.one_attached_twelve_absurd hk3 hk4 hlarge hb4 hc4 hc11 huC1 hvC1
    (by have := ht.c10; omega) (by have := ht.c01; omega) hqle (by omega) hPB (by omega)
    hW hWC hinc' hcapU hlow hWlo

theorem incomparable_one_attached_absurd_twelve (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h12 : (ground F).card = 12)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hatt : ¬ AtomicBlock F E) (hat' : AtomicBlock F E') :
    False := by
  rcases le_total
      (projQ (11 + k) ((F₁₀).filter (fun A => A ⊆ E')).card)
      (projQ (11 + k) ((F₀₁).filter (fun A => A ⊆ E')).card) with hle | hle
  · exact ht.incomparable_one_attached_le_twelve hF hk3 hk4 h12 htri hinc hatt hat' hle
  · refine ht.swap_xy.incomparable_one_attached_le_twelve hF hk3 hk4 h12 htri hinc hatt hat' ?_
    have e1 : F.filter (fun A => y ∈ A ∧ x ∉ A) = F₀₁ := by ext A; simp only [mem_filter]; tauto
    have e2 : F.filter (fun A => y ∉ A ∧ x ∈ A) = F₁₀ := by ext A; simp only [mem_filter]; tauto
    rw [e1, e2]; exact hle

/-! ### Incomparable both-atomic exclusion at `n = 12` -/

theorem incomparable_both_atomic_xdisj_twelve (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h12 : (ground F).card = 12)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hat : AtomicBlock F E) (hat' : AtomicBlock F E')
    (hbc : (ground F \ E).card ≤ (ground F \ E').card)
    (hdisjX : Disjoint ((P₁₀).filter (fun A => A ⊆ E)) ((P₁₀).filter (fun A => A ⊆ E'))) :
    False := by
  obtain ⟨X₁, hX₁, Y₁, hY₁, hrealE, X₂, hX₂, Y₂, hY₂, hrealE', hlarge, hlarge'⟩ :=
    ht.realized_both_twelve hF hk3 hk4 h12
  by_cases hc3 : (ground F \ E').card = 3
  · exact ht.incomparable_three_absurd_twelve hF hk3 hk4 h12 htri hinc (by omega) hc3
  have hc4 : 4 ≤ (ground F \ E').card := by omega
  set R := 10 + k
  set r := 11 + k
  have hR : R + 2 = (ground F).card + k := by omega
  set b := (ground F \ E).card
  set c := (ground F \ E').card
  set h := ((ground F \ E) \ E').card
  have hh1 : h ≤ 1 := ht.trace_of_not_subset hF hinc.2 hat ht.swap.E_mem hinc.1
  have hh_sym : ((ground F \ E') \ E).card = h := by rw [sdiff_sdiff_comm]
  have hS_xy := ht.card_inter_erase_xy
  have hsum_bc : b + c ≤ 10 + h := by omega
  have hS_eq : (((E ∩ E').erase x).erase y).card = 10 + h - b - c := by omega
  set uB := (R₁₀).card
  set vB := (R₀₁).card
  set uC := ((F₁₀).filter (fun A => A ⊆ E')).card
  set vC := ((F₀₁).filter (fun A => A ⊆ E')).card
  set dB := (D₀₀).card
  set dC := ((F₀₀).filter (fun A => A ⊆ E')).card
  have eX1 := LargeCross.filter_P10 (x := x)
    (ht.not_cy_subset_of_large hF hlarge hX₁ (hrealE ▸ subset_union_left))
  have eY1 := LargeCross.filter_P01 (y := y)
    (ht.not_cx_subset_of_large hF hlarge hX₁ (hrealE ▸ subset_union_left))
  have eX2 := LargeCross.filter_P10 (x := x)
    (ht.swap.not_cy_subset_of_large hF hlarge' hX₂ (hrealE' ▸ subset_union_left))
  have eY2 := LargeCross.filter_P01 (y := y)
    (ht.swap.not_cx_subset_of_large hF hlarge' hX₂ (hrealE' ▸ subset_union_left))
  have huB : 1 ≤ uB := card_pos.2 ⟨X₁, mem_filter.2 ⟨hX₁, hrealE ▸ subset_union_left⟩⟩
  have hvB : 1 ≤ vB := card_pos.2 ⟨Y₁, mem_filter.2 ⟨hY₁, hrealE ▸ subset_union_right⟩⟩
  have huC : 1 ≤ uC := card_pos.2 ⟨X₂, mem_filter.2 ⟨hX₂, hrealE' ▸ subset_union_left⟩⟩
  have hvC : 1 ≤ vC := card_pos.2 ⟨Y₂, mem_filter.2 ⟨hY₂, hrealE' ▸ subset_union_right⟩⟩
  have huBR : uB ≤ R := by
    change (R₁₀).card ≤ R; rw [← eX1]
    exact (card_le_card (filter_subset _ _)).trans_eq (ht.card_P10 hF hR)
  have hvBR : vB ≤ R := by
    change (R₀₁).card ≤ R; rw [← eY1]
    exact (card_le_card (filter_subset _ _)).trans_eq (ht.card_P01 hF hR)
  have huCR : uC ≤ R := by
    change ((F₁₀).filter (fun A => A ⊆ E')).card ≤ R; rw [← eX2]
    exact (card_le_card (filter_subset _ _)).trans_eq (ht.card_P10 hF hR)
  have hvCR : vC ≤ R := by
    change ((F₀₁).filter (fun A => A ⊆ E')).card ≤ R; rw [← eY2]
    exact (card_le_card (filter_subset _ _)).trans_eq (ht.card_P01 hF hR)
  have hX : uB + uC ≤ R := by
    have hc := card_le_card (union_subset (filter_subset (fun A => A ⊆ E) P₁₀)
      (filter_subset (fun A => A ⊆ E') P₁₀))
    rw [card_union_of_disjoint hdisjX, eX1, eX2, ht.card_P10 hF hR] at hc; exact hc
  have hPK : uB * vB + uC * vC ≤ R * R := by
    have hpk := ht.packing_incomparable hF hinc hlarge hlarge' hR
    rw [eX1, eY1, eX2, eY2] at hpk; exact hpk
  have hD_hB := ht.heightLE_D00_two hF hlarge hX₁ (hrealE ▸ subset_union_left)
  have hD_hC := ht.swap.heightLE_D00_two hF hlarge' hX₂ (hrealE' ▸ subset_union_left)
  have hdB_ub : dB + b + 1 ≤ 12 := by have := ht.card_D00_le hF hD_hB; omega
  have hdC_ub : dC + c + 1 ≤ 12 := by have := ht.swap.card_D00_le hF hD_hC; omega
  have hV_raw := hF.cell00_triple_weight (x := x) (y := y) htri (by rw [ht.c00]; omega)
  rw [ht.c00] at hV_raw
  have h5 : 5 ≤ (ground F₀₀).card := five_le_card_ground
    (fun D hD => hF.counterexample.three_le_card (mem_filter.1 hD).1) (by rw [ht.c00]; omega)
  have hW := ht.incomparable_weight_le hF hinc hlarge hlarge' hX₁ hY₁ hrealE hX₂ hY₂ hrealE' hR
  have hEE' : (E \ E').card = c - h := by have := ht.card_sdiff_extra_add; omega
  have hE'E : (E' \ E).card = b - h := by have := ht.swap.card_sdiff_extra_add; omega
  have hWB := ht.wout_incomparable_tight hF hinc hlarge hlarge' hX₁ hY₁ hrealE hX₂ hY₂ hrealE' hR
  rw [hEE'] at hWB
  have hWC := ht.swap.wout_incomparable_tight hF ⟨hinc.2, hinc.1⟩ hlarge' hlarge
    hX₂ hY₂ hrealE' hX₁ hY₁ hrealE hR
  rw [hE'E] at hWC
  have hc10 := card_filter_add_card_filter_not (s := F₁₀) (fun A => A ⊆ E)
  have hc01 := card_filter_add_card_filter_not (s := F₀₁) (fun A => A ⊆ E)
  have hc00 := card_filter_add_card_filter_not (s := F₀₀) (fun A => A ⊆ E)
  have hc10' := card_filter_add_card_filter_not (s := F₁₀) (fun A => A ⊆ E')
  have hc01' := card_filter_add_card_filter_not (s := F₀₁) (fun A => A ⊆ E')
  have hc00' := card_filter_add_card_filter_not (s := F₀₀) (fun A => A ⊆ E')
  have h3B : (b - 1) * (r - uB + (r - vB) + (13 - dB)) ≤ b * (13 + k) + 1 := by
    have hraw := ht.incidence_three_cells hF hinc.2 hat
    have := ht.c10; have := ht.c01; have := ht.c00
    have e1 : ((F₁₀).filter (fun G => ¬ G ⊆ E)).card = r - uB := by omega
    have e2 : ((F₀₁).filter (fun G => ¬ G ⊆ E)).card = r - vB := by omega
    have e3 : ((F₀₀).filter (fun G => ¬ G ⊆ E)).card = 13 - dB := by omega
    rw [e1, e2, e3, h12, show 12 + 1 + k = 13 + k by omega] at hraw
    change (b - 1) * (r - uB + (r - vB) + (13 - dB)) ≤ b * (13 + k) + h at hraw; omega
  have h3C : (c - 1) * (r - uC + (r - vC) + (13 - dC)) ≤ c * (13 + k) + 1 := by
    have hraw := ht.swap.incidence_three_cells hF hinc.1 hat'
    have := ht.c10; have := ht.c01; have := ht.c00
    have e1 : ((F₁₀).filter (fun G => ¬ G ⊆ E')).card = r - uC := by omega
    have e2 : ((F₀₁).filter (fun G => ¬ G ⊆ E')).card = r - vC := by omega
    have e3 : ((F₀₀).filter (fun G => ¬ G ⊆ E')).card = 13 - dC := by omega
    rw [e1, e2, e3, hh_sym, h12, show 12 + 1 + k = 13 + k by omega] at hraw
    change (c - 1) * (r - uC + (r - vC) + (13 - dC)) ≤ c * (13 + k) + h at hraw; omega
  have h2Bu : (b - 1) * (r - uB + (13 - dB)) ≤ b * r := by
    have hraw := ht.incidence_two_cells_left hF hinc.2 hat
    have := ht.c10; have := ht.c00
    have e1 : ((F₁₀).filter (fun G => ¬ G ⊆ E)).card = r - uB := by omega
    have e3 : ((F₀₀).filter (fun G => ¬ G ⊆ E)).card = 13 - dB := by omega
    rw [e1, e3, show (ground F).card + k - 1 = r by omega] at hraw; exact hraw
  have h2Bv : (b - 1) * (r - vB + (13 - dB)) ≤ b * r := by
    have hraw := ht.incidence_two_cells_right hF hinc.2 hat
    have := ht.c01; have := ht.c00
    have e2 : ((F₀₁).filter (fun G => ¬ G ⊆ E)).card = r - vB := by omega
    have e3 : ((F₀₀).filter (fun G => ¬ G ⊆ E)).card = 13 - dB := by omega
    rw [e2, e3, show (ground F).card + k - 1 = r by omega] at hraw; exact hraw
  have h2Cu : (c - 1) * (r - uC + (13 - dC)) ≤ c * r := by
    have hraw := ht.swap.incidence_two_cells_left hF hinc.1 hat'
    have := ht.c10; have := ht.c00
    have e1 : ((F₁₀).filter (fun G => ¬ G ⊆ E')).card = r - uC := by omega
    have e3 : ((F₀₀).filter (fun G => ¬ G ⊆ E')).card = 13 - dC := by omega
    rw [e1, e3, show (ground F).card + k - 1 = r by omega] at hraw; exact hraw
  have h2Cv : (c - 1) * (r - vC + (13 - dC)) ≤ c * r := by
    have hraw := ht.swap.incidence_two_cells_right hF hinc.1 hat'
    have := ht.c01; have := ht.c00
    have e2 : ((F₀₁).filter (fun G => ¬ G ⊆ E')).card = r - vC := by omega
    have e3 : ((F₀₀).filter (fun G => ¬ G ⊆ E')).card = 13 - dC := by omega
    rw [e2, e3, show (ground F).card + k - 1 = r by omega] at hraw; exact hraw
  have hlowB := ht.wout_ge_both_active hF hinc hlarge hX₁ (hrealE ▸ subset_union_left) hat'
    (qB := projQ r uB + projQ r vB) fun G hG hGE => by
      have := ht.projQ_le_inter_incomparable hF hinc hlarge hG hGE
      rwa [show (ground F).card + k - 1 = r by omega] at this
  dsimp only at hlowB; rw [ht.c00, h12] at hlowB
  have hlowC := ht.swap.wout_ge_both_active hF ⟨hinc.2, hinc.1⟩ hlarge' hX₂
    (hrealE' ▸ subset_union_left) hat (qB := projQ r uC + projQ r vC) fun G hG hGE' => by
      have := ht.swap.projQ_le_inter_incomparable hF ⟨hinc.2, hinc.1⟩ hlarge' hG hGE'
      rwa [show (ground F).card + k - 1 = r by omega] at this
  dsimp only at hlowC; rw [ht.c00, h12, hh_sym, Nat.sub_right_comm 13 dC dB] at hlowC
  have hshB := ht.shared_y_bound hF hinc hlarge hlarge' hX₁ hY₁ hrealE hX₂ hY₂ hrealE' hR
  rw [hS_eq] at hshB
  have hshC := ht.swap.shared_y_bound hF ⟨hinc.2, hinc.1⟩ hlarge' hlarge
    hX₂ hY₂ hrealE' hX₁ hY₁ hrealE hR
  rw [inter_comm E' E, hS_eq] at hshC
  -- Disjoint `D₀₀(E)` and `D₀₀(E')` whenever `dB ≥ sRem + 3` or `dC ≥ sRem + 3`
  have hdisjD : (10 + h - b - c + 3 ≤ dB ∨ 10 + h - b - c + 3 ≤ dC) →
      max ((dB - 1) ^ 2) (3 * dB) + max ((dC - 1) ^ 2) (3 * dC) + 3 * (13 - dB - dC) ≤
        ∑ z ∈ ground F, freq F₀₀ z := fun hor => by
    set D₂ := (F₀₀).filter (fun A => A ⊆ E')
    have hdisj : Disjoint D₀₀ D₂ := disjoint_left.2 fun G hGB hGC => by
      have hGsub : G ⊆ ((E ∩ E').erase x).erase y := fun z hz => by
        obtain ⟨hG00, hGE⟩ := mem_filter.1 hGB
        obtain ⟨-, hxG, hyG⟩ := mem_filter.1 hG00
        exact mem_erase.2 ⟨fun e => hyG (e ▸ hz), mem_erase.2 ⟨fun e => hxG (e ▸ hz),
          mem_inter.2 ⟨hGE hz, (mem_filter.1 hGC).2 hz⟩⟩⟩
      have hGle : G.card ≤ 10 + h - b - c := (card_le_card hGsub).trans_eq hS_eq
      rcases hor with hbig | hbig
      · have := card_sub_two_le_of_heightLE_two (LargeCross.unionClosed_D00 hF) hD_hB hGB
        omega
      · have := card_sub_two_le_of_heightLE_two (LargeCross.unionClosed_D00 hF) hD_hC hGC
        omega
    rw [← sum_card_eq_sum_freq fun D hD => subset_ground (mem_filter.1 hD).1]
    have hUsub : D₀₀ ∪ D₂ ⊆ F₀₀ := union_subset (filter_subset _ _) (filter_subset _ _)
    rw [← union_sdiff_of_subset hUsub, sum_union disjoint_sdiff, sum_union hdisj]
    have hBge : max ((dB - 1) ^ 2) (3 * dB) ≤ ∑ G ∈ D₀₀, G.card := max_le
      (sq_le_sum_card_of_heightLE_two (LargeCross.unionClosed_D00 hF) hD_hB)
      (by
        have := card_nsmul_le_sum D₀₀ (fun G => G.card) 3 fun G hG =>
          hF.counterexample.three_le_card (mem_filter.1 (mem_filter.1 hG).1).1
        simpa [smul_eq_mul, mul_comm] using this)
    have hCge : max ((dC - 1) ^ 2) (3 * dC) ≤ ∑ G ∈ D₂, G.card := max_le
      (sq_le_sum_card_of_heightLE_two (LargeCross.unionClosed_D00 hF) hD_hC)
      (by
        have := card_nsmul_le_sum D₂ (fun G => G.card) 3 fun G hG =>
          hF.counterexample.three_le_card (mem_filter.1 (mem_filter.1 hG).1).1
        simpa [smul_eq_mul, mul_comm] using this)
    have hRge : 3 * (13 - dB - dC) ≤ ∑ G ∈ F₀₀ \ (D₀₀ ∪ D₂), G.card := by
      have h1 := card_nsmul_le_sum (F₀₀ \ (D₀₀ ∪ D₂)) (fun G => G.card) 3 fun G hG =>
        hF.counterexample.three_le_card (mem_filter.1 (mem_sdiff.1 hG).1).1
      have hcard : (F₀₀ \ (D₀₀ ∪ D₂)).card = 13 - dB - dC := by
        have h2 := card_sdiff_add_card_eq_card hUsub
        rw [card_union_of_disjoint hdisj, ht.c00, h12] at h2
        change (F₀₀ \ (D₀₀ ∪ D₂)).card + (dB + dC) = 12 + 1 at h2; omega
      rw [smul_eq_mul, hcard, mul_comm] at h1; exact h1
    omega
  exact TwelveCert.both_atomic_twelve_absurd hk3 hk4 hlarge hc4 hbc hh1 hsum_bc
    huB hvB huC hvC huBR hvBR huCR hvCR hX hPK hdB_ub hdC_ub (by omega)
    hW hWB (by
      change (10 + k) * _ + 2 * (uC * vC + uB * vB) ≤
        (b - h) * (uB * vB) + (10 + k) * (10 + k) * 2 + (10 + k) * (b - h) at hWC
      rw [add_comm (uB * vB) (uC * vC)]; exact hWC)
    h3B h3C h2Bu h2Bv h2Cu h2Cv hlowB hlowC hshB hshC hdisjD

theorem incomparable_both_atomic_absurd_twelve (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h12 : (ground F).card = 12)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hat : AtomicBlock F E) (hat' : AtomicBlock F E') :
    False := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hlarge, hlarge'⟩ :=
    ht.realized_both_twelve hF hk3 hk4 h12
  rcases ht.sides_disjoint_incomparable hF hinc hlarge hlarge' with hdisjX | hdisjY
  · rcases le_total (ground F \ E).card (ground F \ E').card with hbc | hcb
    · exact ht.incomparable_both_atomic_xdisj_twelve hF hk3 hk4 h12 htri hinc hat hat' hbc hdisjX
    · exact ht.swap.incomparable_both_atomic_xdisj_twelve hF hk3 hk4 h12 htri ⟨hinc.2, hinc.1⟩
        hat' hat hcb hdisjX.symm
  · have hdisjX' : Disjoint
        (((F.filter (fun A => y ∈ A ∧ x ∉ A)).erase (avoidTop F x)).filter (fun A => A ⊆ E))
        (((F.filter (fun A => y ∈ A ∧ x ∉ A)).erase (avoidTop F x)).filter (fun A => A ⊆ E')) := by
      have e : F.filter (fun A => y ∈ A ∧ x ∉ A) = F₀₁ := by ext A; simp only [mem_filter]; tauto
      rw [e]; exact hdisjY
    rcases le_total (ground F \ E).card (ground F \ E').card with hbc | hcb
    · exact ht.swap_xy.incomparable_both_atomic_xdisj_twelve hF hk3 hk4 h12 htri hinc hat hat'
        hbc hdisjX'
    · exact ht.swap_xy.swap.incomparable_both_atomic_xdisj_twelve hF hk3 hk4 h12 htri
        ⟨hinc.2, hinc.1⟩ hat' hat hcb hdisjX'.symm

/-! ### Complete exclusion of `n = 12` height-six bands 5 and 6 -/

theorem absurd_twelve (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h12 : (ground F).card = 12)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2) : False := by
  have hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E' :=
    ⟨fun h => ht.nested_absurd_twelve hF hk3 hk4 h12 htri (Or.inl h),
      fun h => ht.nested_absurd_twelve hF hk3 hk4 h12 htri (Or.inr h)⟩
  have hat_or : AtomicBlock F E ∨ AtomicBlock F E' := by
    by_contra hno; push Not at hno
    exact ht.incomparable_both_attached_absurd_twelve hF hk3 hk4 h12 htri hinc hno.1 hno.2
  have hattE : AtomicBlock F E := by
    by_contra hatt
    exact ht.incomparable_one_attached_absurd_twelve hF hk3 hk4 h12 htri hinc hatt
      (hat_or.resolve_left hatt)
  have hattE' : AtomicBlock F E' := by
    by_contra hatt'
    exact ht.swap.incomparable_one_attached_absurd_twelve hF hk3 hk4 h12 htri ⟨hinc.2, hinc.1⟩
      hatt' hattE
  exact ht.incomparable_both_atomic_absurd_twelve hF hk3 hk4 h12 htri hinc hattE hattE'

end TwoZero

theorem CriticalPair.absurd_twelve {x y : α} {k : ℕ} (hc : CriticalPair F x y k)
    (hF : IsMinimum 6 F) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h12 : (ground F).card = 12)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2) : False := by
  obtain ⟨E, E', ht⟩ := hc.exists_twoZero_twelve hF hk3 hk4 h12 htri
  exact ht.absurd_twelve hF hk3 hk4 h12 htri

/-- **The headline for `n = 12` (unconditional given sparse triples).** -/
theorem headline_of_twelve_of_triples {F : Finset (Finset ℕ)} (hF : IsMinimum 6 F)
    (h12 : (ground F).card = 12)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2) :
    4 * (ground F).card + 10 ≤ F.card := by
  have heven := hF.even_card
  have hfloor : 4 * (ground F).card + 2 ≤ F.card := by
    by_contra hlt
    have hsmall : F.card ≤ 4 * (ground F).card := by omega
    obtain ⟨x, y, hp⟩ := hF.exists_floorPair hsmall
    obtain ⟨-, h00, hcard⟩ := hF.floor_cells hp
    have hW := hF.floor_weight hp
    have hcl := hF.unionClosed_cell00 (x := x) (y := y)
    have hne : (F.filter (fun A => x ∉ A ∧ y ∉ A)).Nonempty := by rw [← Finset.card_pos]; omega
    have h3 : ∀ D ∈ F.filter (fun A => x ∉ A ∧ y ∉ A), 3 ≤ D.card := fun D hD =>
      hF.counterexample.three_le_card (Finset.mem_filter.1 hD).1
    have hle := card_le_six_of_low_weight hcl hne h3 (by omega)
    omega
  have h2 : F.card ≠ 4 * (ground F).card + 2 := hF.card_ne_four_mul_add_two (by omega)
  have h4 : F.card ≠ 4 * (ground F).card + 4 := hF.card_ne_four_mul_add_four (by omega)
  have h6 : F.card ≠ 4 * (ground F).card + 6 := fun hcard => by
    obtain ⟨x, y, hp, h1, -, h3, -, -⟩ := hF.exists_bandPair (k := 3) (by omega)
    exact (⟨hp, h1, h3⟩ : CriticalPair F x y 3).absurd_twelve hF le_rfl (by norm_num) h12 htri
  have h8 : F.card ≠ 4 * (ground F).card + 8 := fun hcard => by
    obtain ⟨x, y, hp, h1, -, h3, -, -⟩ := hF.exists_bandPair (k := 4) (by omega)
    exact (⟨hp, h1, h3⟩ : CriticalPair F x y 4).absurd_twelve hF (by norm_num) le_rfl h12 htri
  omega

end FranklHeightSix
