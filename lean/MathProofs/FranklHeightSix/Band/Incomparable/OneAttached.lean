import MathProofs.FranklHeightSix.Band.Incomparable.OneAttachedScalar
import MathProofs.FranklHeightSix.Band.TwoZero.Symmetry

/-!
# Complete exclusion of incomparable one-attached pairs (`n ≥ 13`)

Every incomparable `TwoZero` pair in bands `k = 3, 4` on `n ≥ 13` points (with at most two
three-element members through each point) in which one complement is attached and the other is
atomic is impossible (`TwoZero.incomparable_one_attached_absurd`). This completely replaces the
dossier's finite one-attached censuses (`s4/one_attached.cpp`, `s5/one_attached.cpp`) with a
purely analytic proof.
-/

namespace FranklHeightSix

open Finset

open scoped PairCells

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}

namespace TwoZero

variable {x y : α} {E E' : Finset α} {k : ℕ}

/-- Helper with `projQ r u_C ≤ projQ r v_C`. -/
theorem incomparable_one_attached_le (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h13 : 13 ≤ (ground F).card)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hatt : ¬ AtomicBlock F E) (hat' : AtomicBlock F E')
    (hqle : projQ ((ground F).card + k - 1) ((F₁₀).filter (fun A => A ⊆ E')).card ≤
      projQ ((ground F).card + k - 1) ((F₀₁).filter (fun A => A ⊆ E')).card) : False := by
  obtain ⟨X₁, hX₁, Y₁, hY₁, hrealE, X₂, hX₂, Y₂, hY₂, hrealE', hlarge, hlarge'⟩ :=
    ht.realized_both hF hk3 hk4 h13
  have hb4 : (ground F \ E).card ≤ 4 := by
    by_contra h5
    exact ht.incomparable_attached_five_absurd hF hk3 hk4 h13 hinc hatt (by omega)
  have hc4 : 4 ≤ (ground F \ E').card := by
    by_contra hlt
    exact ht.incomparable_attached_three_absurd hF hk3 hk4 h13 htri hinc hatt (by omega)
  have hsB := ht.sides_of_attached_incomparable hF hinc hlarge hatt
  obtain ⟨R, hR⟩ : ∃ R, R + 2 = (ground F).card + k := ⟨(ground F).card + k - 2, by omega⟩
  have hPB : 4 * ((R₁₀).card * (R₀₁).card) ≤ ((ground F).card - (ground F \ E).card) ^ 2 := by
    have h1 : 4 * ((R₁₀).card * (R₀₁).card) ≤ ((R₁₀).card + (R₀₁).card) ^ 2 := by
      nlinarith [sq_nonneg (((R₁₀).card : ℤ) - (R₀₁).card)]
    exact h1.trans (Nat.pow_le_pow_left (by omega) 2)
  -- Exact `W_out(C)` ceiling keeping `2(PB + PC)` on the left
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
    nlinarith [hWC_raw, h1, h2]
  -- Projection-quota lower bound on `W_out(C)`
  set r := (ground F).card + k - 1
  set uC := ((F₁₀).filter (fun A => A ⊆ E')).card
  set vC := ((F₀₁).filter (fun A => A ⊆ E')).card
  set dC := ((F₀₀).filter (fun A => A ⊆ E')).card
  set q₁ := projQ r uC
  set q₂ := projQ r vC
  have hlow_raw := ht.swap.wout_ge_max_sq_three hF hlarge' hX₂ (hrealE' ▸ subset_union_left)
    (c := q₁ + q₂) fun G hG hGE' =>
      ht.swap.projQ_le_inter_incomparable hF ⟨hinc.2, hinc.1⟩ hlarge' hG hGE'
  have hc10' := card_filter_add_card_filter_not (s := F₁₀) (fun A => A ⊆ E')
  have hc01' := card_filter_add_card_filter_not (s := F₀₁) (fun A => A ⊆ E')
  have hc00' := card_filter_add_card_filter_not (s := F₀₀) (fun A => A ⊆ E')
  have hlow : max ((dC - 1) ^ 2) (3 * dC) + ((ground F).card + 1 - dC) * (q₁ + q₂) ≤
      ∑ z ∈ E', freq F₀₀ z := by
    have h1 : ((F₀₀).filter (fun G => ¬ G ⊆ E')).card = (ground F).card + 1 - dC := by
      have := ht.c00; omega
    rw [h1, mul_comm (q₁ + q₂)] at hlow_raw
    exact hlow_raw
  by_cases hq3 : 3 ≤ q₁ + q₂
  · have h3D : 3 * ((ground F).card + 1) ≤ ∑ z ∈ E', freq F₀₀ z := by
      have h3d : 3 * dC + ((ground F).card + 1 - dC) * (q₁ + q₂) ≤ ∑ z ∈ E', freq F₀₀ z :=
        (Nat.add_le_add_right (le_max_right _ _) _).trans hlow
      have hmul : ((ground F).card + 1 - dC) * 3 ≤ ((ground F).card + 1 - dC) * (q₁ + q₂) :=
        Nat.mul_le_mul_left _ hq3
      have := ht.c00; omega
    exact one_attached_g3_arith h13 hk3 hk4 hR hlarge hb4 hPB hWC h3D
  · have hq2 : q₁ + q₂ ≤ 2 := by omega
    have hbu := projQ_bounds r uC
    have hbv := projQ_bounds r vC
    by_cases hc5 : 5 ≤ (ground F \ E').card
    · have hinc3 := ht.swap.incidence_three_cells hF hinc.1 hat'
      have hh1 : ((ground F \ E') \ E).card ≤ 1 :=
        ht.swap.trace_of_not_subset hF hinc.1 hat' ht.E_mem hinc.2
      have hinc' : ((ground F \ E').card - 1) *
          (r - uC + (r - vC) + ((ground F).card + 1 - dC)) ≤
          (ground F \ E').card * ((ground F).card + 1 + k) + 1 := by
        have := ht.c10; have := ht.c01; have := ht.c00
        have h1 : ((F₁₀).filter (fun G => ¬ G ⊆ E')).card = r - uC := by omega
        have h2 : ((F₀₁).filter (fun G => ¬ G ⊆ E')).card = r - vC := by omega
        have h3 : ((F₀₀).filter (fun G => ¬ G ⊆ E')).card = (ground F).card + 1 - dC := by omega
        rw [h1, h2, h3] at hinc3; omega
      have hcapU_raw := ht.swap.incidence_two_cells_left hF hinc.1 hat'
      have hcapU : ((ground F \ E').card - 1) * (r - uC + ((ground F).card + 1 - dC)) ≤
          (ground F \ E').card * r := by
        have := ht.c10; have := ht.c00
        have h1 : ((F₁₀).filter (fun G => ¬ G ⊆ E')).card = r - uC := by omega
        have h3 : ((F₀₀).filter (fun G => ¬ G ⊆ E')).card = (ground F).card + 1 - dC := by omega
        rw [h1, h3] at hcapU_raw; exact hcapU_raw
      exact one_attached_c5_arith h13 hk3 hk4 hR (by omega) hlarge hb4 hc5 hPB hWC
        (by have := ht.c10; omega) (by have := ht.c01; omega) (by have := ht.c00; omega)
        hinc' hcapU hlow hqle hq2 ⟨hbu.1, hbu.2.1⟩ ⟨hbv.1, hbv.2.1, hbv.2.2.1⟩
    · have hceq : (ground F \ E').card = 4 := by omega
      have hW := ht.incomparable_weight_le hF hinc hlarge hlarge' hX₁ hY₁ hrealE hX₂ hY₂ hrealE' hR
      rw [hceq] at hW
      have hV := hF.cell00_triple_weight (x := x) (y := y) htri (by rw [ht.c00]; omega)
      rw [ht.c00] at hV
      have h5 : 5 ≤ (ground F₀₀).card := five_le_card_ground
        (fun D hD => hF.counterexample.three_le_card (mem_filter.1 hD).1) (by rw [ht.c00]; omega)
      exact one_attached_c4_arith h13 hk3 hk4 hR (by omega) hlarge hb4 hPB (by omega) hW hWC
        (by have := ht.c00; omega) hlow hqle hq2 ⟨hbu.1, hbu.2.1⟩ ⟨hbv.1, hbv.2.1, hbv.2.2.1⟩

/-- **Complete one-attached exclusion (`n ≥ 13`).** An incomparable `TwoZero` pair in bands
`k = 3, 4` on `n ≥ 13` points (with sparse triples) cannot have one attached and one atomic
complement. -/
theorem incomparable_one_attached_absurd (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h13 : 13 ≤ (ground F).card)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hatt : ¬ AtomicBlock F E) (hat' : AtomicBlock F E') :
    False := by
  rcases le_total
      (projQ ((ground F).card + k - 1) ((F₁₀).filter (fun A => A ⊆ E')).card)
      (projQ ((ground F).card + k - 1) ((F₀₁).filter (fun A => A ⊆ E')).card) with hle | hle
  · exact ht.incomparable_one_attached_le hF hk3 hk4 h13 htri hinc hatt hat' hle
  · refine ht.swap_xy.incomparable_one_attached_le hF hk3 hk4 h13 htri hinc hatt hat' ?_
    have e1 : F.filter (fun A => y ∈ A ∧ x ∉ A) = F₀₁ := by ext A; simp only [mem_filter]; tauto
    have e2 : F.filter (fun A => y ∉ A ∧ x ∈ A) = F₁₀ := by ext A; simp only [mem_filter]; tauto
    rw [e1, e2]
    exact hle

end TwoZero

end FranklHeightSix
