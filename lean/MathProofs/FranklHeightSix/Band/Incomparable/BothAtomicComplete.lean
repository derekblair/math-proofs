import MathProofs.FranklHeightSix.Band.Incomparable.BothAtomicCert
import MathProofs.FranklHeightSix.Band.Incomparable.BothAtomicPairFourScalar

/-!
# Complete exclusion of incomparable both-atomic pairs (`n ≥ 13`)

Every incomparable `TwoZero` pair in bands `k = 3, 4` on `n ≥ 13` points (with at most two
three-element members through each point) in which both complements `B = U \ E` and `C = U \ E'`
are atomic (`AtomicBlock`) is impossible (`TwoZero.incomparable_both_atomic_absurd`).

This completely replaces the dossier's finite both-atomic censuses (`s4/both_atomic.cpp`,
`s5/both_atomic.cpp`), combining:
* `incomparable_three_absurd` for `(b, c) = (3, 3)`;
* `both_atomic_b3_c4_arith` and `both_atomic_b4_c4_arith` for `(b, c) ∈ {(3, 4), (4, 4)}`;
* `both_atomic_b3_c5_arith` (`b - h ≤ 3, c ≥ 5, n ≥ 13`) and `both_atomic_b4_c5_arith`
  (`b - h = 4, c ≥ 5, n ≥ 18`);
* `BothAtomicCert.Witness.absurd_b4_13_17` (`b = 4, h = 0, c ≥ 5, 13 ≤ n ≤ 17`) and
  `BothAtomicCert.Witness.absurd_ge5_13_65` (`b ≥ 5, c ≥ 5, 13 ≤ n ≤ 65`);
* `both_atomic_ge5_large_arith` (`b ≥ 5, c ≥ 5, n ≥ 66`).
-/

namespace FranklHeightSix

open Finset

open scoped PairCells

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}

namespace TwoZero

variable {x y : α} {E E' : Finset α} {k : ℕ}

private theorem sdiff_sdiff_comm (U A B : Finset α) : (U \ A) \ B = (U \ B) \ A := by
  ext z; simp only [mem_sdiff]; tauto

private theorem card_ground_D00_inter_le (_ht : TwoZero F x y E E' k) :
    (ground D₀₀ ∩ E').card ≤ (((E ∩ E').erase x).erase y).card := by
  refine card_le_card fun z hz => ?_
  obtain ⟨hzD, hzE'⟩ := mem_inter.1 hz
  obtain ⟨G, hG, hzG⟩ := mem_ground.1 hzD
  obtain ⟨hG00, hGE⟩ := mem_filter.1 hG
  obtain ⟨-, hxG, hyG⟩ := mem_filter.1 hG00
  exact mem_erase.2 ⟨fun e => hyG (e ▸ hzG),
    mem_erase.2 ⟨fun e => hxG (e ▸ hzG), mem_inter.2 ⟨hGE hzG, hzE'⟩⟩⟩

/-- Both-atomic `b ≥ 5, c ≥ 5, n ≥ 66` exclusion with X-sides disjoint and `dC ≤ dB`. -/
private theorem incomparable_both_atomic_ge5_large_le (ht : TwoZero F x y E E' k)
    (hF : IsMinimum 6 F) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h66 : 66 ≤ (ground F).card)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hat : AtomicBlock F E) (hat' : AtomicBlock F E')
    (hb5 : 5 ≤ (ground F \ E).card) (hc5 : 5 ≤ (ground F \ E').card)
    (hdisjX : Disjoint ((P₁₀).filter (fun A => A ⊆ E)) ((P₁₀).filter (fun A => A ⊆ E')))
    (hdle : ((F₀₀).filter (fun A => A ⊆ E')).card ≤ (D₀₀).card) : False := by
  obtain ⟨X₁, hX₁, Y₁, hY₁, hrealE, X₂, hX₂, Y₂, hY₂, hrealE', hlarge, hlarge'⟩ :=
    ht.realized_both hF hk3 hk4 (by omega)
  obtain ⟨R, hR⟩ : ∃ R, R + 2 = (ground F).card + k := ⟨(ground F).card + k - 2, by omega⟩
  set r := (ground F).card + k - 1
  have eX1 := LargeCross.filter_P10 (x := x)
    (ht.not_cy_subset_of_large hF hlarge hX₁ (hrealE ▸ subset_union_left))
  have eX2 := LargeCross.filter_P10 (x := x)
    (ht.swap.not_cy_subset_of_large hF hlarge' hX₂ (hrealE' ▸ subset_union_left))
  have hX : (R₁₀).card + ((F₁₀).filter (fun A => A ⊆ E')).card ≤ R := by
    have hc := card_le_card (union_subset (filter_subset (fun A => A ⊆ E) P₁₀)
      (filter_subset (fun A => A ⊆ E') P₁₀))
    rw [card_union_of_disjoint hdisjX, eX1, eX2, ht.card_P10 hF hR] at hc
    exact hc
  have hc10 := card_filter_add_card_filter_not (s := F₁₀) (fun A => A ⊆ E)
  have hc00 := card_filter_add_card_filter_not (s := F₀₀) (fun A => A ⊆ E)
  have hc10' := card_filter_add_card_filter_not (s := F₁₀) (fun A => A ⊆ E')
  have hc00' := card_filter_add_card_filter_not (s := F₀₀) (fun A => A ⊆ E')
  have hcapB_raw := ht.incidence_two_cells_left hF hinc.2 hat
  have hcapC_raw := ht.swap.incidence_two_cells_left hF hinc.1 hat'
  have hcapB : ((ground F \ E).card - 1) *
      (r - (R₁₀).card + ((ground F).card + 1 - (D₀₀).card)) ≤
      (ground F \ E).card * r := by
    have := ht.c10; have := ht.c00
    have h1 : ((F₁₀).filter (fun G => ¬ G ⊆ E)).card = r - (R₁₀).card := by omega
    have h2 : ((F₀₀).filter (fun G => ¬ G ⊆ E)).card = (ground F).card + 1 - (D₀₀).card := by omega
    rw [h1, h2] at hcapB_raw; exact hcapB_raw
  have hcapC : ((ground F \ E').card - 1) *
      (r - ((F₁₀).filter (fun A => A ⊆ E')).card +
        ((ground F).card + 1 - ((F₀₀).filter (fun A => A ⊆ E')).card)) ≤
      (ground F \ E').card * r := by
    have := ht.c10; have := ht.c00
    have h1 : ((F₁₀).filter (fun G => ¬ G ⊆ E')).card =
        r - ((F₁₀).filter (fun A => A ⊆ E')).card := by omega
    have h2 : ((F₀₀).filter (fun G => ¬ G ⊆ E')).card =
        (ground F).card + 1 - ((F₀₀).filter (fun A => A ⊆ E')).card := by omega
    rw [h1, h2] at hcapC_raw; exact hcapC_raw
  have hdsum := both_atomic_ge5_dsum_arith hR (by omega) hb5 hc5
    (by have := ht.c10; omega) (by have := ht.c10; omega) hX
    (by have := ht.c00; omega) (by have := ht.c00; omega) hcapB hcapC
  have hne₁ : (D₀₀).Nonempty := by rw [← card_pos]; omega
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
    exact both_atomic_ge5_top_meets_arith h66 hk4 hR hdsum (hsq.trans (hcard_le.trans h2R))
  have hI_ex : ∃ I, I * ((D₀₀).card + ((F₀₀).filter (fun A => A ⊆ E')).card - 3) ≤ 2 * R ∧
      ((D₀₀).card - I) * (((F₀₀).filter (fun A => A ⊆ E')).card - I) ≤ (ground F).card + 1 := by
    by_cases hne₂ : ((F₀₀).filter (fun A => A ⊆ E')).Nonempty
    · obtain ⟨hI, hprod⟩ := ht.joint_top_bound hF hinc hlarge hlarge'
        hX₁ (hrealE ▸ subset_union_left) hX₂ (hrealE' ▸ subset_union_left) hR (by omega)
        hne₁ hne₂ hmeet
      exact ⟨_, hI, hprod⟩
    · refine ⟨0, by simp, ?_⟩
      rw [not_nonempty_iff_eq_empty.1 hne₂, card_empty]; simp
  obtain ⟨I, hI, hprod⟩ := hI_ex
  have hsqB : ((D₀₀).card - 1) ^ 2 ≤ (ground F \ E').card * (R + 1) :=
    (ht.sq_le_wout hF hlarge hX₁ (hrealE ▸ subset_union_left)).trans
      (ht.wout_b_le_mul hF hinc hlarge hlarge' hR (by omega))
  obtain ⟨hO, hjoin⟩ := ht.direct_join_lower hF hinc hlarge hlarge'
    hX₁ (hrealE ▸ subset_union_left) hX₂ (hrealE' ▸ subset_union_left) hR (by omega) hne₁ hmeet
  have hjoin' : (D₀₀).card ≤ r - ((F₁₀).filter (fun A => A ⊆ E')).card + 2 +
      (ground D₀₀ ∩ E').card := by
    have := ht.c10; omega
  exact both_atomic_ge5_large_arith h66 hk3 hk4 hR (by omega) hc5 (by have := ht.c10; omega)
    (by have := ht.c00; omega) (by have := ht.c00; omega) hdle hdsum hI hprod hsqB hO hjoin' hcapC

/-- Both-atomic `(b, c) = (4, 4)` exclusion with X-sides disjoint and `qB ≤ qC`. -/
private theorem incomparable_both_atomic_b4_c4_le (ht : TwoZero F x y E E' k)
    (hF : IsMinimum 6 F) (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h13 : 13 ≤ (ground F).card)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hat : AtomicBlock F E) (hat' : AtomicBlock F E')
    (hb4 : (ground F \ E).card = 4) (hc4 : (ground F \ E').card = 4)
    (hdisjX : Disjoint ((P₁₀).filter (fun A => A ⊆ E)) ((P₁₀).filter (fun A => A ⊆ E')))
    (hqle : projQ ((ground F).card + k - 1) (R₁₀).card +
        projQ ((ground F).card + k - 1) (R₀₁).card ≤
      projQ ((ground F).card + k - 1) ((F₁₀).filter (fun A => A ⊆ E')).card +
        projQ ((ground F).card + k - 1) ((F₀₁).filter (fun A => A ⊆ E')).card) : False := by
  obtain ⟨X₁, hX₁, Y₁, hY₁, hrealE, X₂, hX₂, Y₂, hY₂, hrealE', hlarge, hlarge'⟩ :=
    ht.realized_both hF hk3 hk4 h13
  obtain ⟨R, hR⟩ : ∃ R, R + 2 = (ground F).card + k := ⟨(ground F).card + k - 2, by omega⟩
  set r := (ground F).card + k - 1
  set h := ((ground F \ E) \ E').card
  have hh1 : h ≤ 1 := ht.trace_of_not_subset hF hinc.2 hat ht.swap.E_mem hinc.1
  have hh_sym : ((ground F \ E') \ E).card = h := by rw [sdiff_sdiff_comm]
  have eX1 := LargeCross.filter_P10 (x := x)
    (ht.not_cy_subset_of_large hF hlarge hX₁ (hrealE ▸ subset_union_left))
  have eY1 := LargeCross.filter_P01 (y := y)
    (ht.not_cx_subset_of_large hF hlarge hX₁ (hrealE ▸ subset_union_left))
  have eX2 := LargeCross.filter_P10 (x := x)
    (ht.swap.not_cy_subset_of_large hF hlarge' hX₂ (hrealE' ▸ subset_union_left))
  have eY2 := LargeCross.filter_P01 (y := y)
    (ht.swap.not_cx_subset_of_large hF hlarge' hX₂ (hrealE' ▸ subset_union_left))
  have hX : (R₁₀).card + ((F₁₀).filter (fun A => A ⊆ E')).card ≤ R := by
    have hc := card_le_card (union_subset (filter_subset (fun A => A ⊆ E) P₁₀)
      (filter_subset (fun A => A ⊆ E') P₁₀))
    rw [card_union_of_disjoint hdisjX, eX1, eX2, ht.card_P10 hF hR] at hc
    exact hc
  have huBR : (R₁₀).card ≤ R := by
    rw [← eX1]; exact (card_le_card (filter_subset _ _)).trans_eq (ht.card_P10 hF hR)
  have hvBR : (R₀₁).card ≤ R := by
    rw [← eY1]; exact (card_le_card (filter_subset _ _)).trans_eq (ht.card_P01 hF hR)
  have huCR : ((F₁₀).filter (fun A => A ⊆ E')).card ≤ R := by
    rw [← eX2]; exact (card_le_card (filter_subset _ _)).trans_eq (ht.card_P10 hF hR)
  have hvCR : ((F₀₁).filter (fun A => A ⊆ E')).card ≤ R := by
    rw [← eY2]; exact (card_le_card (filter_subset _ _)).trans_eq (ht.card_P01 hF hR)
  -- Vaughan total weight bound
  have hW := ht.incomparable_weight_le hF hinc hlarge hlarge' hX₁ hY₁ hrealE hX₂ hY₂ hrealE' hR
  rw [hb4, hc4] at hW
  have hV_raw := hF.cell00_triple_weight (x := x) (y := y) htri (by rw [ht.c00]; omega)
  rw [ht.c00] at hV_raw
  have h5 : 5 ≤ (ground F₀₀).card := five_le_card_ground
    (fun D hD => hF.counterexample.three_le_card (mem_filter.1 hD).1) (by rw [ht.c00]; omega)
  have hV : R * (12 * (ground F).card + 5) ≤
      6 * ((R₁₀).card * (R₀₁).card +
        ((F₁₀).filter (fun A => A ⊆ E')).card * ((F₀₁).filter (fun A => A ⊆ E')).card) +
      6 * (R * R) + 24 * R := by
    have hV' := Nat.mul_le_mul_left R (show 12 * (ground F).card + 5 ≤
      3 * ∑ z ∈ ground F, freq F₀₀ z by omega)
    linarith only [hV', hW]
  -- Tight `W_out(B)` and `W_out(C)` upper bounds
  have hEE' : (E \ E').card = 4 - h := by have := ht.card_sdiff_extra_add; omega
  have hE'E : (E' \ E).card = 4 - h := by have := ht.swap.card_sdiff_extra_add; omega
  have hWB := ht.wout_incomparable_tight hF hinc hlarge hlarge' hX₁ hY₁ hrealE hX₂ hY₂ hrealE' hR
  rw [hEE'] at hWB
  have hWC := ht.swap.wout_incomparable_tight hF ⟨hinc.2, hinc.1⟩ hlarge' hlarge
    hX₂ hY₂ hrealE' hX₁ hY₁ hrealE hR
  rw [hE'E] at hWC
  -- Three-cell and two-cell incidence bounds
  have hc10 := card_filter_add_card_filter_not (s := F₁₀) (fun A => A ⊆ E)
  have hc01 := card_filter_add_card_filter_not (s := F₀₁) (fun A => A ⊆ E)
  have hc00 := card_filter_add_card_filter_not (s := F₀₀) (fun A => A ⊆ E)
  have hc10' := card_filter_add_card_filter_not (s := F₁₀) (fun A => A ⊆ E')
  have hc01' := card_filter_add_card_filter_not (s := F₀₁) (fun A => A ⊆ E')
  have hc00' := card_filter_add_card_filter_not (s := F₀₀) (fun A => A ⊆ E')
  have h3B : 3 * (r - (R₁₀).card + (r - (R₀₁).card) + ((ground F).card + 1 - (D₀₀).card)) ≤
      4 * ((ground F).card + 1 + k) + 1 := by
    have hraw := ht.incidence_three_cells hF hinc.2 hat
    rw [hb4] at hraw
    have := ht.c10; have := ht.c01; have := ht.c00
    have e1 : ((F₁₀).filter (fun G => ¬ G ⊆ E)).card = r - (R₁₀).card := by omega
    have e2 : ((F₀₁).filter (fun G => ¬ G ⊆ E)).card = r - (R₀₁).card := by omega
    have e3 : ((F₀₀).filter (fun G => ¬ G ⊆ E)).card = (ground F).card + 1 - (D₀₀).card := by omega
    rw [e1, e2, e3] at hraw; omega
  have h3C : 3 * (r - ((F₁₀).filter (fun A => A ⊆ E')).card +
      (r - ((F₀₁).filter (fun A => A ⊆ E')).card) +
      ((ground F).card + 1 - ((F₀₀).filter (fun A => A ⊆ E')).card)) ≤
      4 * ((ground F).card + 1 + k) + 1 := by
    have hraw := ht.swap.incidence_three_cells hF hinc.1 hat'
    rw [hc4] at hraw
    have := ht.c10; have := ht.c01; have := ht.c00
    have e1 : ((F₁₀).filter (fun G => ¬ G ⊆ E')).card =
        r - ((F₁₀).filter (fun A => A ⊆ E')).card := by omega
    have e2 : ((F₀₁).filter (fun G => ¬ G ⊆ E')).card =
        r - ((F₀₁).filter (fun A => A ⊆ E')).card := by omega
    have e3 : ((F₀₀).filter (fun G => ¬ G ⊆ E')).card =
        (ground F).card + 1 - ((F₀₀).filter (fun A => A ⊆ E')).card := by omega
    rw [e1, e2, e3] at hraw; omega
  have h2Bu : 3 * (r - (R₁₀).card + ((ground F).card + 1 - (D₀₀).card)) ≤ 4 * r := by
    have hraw := ht.incidence_two_cells_left hF hinc.2 hat
    rw [hb4] at hraw
    have := ht.c10; have := ht.c00
    have e1 : ((F₁₀).filter (fun G => ¬ G ⊆ E)).card = r - (R₁₀).card := by omega
    have e3 : ((F₀₀).filter (fun G => ¬ G ⊆ E)).card = (ground F).card + 1 - (D₀₀).card := by omega
    rw [e1, e3] at hraw; exact hraw
  have h2Cu : 3 * (r - ((F₁₀).filter (fun A => A ⊆ E')).card +
      ((ground F).card + 1 - ((F₀₀).filter (fun A => A ⊆ E')).card)) ≤ 4 * r := by
    have hraw := ht.swap.incidence_two_cells_left hF hinc.1 hat'
    rw [hc4] at hraw
    have := ht.c10; have := ht.c00
    have e1 : ((F₁₀).filter (fun G => ¬ G ⊆ E')).card =
        r - ((F₁₀).filter (fun A => A ⊆ E')).card := by omega
    have e3 : ((F₀₀).filter (fun G => ¬ G ⊆ E')).card =
        (ground F).card + 1 - ((F₀₀).filter (fun A => A ⊆ E')).card := by omega
    rw [e1, e3] at hraw; exact hraw
  -- Both-active lower bounds
  have hlowB := ht.wout_ge_both_active hF hinc hlarge hX₁ (hrealE ▸ subset_union_left) hat'
    (qB := projQ r (R₁₀).card + projQ r (R₀₁).card) fun G hG hGE =>
      ht.projQ_le_inter_incomparable hF hinc hlarge hG hGE
  dsimp only at hlowB
  rw [ht.c00, hc4] at hlowB
  have hlowC := ht.swap.wout_ge_both_active hF ⟨hinc.2, hinc.1⟩ hlarge' hX₂
    (hrealE' ▸ subset_union_left) hat
    (qB := projQ r ((F₁₀).filter (fun A => A ⊆ E')).card +
      projQ r ((F₀₁).filter (fun A => A ⊆ E')).card) fun G hG hGE' =>
      ht.swap.projQ_le_inter_incomparable hF ⟨hinc.2, hinc.1⟩ hlarge' hG hGE'
  dsimp only at hlowC
  rw [ht.c00, hb4, hh_sym,
    Nat.sub_right_comm ((ground F).card + 1) ((F₀₀).filter (fun A => A ⊆ E')).card (D₀₀).card]
    at hlowC
  -- Shared-`Y` bound
  have hsh := ht.shared_y_bound hF hinc hlarge hlarge' hX₁ hY₁ hrealE hX₂ hY₂ hrealE' hR
  have hS_eq : (((E ∩ E').erase x).erase y).card = (ground F).card - 10 + h := by
    have := ht.card_inter_erase_xy; omega
  rw [hS_eq] at hsh
  have hWB' : R * ∑ z ∈ E, freq F₀₀ z +
      2 * ((R₁₀).card * (R₀₁).card +
        ((F₁₀).filter (fun A => A ⊆ E')).card * ((F₀₁).filter (fun A => A ⊆ E')).card) ≤
      (4 - h) * (((F₁₀).filter (fun A => A ⊆ E')).card * ((F₀₁).filter (fun A => A ⊆ E')).card) +
        2 * (R * R) + (4 - h) * R := by
    rw [mul_comm (R * R) 2, mul_comm R (4 - h)] at hWB; exact hWB
  have hWC' : R * ∑ z ∈ E', freq F₀₀ z +
      2 * ((R₁₀).card * (R₀₁).card +
        ((F₁₀).filter (fun A => A ⊆ E')).card * ((F₀₁).filter (fun A => A ⊆ E')).card) ≤
      (4 - h) * ((R₁₀).card * (R₀₁).card) + 2 * (R * R) + (4 - h) * R := by
    rw [add_comm (((F₁₀).filter (fun A => A ⊆ E')).card * ((F₀₁).filter (fun A => A ⊆ E')).card),
      mul_comm (R * R) 2, mul_comm R (4 - h)] at hWC
    exact hWC
  exact both_atomic_b4_c4_arith h13 hk3 hk4 hR (by omega) hh1 huBR hvBR huCR hvCR hX
    (by have := ht.c00; omega) (by have := ht.c00; omega) hqle hV
    hWB' hWC' h3B h3C h2Bu h2Cu hlowB hlowC
    (projQ_bounds r _) (projQ_bounds r _) (projQ_bounds r _) (projQ_bounds r _)
    (projQ_le_four r _) (projQ_le_four r _) (projQ_le_four r _) (projQ_le_four r _) hsh

/-- Construct a `BothAtomicCert.Witness` from a bounded incomparable both-atomic `TwoZero` pair. -/
private noncomputable def mkCertWitness (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h13 : 13 ≤ (ground F).card) (hn65 : (ground F).card ≤ 65)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hat : AtomicBlock F E) (hat' : AtomicBlock F E')
    (hb4 : 4 ≤ (ground F \ E).card) (hc5 : 5 ≤ (ground F \ E').card)
    (hbc : (ground F \ E).card ≤ (ground F \ E').card)
    (hbh : 4 ≤ (ground F \ E).card - ((ground F \ E) \ E').card)
    (hdisjX : Disjoint ((P₁₀).filter (fun A => A ⊆ E)) ((P₁₀).filter (fun A => A ⊆ E')))
    {X₁ Y₁ : Finset α} (hX₁ : X₁ ∈ F₁₀) (hY₁ : Y₁ ∈ F₀₁) (hrealE : X₁ ∪ Y₁ = E)
    {X₂ Y₂ : Finset α} (hX₂ : X₂ ∈ F₁₀) (hY₂ : Y₂ ∈ F₀₁) (hrealE' : X₂ ∪ Y₂ = E') :
    BothAtomicCert.Witness := by
  have hlarge : 3 ≤ (ground F \ E).card := by omega
  have hlarge' : 3 ≤ (ground F \ E').card := by omega
  set n := (ground F).card
  set R := n + k - 2
  set r := n + k - 1
  have hR : R + 2 = n + k := by omega
  have hr : r + 1 = n + k := by omega
  set b := (ground F \ E).card
  set c := (ground F \ E').card
  set h := ((ground F \ E) \ E').card
  have hh1 : h ≤ 1 := ht.trace_of_not_subset hF hinc.2 hat ht.swap.E_mem hinc.1
  have hh_sym : ((ground F \ E') \ E).card = h := by rw [sdiff_sdiff_comm]
  have hS_xy := ht.card_inter_erase_xy
  have hsum_bc : b + c ≤ n - 2 + h := by omega
  have hS_eq : (((E ∩ E').erase x).erase y).card = n + h - b - c - 2 := by omega
  have hS_eq' : (((E' ∩ E).erase x).erase y).card = n + h - b - c - 2 := by
    rw [inter_comm]; exact hS_eq
  set uB := (R₁₀).card
  set vB := (R₀₁).card
  set uC := ((F₁₀).filter (fun A => A ⊆ E')).card
  set vC := ((F₀₁).filter (fun A => A ⊆ E')).card
  set dB := (D₀₀).card
  set dC := ((F₀₀).filter (fun A => A ⊆ E')).card
  set WB := ∑ z ∈ E, freq F₀₀ z
  set WC := ∑ z ∈ E', freq F₀₀ z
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
    rw [card_union_of_disjoint hdisjX, eX1, eX2, ht.card_P10 hF hR] at hc
    exact hc
  have hSsum : uB + vB + uC + vC ≤ 3 * R := by omega
  have hPK : uB * vB + uC * vC ≤ R * R := by
    have hpk := ht.packing_incomparable hF hinc hlarge hlarge' hR
    rw [eX1, eY1, eX2, eY2] at hpk; exact hpk
  have hc10 := card_filter_add_card_filter_not (s := F₁₀) (fun A => A ⊆ E)
  have hc01 := card_filter_add_card_filter_not (s := F₀₁) (fun A => A ⊆ E)
  have hc00 := card_filter_add_card_filter_not (s := F₀₀) (fun A => A ⊆ E)
  have hc10' := card_filter_add_card_filter_not (s := F₁₀) (fun A => A ⊆ E')
  have hc01' := card_filter_add_card_filter_not (s := F₀₁) (fun A => A ⊆ E')
  have hc00' := card_filter_add_card_filter_not (s := F₀₀) (fun A => A ⊆ E')
  have hdB_D : dB ≤ n + 1 := by have := ht.c00; omega
  have hdC_D : dC ≤ n + 1 := by have := ht.c00; omega
  have hdB_ub : dB ≤ n - b - 1 := by
    have := ht.card_D00_le hF (ht.heightLE_D00_two hF hlarge hX₁ (hrealE ▸ subset_union_left))
    omega
  have hdC_ub : dC ≤ n - c - 1 := by
    have := ht.swap.card_D00_le hF
      (ht.swap.heightLE_D00_two hF hlarge' hX₂ (hrealE' ▸ subset_union_left))
    omega
  have hEE' : (E \ E').card = c - h := by have := ht.card_sdiff_extra_add; omega
  have hE'E : (E' \ E).card = b - h := by have := ht.swap.card_sdiff_extra_add; omega
  have hWB_raw := ht.wout_incomparable_tight hF hinc hlarge hlarge'
    hX₁ hY₁ hrealE hX₂ hY₂ hrealE' hR
  rw [hEE'] at hWB_raw
  have hWC_raw := ht.swap.wout_incomparable_tight hF ⟨hinc.2, hinc.1⟩ hlarge' hlarge
    hX₂ hY₂ hrealE' hX₁ hY₁ hrealE hR
  rw [hE'E] at hWC_raw
  have h3B : (b - 1) * (r - uB + (r - vB) + (n + 1 - dB)) ≤ b * (n + 1 + k) + 1 := by
    have hraw := ht.incidence_three_cells hF hinc.2 hat
    have := ht.c10; have := ht.c01; have := ht.c00
    have e1 : ((F₁₀).filter (fun G => ¬ G ⊆ E)).card = r - uB := by
      change uB + ((F₁₀).filter (fun G => ¬ G ⊆ E)).card = (F₁₀).card at hc10; omega
    have e2 : ((F₀₁).filter (fun G => ¬ G ⊆ E)).card = r - vB := by
      change vB + ((F₀₁).filter (fun G => ¬ G ⊆ E)).card = (F₀₁).card at hc01; omega
    have e3 : ((F₀₀).filter (fun G => ¬ G ⊆ E)).card = n + 1 - dB := by
      change dB + ((F₀₀).filter (fun G => ¬ G ⊆ E)).card = (F₀₀).card at hc00; omega
    rw [e1, e2, e3] at hraw
    change (b - 1) * (r - uB + (r - vB) + (n + 1 - dB)) ≤ b * (n + 1 + k) + h at hraw
    omega
  have h3C : (c - 1) * (r - uC + (r - vC) + (n + 1 - dC)) ≤ c * (n + 1 + k) + 1 := by
    have hraw := ht.swap.incidence_three_cells hF hinc.1 hat'
    have := ht.c10; have := ht.c01; have := ht.c00
    have e1 : ((F₁₀).filter (fun G => ¬ G ⊆ E')).card = r - uC := by omega
    have e2 : ((F₀₁).filter (fun G => ¬ G ⊆ E')).card = r - vC := by omega
    have e3 : ((F₀₀).filter (fun G => ¬ G ⊆ E')).card = n + 1 - dC := by omega
    rw [e1, e2, e3, hh_sym] at hraw
    change (c - 1) * (r - uC + (r - vC) + (n + 1 - dC)) ≤ c * (n + 1 + k) + h at hraw
    omega
  have h2Bu : (b - 1) * (r - uB + (n + 1 - dB)) ≤ b * r := by
    have hraw := ht.incidence_two_cells_left hF hinc.2 hat
    have := ht.c10; have := ht.c00
    have e1 : ((F₁₀).filter (fun G => ¬ G ⊆ E)).card = r - uB := by omega
    have e3 : ((F₀₀).filter (fun G => ¬ G ⊆ E)).card = n + 1 - dB := by omega
    rw [e1, e3] at hraw; exact hraw
  have h2Bv : (b - 1) * (r - vB + (n + 1 - dB)) ≤ b * r := by
    have hraw := ht.incidence_two_cells_right hF hinc.2 hat
    have := ht.c01; have := ht.c00
    have e2 : ((F₀₁).filter (fun G => ¬ G ⊆ E)).card = r - vB := by omega
    have e3 : ((F₀₀).filter (fun G => ¬ G ⊆ E)).card = n + 1 - dB := by omega
    rw [e2, e3] at hraw; exact hraw
  have h2Cu : (c - 1) * (r - uC + (n + 1 - dC)) ≤ c * r := by
    have hraw := ht.swap.incidence_two_cells_left hF hinc.1 hat'
    have := ht.c10; have := ht.c00
    have e1 : ((F₁₀).filter (fun G => ¬ G ⊆ E')).card = r - uC := by omega
    have e3 : ((F₀₀).filter (fun G => ¬ G ⊆ E')).card = n + 1 - dC := by omega
    rw [e1, e3] at hraw; exact hraw
  have h2Cv : (c - 1) * (r - vC + (n + 1 - dC)) ≤ c * r := by
    have hraw := ht.swap.incidence_two_cells_right hF hinc.1 hat'
    have := ht.c01; have := ht.c00
    have e2 : ((F₀₁).filter (fun G => ¬ G ⊆ E')).card = r - vC := by omega
    have e3 : ((F₀₀).filter (fun G => ¬ G ⊆ E')).card = n + 1 - dC := by omega
    rw [e2, e3] at hraw; exact hraw
  have hlowB := ht.wout_ge_both_active hF hinc hlarge hX₁ (hrealE ▸ subset_union_left) hat'
    (qB := projQ r uB + projQ r vB) fun G hG hGE =>
      ht.projQ_le_inter_incomparable hF hinc hlarge hG hGE
  dsimp only at hlowB; rw [ht.c00] at hlowB
  have hlowC := ht.swap.wout_ge_both_active hF ⟨hinc.2, hinc.1⟩ hlarge' hX₂
    (hrealE' ▸ subset_union_left) hat
    (qB := projQ r uC + projQ r vC) fun G hG hGE' =>
      ht.swap.projQ_le_inter_incomparable hF ⟨hinc.2, hinc.1⟩ hlarge' hG hGE'
  dsimp only at hlowC; rw [ht.c00, hh_sym, Nat.sub_right_comm (n + 1) dC dB] at hlowC
  have hshB := ht.shared_y_bound hF hinc hlarge hlarge' hX₁ hY₁ hrealE hX₂ hY₂ hrealE' hR
  rw [hS_eq] at hshB
  have hshC := ht.swap.shared_y_bound hF ⟨hinc.2, hinc.1⟩ hlarge' hlarge
    hX₂ hY₂ hrealE' hX₁ hY₁ hrealE hR
  rw [hS_eq'] at hshC
  have hcase :
      (dB = dC ∧ (dB = 0 ∨ max ((dB - 1) ^ 2) (3 * dB) ≤ 2 * R)) ∨
      (0 < dC ∧ dB ≤ 1 ∧ ∃ oc, oc ≤ n + h - b - c - 2 ∧ (dC - 1) * oc ≤ 2 * R ∧
        dC ≤ r - uB + 2 + oc ∧ (dC - 1) * (projQ r uB + projQ r vB) ≤ 2 * R) ∨
      (0 < dB ∧ dC ≤ 1 ∧ ∃ ob, ob ≤ n + h - b - c - 2 ∧ (dB - 1) * ob ≤ 2 * R ∧
        dB ≤ r - uC + 2 + ob ∧ (dB - 1) * (projQ r uC + projQ r vC) ≤ 2 * R) ∨
      (0 < dB ∧ 0 < dC ∧ ∃ ob oc I,
        ob ≤ n + h - b - c - 2 ∧ oc ≤ n + h - b - c - 2 ∧
        (dB - 1) * ob ≤ 2 * R ∧ (dC - 1) * oc ≤ 2 * R ∧
        I ≤ ob ∧ I ≤ oc ∧ I * (dB + dC - 3) ≤ 2 * R ∧ (dB - I) * (dC - I) ≤ n + 1 ∧
        dB ≤ r - uC + 2 + ob ∧ dC ≤ r - uB + 2 + oc ∧
        (dB - 1) * (projQ r uC + projQ r vC) ≤ 2 * R ∧
        (dC - 1) * (projQ r uB + projQ r vB) ≤ 2 * R) := by
    set D₂ := (F₀₀).filter (fun A => A ⊆ E')
    have hqB_pt : ∀ G ∈ F₀₀, ¬ G ⊆ E → projQ r uB + projQ r vB ≤ (E ∩ G).card :=
      fun G hG hGE => ht.projQ_le_inter_incomparable hF hinc hlarge hG hGE
    have hqC_pt : ∀ G ∈ F₀₀, ¬ G ⊆ E' → projQ r uC + projQ r vC ≤ (E' ∩ G).card :=
      fun G hG hGE' => ht.swap.projQ_le_inter_incomparable hF ⟨hinc.2, hinc.1⟩ hlarge' hG hGE'
    by_cases hsubB : ground D₀₀ ⊆ E'
    · by_cases hsubC : ground D₂ ⊆ E
      · left
        have hEq_set : D₀₀ = D₂ := by
          refine Subset.antisymm (fun G hG => ?_) (fun G hG => ?_)
          · exact mem_filter.2 ⟨(mem_filter.1 hG).1, (subset_ground hG).trans hsubB⟩
          · exact mem_filter.2 ⟨(mem_filter.1 hG).1, (subset_ground hG).trans hsubC⟩
        have hdEq : dB = dC := congrArg card hEq_set
        refine ⟨hdEq, ?_⟩
        by_cases h0 : dB = 0
        · exact Or.inl h0
        · right
          have hsq := sq_le_sum_card_of_heightLE_two (LargeCross.unionClosed_D00 hF)
            (ht.heightLE_D00_two hF hlarge hX₁ (hrealE ▸ subset_union_left))
          have h3 := card_nsmul_le_sum D₀₀ (fun G => G.card) 3 fun G hG =>
            hF.counterexample.three_le_card (mem_filter.1 (mem_filter.1 hG).1).1
          rw [smul_eq_mul, mul_comm] at h3
          have hcard_le : ∑ G ∈ D₀₀, G.card ≤ ∑ z ∈ E ∩ E', freq F₀₀ z := by
            rw [sum_freq_eq_sum_card_inter]
            refine (sum_le_sum fun G hG => ?_).trans (sum_le_sum_of_subset (filter_subset _ _))
            have hGEE' : G ⊆ E ∩ E' :=
              subset_inter (mem_filter.1 hG).2 ((subset_ground hG).trans hsubB)
            rw [inter_eq_right.2 hGEE']
          exact (max_le hsq h3).trans (hcard_le.trans (ht.wout_bc_le hF hinc hlarge hlarge' hR
            (by omega)))
      · right; left
        have hneC : D₂.Nonempty := by
          by_contra hemp
          rw [not_nonempty_iff_eq_empty.1 hemp] at hsubC
          exact hsubC (by simp [ground])
        have hdC0 : 0 < dC := card_pos.2 hneC
        have hdB1 : dB ≤ 1 := by
          have hsub : D₀₀ ⊆ D₂ ∩ D₀₀ := fun G hG =>
            mem_inter.2 ⟨mem_filter.2 ⟨(mem_filter.1 hG).1, (subset_ground hG).trans hsubB⟩, hG⟩
          exact (card_le_card hsub).trans (ht.swap.inter_D00_card_le_one hF hlarge' hX₂
            (hrealE' ▸ subset_union_left) hsubC)
        obtain ⟨hO, hjoin⟩ := ht.swap.direct_join_lower hF ⟨hinc.2, hinc.1⟩ hlarge' hlarge
          hX₂ (hrealE' ▸ subset_union_left) hX₁ (hrealE ▸ subset_union_left) hR (by omega)
          hneC hsubC
        have hoc_s : (ground D₂ ∩ E).card ≤ n + h - b - c - 2 :=
          (ht.swap.card_ground_D00_inter_le).trans_eq hS_eq'
        have hexC := ht.swap.exclusive_avoid_quota_le hF ⟨hinc.2, hinc.1⟩ hlarge' hlarge
          hX₂ (hrealE' ▸ subset_union_left) hR (by omega) hsubC hqB_pt
        have hjoin' : dC ≤ r - uB + 2 + (ground D₂ ∩ E).card := by
          have := ht.c10
          change dC ≤ ((F₁₀).filter (fun A => ¬ A ⊆ E)).card + 2 + (ground D₂ ∩ E).card at hjoin
          change uB + ((F₁₀).filter (fun A => ¬ A ⊆ E)).card = (F₁₀).card at hc10
          omega
        exact ⟨hdC0, hdB1, (ground D₂ ∩ E).card, hoc_s, hO, hjoin', hexC⟩
    · by_cases hsubC : ground D₂ ⊆ E
      · right; right; left
        have hneB : (D₀₀).Nonempty := by
          by_contra hemp
          rw [not_nonempty_iff_eq_empty.1 hemp] at hsubB
          exact hsubB (by simp [ground])
        have hdB0 : 0 < dB := card_pos.2 hneB
        have hdC1 : dC ≤ 1 := by
          have hsub : D₂ ⊆ D₀₀ ∩ D₂ := fun G hG =>
            mem_inter.2 ⟨mem_filter.2 ⟨(mem_filter.1 hG).1, (subset_ground hG).trans hsubC⟩, hG⟩
          exact (card_le_card hsub).trans (ht.inter_D00_card_le_one hF hlarge hX₁
            (hrealE ▸ subset_union_left) hsubB)
        obtain ⟨hO, hjoin⟩ := ht.direct_join_lower hF hinc hlarge hlarge'
          hX₁ (hrealE ▸ subset_union_left) hX₂ (hrealE' ▸ subset_union_left) hR (by omega)
          hneB hsubB
        have hob_s : (ground D₀₀ ∩ E').card ≤ n + h - b - c - 2 :=
          (ht.card_ground_D00_inter_le).trans_eq hS_eq
        have hexB := ht.exclusive_avoid_quota_le hF hinc hlarge hlarge'
          hX₁ (hrealE ▸ subset_union_left) hR (by omega) hsubB hqC_pt
        have hjoin' : dB ≤ r - uC + 2 + (ground D₀₀ ∩ E').card := by have := ht.c10; omega
        exact ⟨hdB0, hdC1, (ground D₀₀ ∩ E').card, hob_s, hO, hjoin', hexB⟩
      · right; right; right
        have hneB : (D₀₀).Nonempty := by
          by_contra hemp
          rw [not_nonempty_iff_eq_empty.1 hemp] at hsubB
          exact hsubB (by simp [ground])
        have hneC : D₂.Nonempty := by
          by_contra hemp
          rw [not_nonempty_iff_eq_empty.1 hemp] at hsubC
          exact hsubC (by simp [ground])
        have hdB0 : 0 < dB := card_pos.2 hneB
        have hdC0 : 0 < dC := card_pos.2 hneC
        obtain ⟨hOB, hjoinB⟩ := ht.direct_join_lower hF hinc hlarge hlarge'
          hX₁ (hrealE ▸ subset_union_left) hX₂ (hrealE' ▸ subset_union_left) hR (by omega)
          hneB hsubB
        obtain ⟨hOC, hjoinC⟩ := ht.swap.direct_join_lower hF ⟨hinc.2, hinc.1⟩ hlarge' hlarge
          hX₂ (hrealE' ▸ subset_union_left) hX₁ (hrealE ▸ subset_union_left) hR (by omega)
          hneC hsubC
        obtain ⟨hI_R, hprod⟩ := ht.joint_top_bound hF hinc hlarge hlarge'
          hX₁ (hrealE ▸ subset_union_left) hX₂ (hrealE' ▸ subset_union_left) hR (by omega)
          hneB hneC hsubB
        have hob_s : (ground D₀₀ ∩ E').card ≤ n + h - b - c - 2 :=
          (ht.card_ground_D00_inter_le).trans_eq hS_eq
        have hoc_s : (ground D₂ ∩ E).card ≤ n + h - b - c - 2 :=
          (ht.swap.card_ground_D00_inter_le).trans_eq hS_eq'
        have hA₁_sub : ground D₀₀ ⊆ E := fun z hz => by
          obtain ⟨G, hG, hzG⟩ := mem_ground.1 hz; exact (mem_filter.1 hG).2 hzG
        have hA₂_sub : ground D₂ ⊆ E' := fun z hz => by
          obtain ⟨G, hG, hzG⟩ := mem_ground.1 hz; exact (mem_filter.1 hG).2 hzG
        have hIob : (ground D₀₀ ∩ ground D₂).card ≤ (ground D₀₀ ∩ E').card :=
          card_le_card (inter_subset_inter (subset_refl _) hA₂_sub)
        have hIoc : (ground D₀₀ ∩ ground D₂).card ≤ (ground D₂ ∩ E).card := by
          rw [inter_comm (ground D₀₀)]
          exact card_le_card (inter_subset_inter (subset_refl _) hA₁_sub)
        have hexB := ht.exclusive_avoid_quota_le hF hinc hlarge hlarge'
          hX₁ (hrealE ▸ subset_union_left) hR (by omega) hsubB hqC_pt
        have hexC := ht.swap.exclusive_avoid_quota_le hF ⟨hinc.2, hinc.1⟩ hlarge' hlarge
          hX₂ (hrealE' ▸ subset_union_left) hR (by omega) hsubC hqB_pt
        have hjoinB' : dB ≤ r - uC + 2 + (ground D₀₀ ∩ E').card := by have := ht.c10; omega
        have hjoinC' : dC ≤ r - uB + 2 + (ground D₂ ∩ E).card := by
          have := ht.c10
          change dC ≤ ((F₁₀).filter (fun A => ¬ A ⊆ E)).card + 2 + (ground D₂ ∩ E).card at hjoinC
          change uB + ((F₁₀).filter (fun A => ¬ A ⊆ E)).card = (F₁₀).card at hc10
          omega
        exact ⟨hdB0, hdC0, (ground D₀₀ ∩ E').card, (ground D₂ ∩ E).card,
          (ground D₀₀ ∩ ground D₂).card, hob_s, hoc_s, hOB, hOC, hIob, hIoc, hI_R, hprod,
          hjoinB', hjoinC', hexB, hexC⟩
  exact
    { n := n, k := k, R := R, r := r, b := b, c := c, h := h,
      uB := uB, vB := vB, uC := uC, vC := vC, dB := dB, dC := dC, WB := WB, WC := WC,
      h13 := h13, hn65 := hn65, hk3 := hk3, hk4 := hk4, hR := hR, hr := hr,
      hb4 := hb4, hc5 := hc5, hbc := hbc, hh1 := hh1, hbh := hbh, hsum_bc := hsum_bc,
      huB := huB, hvB := hvB, huC := huC, hvC := hvC,
      huBR := huBR, hvBR := hvBR, huCR := huCR, hvCR := hvCR,
      hX := hX, hSsum := hSsum, hPK := hPK,
      hdB_D := hdB_D, hdC_D := hdC_D, hdB_ub := hdB_ub, hdC_ub := hdC_ub,
      hWB := by
        rw [mul_comm (R * R) 2, mul_comm R (c - h)] at hWB_raw; exact hWB_raw,
      hWC := by
        rw [add_comm (uC * vC) (uB * vB), mul_comm (R * R) 2, mul_comm R (b - h)] at hWC_raw
        exact hWC_raw,
      h3B := h3B, h3C := h3C, h2Bu := h2Bu, h2Bv := h2Bv, h2Cu := h2Cu, h2Cv := h2Cv,
      hlowB := hlowB, hlowC := hlowC, hshB := hshB, hshC := hshC, hcase := hcase }

/-- Both-atomic exclusion assuming X-sides disjoint and `b ≤ c`. -/
theorem incomparable_both_atomic_xdisj (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h13 : 13 ≤ (ground F).card)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hat : AtomicBlock F E) (hat' : AtomicBlock F E')
    (hbc : (ground F \ E).card ≤ (ground F \ E').card)
    (hdisjX : Disjoint ((P₁₀).filter (fun A => A ⊆ E)) ((P₁₀).filter (fun A => A ⊆ E'))) :
    False := by
  obtain ⟨X₁, hX₁, Y₁, hY₁, hrealE, X₂, hX₂, Y₂, hY₂, hrealE', hlarge, hlarge'⟩ :=
    ht.realized_both hF hk3 hk4 h13
  by_cases hc4_le : (ground F \ E').card ≤ 4
  · rcases (show (ground F \ E).card = 3 ∧ (ground F \ E').card = 3 ∨
        (ground F \ E).card = 3 ∧ (ground F \ E').card = 4 ∨
        (ground F \ E).card = 4 ∧ (ground F \ E').card = 4 by omega) with
        ⟨hb3, hc3⟩ | ⟨hb3, hc4⟩ | ⟨hb4, hc4⟩
    · exact ht.incomparable_three_absurd hF hk3 hk4 h13 htri hinc hb3 hc3
    · -- `(b, c) = (3, 4)`
      obtain ⟨R, hR⟩ : ∃ R, R + 2 = (ground F).card + k := ⟨(ground F).card + k - 2, by omega⟩
      set r := (ground F).card + k - 1
      set h := ((ground F \ E) \ E').card
      have hh1 : h ≤ 1 := ht.trace_of_not_subset hF hinc.2 hat ht.swap.E_mem hinc.1
      have hh_sym : ((ground F \ E') \ E).card = h := by rw [sdiff_sdiff_comm]
      have eX1 := LargeCross.filter_P10 (x := x)
        (ht.not_cy_subset_of_large hF hlarge hX₁ (hrealE ▸ subset_union_left))
      have eY1 := LargeCross.filter_P01 (y := y)
        (ht.not_cx_subset_of_large hF hlarge hX₁ (hrealE ▸ subset_union_left))
      have eX2 := LargeCross.filter_P10 (x := x)
        (ht.swap.not_cy_subset_of_large hF hlarge' hX₂ (hrealE' ▸ subset_union_left))
      have eY2 := LargeCross.filter_P01 (y := y)
        (ht.swap.not_cx_subset_of_large hF hlarge' hX₂ (hrealE' ▸ subset_union_left))
      have huB : 1 ≤ (R₁₀).card := card_pos.2 ⟨X₁, mem_filter.2 ⟨hX₁, hrealE ▸ subset_union_left⟩⟩
      have hvB : 1 ≤ (R₀₁).card := card_pos.2 ⟨Y₁, mem_filter.2 ⟨hY₁, hrealE ▸ subset_union_right⟩⟩
      have huC : 1 ≤ ((F₁₀).filter (fun A => A ⊆ E')).card :=
        card_pos.2 ⟨X₂, mem_filter.2 ⟨hX₂, hrealE' ▸ subset_union_left⟩⟩
      have hvC : 1 ≤ ((F₀₁).filter (fun A => A ⊆ E')).card :=
        card_pos.2 ⟨Y₂, mem_filter.2 ⟨hY₂, hrealE' ▸ subset_union_right⟩⟩
      have huBR : (R₁₀).card ≤ R := by
        rw [← eX1]; exact (card_le_card (filter_subset _ _)).trans_eq (ht.card_P10 hF hR)
      have hvBR : (R₀₁).card ≤ R := by
        rw [← eY1]; exact (card_le_card (filter_subset _ _)).trans_eq (ht.card_P01 hF hR)
      have huCR : ((F₁₀).filter (fun A => A ⊆ E')).card ≤ R := by
        rw [← eX2]; exact (card_le_card (filter_subset _ _)).trans_eq (ht.card_P10 hF hR)
      have hvCR : ((F₀₁).filter (fun A => A ⊆ E')).card ≤ R := by
        rw [← eY2]; exact (card_le_card (filter_subset _ _)).trans_eq (ht.card_P01 hF hR)
      have hX : (R₁₀).card + ((F₁₀).filter (fun A => A ⊆ E')).card ≤ R := by
        have hc := card_le_card (union_subset (filter_subset (fun A => A ⊆ E) P₁₀)
          (filter_subset (fun A => A ⊆ E') P₁₀))
        rw [card_union_of_disjoint hdisjX, eX1, eX2, ht.card_P10 hF hR] at hc
        exact hc
      have hPK : (R₁₀).card * (R₀₁).card +
          ((F₁₀).filter (fun A => A ⊆ E')).card * ((F₀₁).filter (fun A => A ⊆ E')).card ≤
          R * R := by
        have hpk := ht.packing_incomparable hF hinc hlarge hlarge' hR
        rw [eX1, eY1, eX2, eY2] at hpk; exact hpk
      have hW := ht.incomparable_weight_le hF hinc hlarge hlarge' hX₁ hY₁ hrealE hX₂ hY₂ hrealE' hR
      rw [hb3, hc4] at hW
      have hV_raw := hF.cell00_triple_weight (x := x) (y := y) htri (by rw [ht.c00]; omega)
      rw [ht.c00] at hV_raw
      have h5 : 5 ≤ (ground F₀₀).card := five_le_card_ground
        (fun D hD => hF.counterexample.three_le_card (mem_filter.1 hD).1) (by rw [ht.c00]; omega)
      have hV : R * (12 * (ground F).card + 5) ≤
          3 * ((R₁₀).card * (R₀₁).card) +
          6 * (((F₁₀).filter (fun A => A ⊆ E')).card * ((F₀₁).filter (fun A => A ⊆ E')).card) +
          6 * (R * R) + 21 * R := by
        have hV' := Nat.mul_le_mul_left R (show 12 * (ground F).card + 5 ≤
          3 * ∑ z ∈ ground F, freq F₀₀ z by omega)
        linarith only [hV', hW]
      have hEE' : (E \ E').card = 4 - h := by have := ht.card_sdiff_extra_add; omega
      have hE'E : (E' \ E).card = 3 - h := by have := ht.swap.card_sdiff_extra_add; omega
      have hWB := ht.wout_incomparable_tight hF hinc hlarge hlarge'
        hX₁ hY₁ hrealE hX₂ hY₂ hrealE' hR
      rw [hEE'] at hWB
      have hWC := ht.swap.wout_incomparable_tight hF ⟨hinc.2, hinc.1⟩ hlarge' hlarge
        hX₂ hY₂ hrealE' hX₁ hY₁ hrealE hR
      rw [hE'E] at hWC
      have hc10' := card_filter_add_card_filter_not (s := F₁₀) (fun A => A ⊆ E')
      have hc01' := card_filter_add_card_filter_not (s := F₀₁) (fun A => A ⊆ E')
      have hc00' := card_filter_add_card_filter_not (s := F₀₀) (fun A => A ⊆ E')
      have h3C : 3 * (r - ((F₁₀).filter (fun A => A ⊆ E')).card +
          (r - ((F₀₁).filter (fun A => A ⊆ E')).card) +
          ((ground F).card + 1 - ((F₀₀).filter (fun A => A ⊆ E')).card)) ≤
          4 * ((ground F).card + 1 + k) + 1 := by
        have hraw := ht.swap.incidence_three_cells hF hinc.1 hat'
        rw [hc4] at hraw
        have := ht.c10; have := ht.c01; have := ht.c00
        have e1 : ((F₁₀).filter (fun G => ¬ G ⊆ E')).card =
            r - ((F₁₀).filter (fun A => A ⊆ E')).card := by omega
        have e2 : ((F₀₁).filter (fun G => ¬ G ⊆ E')).card =
            r - ((F₀₁).filter (fun A => A ⊆ E')).card := by omega
        have e3 : ((F₀₀).filter (fun G => ¬ G ⊆ E')).card =
            (ground F).card + 1 - ((F₀₀).filter (fun A => A ⊆ E')).card := by omega
        rw [e1, e2, e3] at hraw; omega
      have h2Cu : 3 * (r - ((F₁₀).filter (fun A => A ⊆ E')).card +
          ((ground F).card + 1 - ((F₀₀).filter (fun A => A ⊆ E')).card)) ≤ 4 * r := by
        have hraw := ht.swap.incidence_two_cells_left hF hinc.1 hat'
        rw [hc4] at hraw
        have := ht.c10; have := ht.c00
        have e1 : ((F₁₀).filter (fun G => ¬ G ⊆ E')).card =
            r - ((F₁₀).filter (fun A => A ⊆ E')).card := by omega
        have e3 : ((F₀₀).filter (fun G => ¬ G ⊆ E')).card =
            (ground F).card + 1 - ((F₀₀).filter (fun A => A ⊆ E')).card := by omega
        rw [e1, e3] at hraw; exact hraw
      have hlowC_raw := ht.swap.wout_ge_max_sq_three hF hlarge' hX₂ (hrealE' ▸ subset_union_left)
        (c := projQ r ((F₁₀).filter (fun A => A ⊆ E')).card +
          projQ r ((F₀₁).filter (fun A => A ⊆ E')).card) fun G hG hGE' =>
          ht.swap.projQ_le_inter_incomparable hF ⟨hinc.2, hinc.1⟩ hlarge' hG hGE'
      have hlowC : max ((((F₀₀).filter (fun A => A ⊆ E')).card - 1) ^ 2)
          (3 * ((F₀₀).filter (fun A => A ⊆ E')).card) +
          ((ground F).card + 1 - ((F₀₀).filter (fun A => A ⊆ E')).card) *
            (projQ r ((F₁₀).filter (fun A => A ⊆ E')).card +
              projQ r ((F₀₁).filter (fun A => A ⊆ E')).card) ≤ ∑ z ∈ E', freq F₀₀ z := by
        have e3 : ((F₀₀).filter (fun G => ¬ G ⊆ E')).card =
            (ground F).card + 1 - ((F₀₀).filter (fun A => A ⊆ E')).card := by
          have := ht.c00; omega
        rw [e3, mul_comm (projQ r _ + projQ r _)] at hlowC_raw; exact hlowC_raw
      have hWB_q3 : 4 * r < 5 * (R₀₁).card → 3 * ((ground F).card + 1) ≤ ∑ z ∈ E, freq F₀₀ z := by
        intro hvB3
        have hq3 : 3 ≤ projQ r (R₀₁).card := by
          have hb := projQ_bounds r (R₀₁).card
          have h4 := projQ_le_four r (R₀₁).card
          by_contra hlt
          rcases (show projQ r (R₀₁).card = 0 ∨ projQ r (R₀₁).card = 1 ∨
              projQ r (R₀₁).card = 2 by omega) with h0 | h1 | h2
          · have := hb.1 h0; omega
          · have := (hb.2.1 h1).2; omega
          · have := (hb.2.2.1 h2).2; omega
        have hlowB_raw := ht.wout_ge_max_sq_three hF hlarge hX₁ (hrealE ▸ subset_union_left)
          (c := projQ r (R₁₀).card + projQ r (R₀₁).card) fun G hG hGE =>
            ht.projQ_le_inter_incomparable hF hinc hlarge hG hGE
        have hc00 := card_filter_add_card_filter_not (s := F₀₀) (fun A => A ⊆ E)
        have h1 := (Nat.add_le_add_right (le_max_right _ _) _).trans hlowB_raw
        have h2 := Nat.mul_le_mul_right ((F₀₀).filter (fun G => ¬ G ⊆ E)).card
          (show 3 ≤ projQ r (R₁₀).card + projQ r (R₀₁).card by omega)
        have := ht.c00; omega
      exact both_atomic_b3_c4_arith h13 hk3 hk4 hR (by omega) hh1 huB hvB huC hvC
        huBR hvBR huCR hvCR hX (by have := ht.c00; omega) hV
        (by linarith only [hWB]) (by linarith only [hWC]) hPK h3C h2Cu hlowC
        (projQ_bounds r _) (projQ_bounds r _) (projQ_le_four r _) (projQ_le_four r _) hWB_q3
    · -- `(b, c) = (4, 4)`, WLOG `qB ≤ qC`
      rcases le_total
          (projQ ((ground F).card + k - 1) (R₁₀).card +
            projQ ((ground F).card + k - 1) (R₀₁).card)
          (projQ ((ground F).card + k - 1) ((F₁₀).filter (fun A => A ⊆ E')).card +
            projQ ((ground F).card + k - 1) ((F₀₁).filter (fun A => A ⊆ E')).card) with
          hle | hle
      · exact ht.incomparable_both_atomic_b4_c4_le hF hk3 hk4 h13 htri hinc hat hat'
          hb4 hc4 hdisjX hle
      · exact ht.swap.incomparable_both_atomic_b4_c4_le hF hk3 hk4 h13 htri ⟨hinc.2, hinc.1⟩
          hat' hat hc4 hb4 hdisjX.symm hle
  · -- `5 ≤ c`
    have hc5 : 5 ≤ (ground F \ E').card := by omega
    set h := ((ground F \ E) \ E').card
    have hh1 : h ≤ 1 := ht.trace_of_not_subset hF hinc.2 hat ht.swap.E_mem hinc.1
    have hh_sym : ((ground F \ E') \ E).card = h := by rw [sdiff_sdiff_comm]
    by_cases hbh3 : (ground F \ E).card - h ≤ 3
    · -- Single-sided `b - h ≤ 3, c ≥ 5` for all `n ≥ 13`
      obtain ⟨R, hR⟩ : ∃ R, R + 2 = (ground F).card + k := ⟨(ground F).card + k - 2, by omega⟩
      set r := (ground F).card + k - 1
      have eX1 := LargeCross.filter_P10 (x := x)
        (ht.not_cy_subset_of_large hF hlarge hX₁ (hrealE ▸ subset_union_left))
      have eY1 := LargeCross.filter_P01 (y := y)
        (ht.not_cx_subset_of_large hF hlarge hX₁ (hrealE ▸ subset_union_left))
      have eX2 := LargeCross.filter_P10 (x := x)
        (ht.swap.not_cy_subset_of_large hF hlarge' hX₂ (hrealE' ▸ subset_union_left))
      have eY2 := LargeCross.filter_P01 (y := y)
        (ht.swap.not_cx_subset_of_large hF hlarge' hX₂ (hrealE' ▸ subset_union_left))
      have huC : 1 ≤ ((F₁₀).filter (fun A => A ⊆ E')).card :=
        card_pos.2 ⟨X₂, mem_filter.2 ⟨hX₂, hrealE' ▸ subset_union_left⟩⟩
      have hvBR : (R₀₁).card ≤ R := by
        rw [← eY1]; exact (card_le_card (filter_subset _ _)).trans_eq (ht.card_P01 hF hR)
      have huCR : ((F₁₀).filter (fun A => A ⊆ E')).card ≤ R := by
        rw [← eX2]; exact (card_le_card (filter_subset _ _)).trans_eq (ht.card_P10 hF hR)
      have hvCR : ((F₀₁).filter (fun A => A ⊆ E')).card ≤ R := by
        rw [← eY2]; exact (card_le_card (filter_subset _ _)).trans_eq (ht.card_P01 hF hR)
      have hX : (R₁₀).card + ((F₁₀).filter (fun A => A ⊆ E')).card ≤ R := by
        have hc := card_le_card (union_subset (filter_subset (fun A => A ⊆ E) P₁₀)
          (filter_subset (fun A => A ⊆ E') P₁₀))
        rw [card_union_of_disjoint hdisjX, eX1, eX2, ht.card_P10 hF hR] at hc
        exact hc
      have hPB_uC : (R₁₀).card * (R₀₁).card +
          R * ((F₁₀).filter (fun A => A ⊆ E')).card ≤ R * R := by
        have h1 : (R₁₀).card * (R₀₁).card ≤
            (R - ((F₁₀).filter (fun A => A ⊆ E')).card) * R := Nat.mul_le_mul (by omega) hvBR
        have h2 : (R - ((F₁₀).filter (fun A => A ⊆ E')).card) * R +
            R * ((F₁₀).filter (fun A => A ⊆ E')).card = R * R := by
          rw [mul_comm R _, ← Nat.add_mul, Nat.sub_add_cancel huCR]
        omega
      have hWC := ht.swap.wout_incomparable_tight hF ⟨hinc.2, hinc.1⟩ hlarge' hlarge
        hX₂ hY₂ hrealE' hX₁ hY₁ hrealE hR
      have hE'E3 : (E' \ E).card ≤ 3 := by have := ht.swap.card_sdiff_extra_add; omega
      have hI1 : R * ∑ z ∈ E', freq F₀₀ z +
          2 * (((F₁₀).filter (fun A => A ⊆ E')).card * ((F₀₁).filter (fun A => A ⊆ E')).card) +
          R * ((F₁₀).filter (fun A => A ⊆ E')).card ≤ 3 * (R * R) + 3 * R := by
        have h1 := Nat.mul_le_mul_right ((R₁₀).card * (R₀₁).card) hE'E3
        have h2 := Nat.mul_le_mul_left R hE'E3
        linarith only [hWC, h1, h2, hPB_uC]
      have hc10' := card_filter_add_card_filter_not (s := F₁₀) (fun A => A ⊆ E')
      have hc01' := card_filter_add_card_filter_not (s := F₀₁) (fun A => A ⊆ E')
      have hc00' := card_filter_add_card_filter_not (s := F₀₀) (fun A => A ⊆ E')
      have hincC : ((ground F \ E').card - 1) *
          (r - ((F₁₀).filter (fun A => A ⊆ E')).card +
            (r - ((F₀₁).filter (fun A => A ⊆ E')).card) +
            ((ground F).card + 1 - ((F₀₀).filter (fun A => A ⊆ E')).card)) ≤
          (ground F \ E').card * ((ground F).card + 1 + k) + 1 := by
        have hraw := ht.swap.incidence_three_cells hF hinc.1 hat'
        have := ht.c10; have := ht.c01; have := ht.c00
        have e1 : ((F₁₀).filter (fun G => ¬ G ⊆ E')).card =
            r - ((F₁₀).filter (fun A => A ⊆ E')).card := by omega
        have e2 : ((F₀₁).filter (fun G => ¬ G ⊆ E')).card =
            r - ((F₀₁).filter (fun A => A ⊆ E')).card := by omega
        have e3 : ((F₀₀).filter (fun G => ¬ G ⊆ E')).card =
            (ground F).card + 1 - ((F₀₀).filter (fun A => A ⊆ E')).card := by omega
        rw [e1, e2, e3] at hraw; omega
      have hcapU : ((ground F \ E').card - 1) *
          (r - ((F₁₀).filter (fun A => A ⊆ E')).card +
            ((ground F).card + 1 - ((F₀₀).filter (fun A => A ⊆ E')).card)) ≤
          (ground F \ E').card * r := by
        have hraw := ht.swap.incidence_two_cells_left hF hinc.1 hat'
        have := ht.c10; have := ht.c00
        have e1 : ((F₁₀).filter (fun G => ¬ G ⊆ E')).card =
            r - ((F₁₀).filter (fun A => A ⊆ E')).card := by omega
        have e3 : ((F₀₀).filter (fun G => ¬ G ⊆ E')).card =
            (ground F).card + 1 - ((F₀₀).filter (fun A => A ⊆ E')).card := by omega
        rw [e1, e3] at hraw; exact hraw
      have hlowC_raw := ht.swap.wout_ge_max_sq_three hF hlarge' hX₂ (hrealE' ▸ subset_union_left)
        (c := projQ r ((F₁₀).filter (fun A => A ⊆ E')).card +
          projQ r ((F₀₁).filter (fun A => A ⊆ E')).card) fun G hG hGE' =>
          ht.swap.projQ_le_inter_incomparable hF ⟨hinc.2, hinc.1⟩ hlarge' hG hGE'
      have hlowC : max ((((F₀₀).filter (fun A => A ⊆ E')).card - 1) ^ 2)
          (3 * ((F₀₀).filter (fun A => A ⊆ E')).card) +
          ((ground F).card + 1 - ((F₀₀).filter (fun A => A ⊆ E')).card) *
            (projQ r ((F₁₀).filter (fun A => A ⊆ E')).card +
              projQ r ((F₀₁).filter (fun A => A ⊆ E')).card) ≤ ∑ z ∈ E', freq F₀₀ z := by
        have e3 : ((F₀₀).filter (fun G => ¬ G ⊆ E')).card =
            (ground F).card + 1 - ((F₀₀).filter (fun A => A ⊆ E')).card := by
          have := ht.c00; omega
        rw [e3, mul_comm (projQ r _ + projQ r _)] at hlowC_raw; exact hlowC_raw
      exact both_atomic_b3_c5_arith h13 hk3 hk4 hR (by omega) hc5 huC huCR hvCR
        (by have := ht.c00; omega) hI1 hincC hcapU hlowC
        (projQ_bounds r _) (projQ_bounds r _) (projQ_le_four r _) (projQ_le_four r _)
    · -- `4 ≤ b - h` (hence `4 ≤ b`)
      have hbh4 : 4 ≤ (ground F \ E).card - h := by omega
      have hb4 : 4 ≤ (ground F \ E).card := by omega
      by_cases hbh4_n18 : (ground F \ E).card - h = 4 ∧ 18 ≤ (ground F).card
      · -- Single-sided `b - h = 4, c ≥ 5, n ≥ 18`
        obtain ⟨R, hR⟩ : ∃ R, R + 2 = (ground F).card + k := ⟨(ground F).card + k - 2, by omega⟩
        set r := (ground F).card + k - 1
        have eX1 := LargeCross.filter_P10 (x := x)
          (ht.not_cy_subset_of_large hF hlarge hX₁ (hrealE ▸ subset_union_left))
        have eY1 := LargeCross.filter_P01 (y := y)
          (ht.not_cx_subset_of_large hF hlarge hX₁ (hrealE ▸ subset_union_left))
        have eX2 := LargeCross.filter_P10 (x := x)
          (ht.swap.not_cy_subset_of_large hF hlarge' hX₂ (hrealE' ▸ subset_union_left))
        have eY2 := LargeCross.filter_P01 (y := y)
          (ht.swap.not_cx_subset_of_large hF hlarge' hX₂ (hrealE' ▸ subset_union_left))
        have huC : 1 ≤ ((F₁₀).filter (fun A => A ⊆ E')).card :=
          card_pos.2 ⟨X₂, mem_filter.2 ⟨hX₂, hrealE' ▸ subset_union_left⟩⟩
        have hvBR : (R₀₁).card ≤ R := by
          rw [← eY1]; exact (card_le_card (filter_subset _ _)).trans_eq (ht.card_P01 hF hR)
        have huCR : ((F₁₀).filter (fun A => A ⊆ E')).card ≤ R := by
          rw [← eX2]; exact (card_le_card (filter_subset _ _)).trans_eq (ht.card_P10 hF hR)
        have hvCR : ((F₀₁).filter (fun A => A ⊆ E')).card ≤ R := by
          rw [← eY2]; exact (card_le_card (filter_subset _ _)).trans_eq (ht.card_P01 hF hR)
        have hX : (R₁₀).card + ((F₁₀).filter (fun A => A ⊆ E')).card ≤ R := by
          have hc := card_le_card (union_subset (filter_subset (fun A => A ⊆ E) P₁₀)
            (filter_subset (fun A => A ⊆ E') P₁₀))
          rw [card_union_of_disjoint hdisjX, eX1, eX2, ht.card_P10 hF hR] at hc
          exact hc
        have hPB_uC : (R₁₀).card * (R₀₁).card +
            R * ((F₁₀).filter (fun A => A ⊆ E')).card ≤ R * R := by
          have h1 : (R₁₀).card * (R₀₁).card ≤
              (R - ((F₁₀).filter (fun A => A ⊆ E')).card) * R := Nat.mul_le_mul (by omega) hvBR
          have h2 : (R - ((F₁₀).filter (fun A => A ⊆ E')).card) * R +
              R * ((F₁₀).filter (fun A => A ⊆ E')).card = R * R := by
            rw [mul_comm R _, ← Nat.add_mul, Nat.sub_add_cancel huCR]
          omega
        have hWC := ht.swap.wout_incomparable_tight hF ⟨hinc.2, hinc.1⟩ hlarge' hlarge
          hX₂ hY₂ hrealE' hX₁ hY₁ hrealE hR
        have hE'E4 : (E' \ E).card = 4 := by have := ht.swap.card_sdiff_extra_add; omega
        rw [hE'E4] at hWC
        have hI1 : R * ∑ z ∈ E', freq F₀₀ z +
            2 * (((F₁₀).filter (fun A => A ⊆ E')).card * ((F₀₁).filter (fun A => A ⊆ E')).card) +
            2 * (R * ((F₁₀).filter (fun A => A ⊆ E')).card) ≤ 4 * (R * R) + 4 * R := by
          linarith only [hWC, hPB_uC]
        have hc10' := card_filter_add_card_filter_not (s := F₁₀) (fun A => A ⊆ E')
        have hc01' := card_filter_add_card_filter_not (s := F₀₁) (fun A => A ⊆ E')
        have hc00' := card_filter_add_card_filter_not (s := F₀₀) (fun A => A ⊆ E')
        have hincC : ((ground F \ E').card - 1) *
            (r - ((F₁₀).filter (fun A => A ⊆ E')).card +
              (r - ((F₀₁).filter (fun A => A ⊆ E')).card) +
              ((ground F).card + 1 - ((F₀₀).filter (fun A => A ⊆ E')).card)) ≤
            (ground F \ E').card * ((ground F).card + 1 + k) + 1 := by
          have hraw := ht.swap.incidence_three_cells hF hinc.1 hat'
          have := ht.c10; have := ht.c01; have := ht.c00
          have e1 : ((F₁₀).filter (fun G => ¬ G ⊆ E')).card =
              r - ((F₁₀).filter (fun A => A ⊆ E')).card := by omega
          have e2 : ((F₀₁).filter (fun G => ¬ G ⊆ E')).card =
              r - ((F₀₁).filter (fun A => A ⊆ E')).card := by omega
          have e3 : ((F₀₀).filter (fun G => ¬ G ⊆ E')).card =
              (ground F).card + 1 - ((F₀₀).filter (fun A => A ⊆ E')).card := by omega
          rw [e1, e2, e3] at hraw; omega
        have hcapU : ((ground F \ E').card - 1) *
            (r - ((F₁₀).filter (fun A => A ⊆ E')).card +
              ((ground F).card + 1 - ((F₀₀).filter (fun A => A ⊆ E')).card)) ≤
            (ground F \ E').card * r := by
          have hraw := ht.swap.incidence_two_cells_left hF hinc.1 hat'
          have := ht.c10; have := ht.c00
          have e1 : ((F₁₀).filter (fun G => ¬ G ⊆ E')).card =
              r - ((F₁₀).filter (fun A => A ⊆ E')).card := by omega
          have e3 : ((F₀₀).filter (fun G => ¬ G ⊆ E')).card =
              (ground F).card + 1 - ((F₀₀).filter (fun A => A ⊆ E')).card := by omega
          rw [e1, e3] at hraw; exact hraw
        have hlowC_raw := ht.swap.wout_ge_max_sq_three hF hlarge' hX₂ (hrealE' ▸ subset_union_left)
          (c := projQ r ((F₁₀).filter (fun A => A ⊆ E')).card +
            projQ r ((F₀₁).filter (fun A => A ⊆ E')).card) fun G hG hGE' =>
            ht.swap.projQ_le_inter_incomparable hF ⟨hinc.2, hinc.1⟩ hlarge' hG hGE'
        have hlowC : max ((((F₀₀).filter (fun A => A ⊆ E')).card - 1) ^ 2)
            (3 * ((F₀₀).filter (fun A => A ⊆ E')).card) +
            ((ground F).card + 1 - ((F₀₀).filter (fun A => A ⊆ E')).card) *
              (projQ r ((F₁₀).filter (fun A => A ⊆ E')).card +
                projQ r ((F₀₁).filter (fun A => A ⊆ E')).card) ≤ ∑ z ∈ E', freq F₀₀ z := by
          have e3 : ((F₀₀).filter (fun G => ¬ G ⊆ E')).card =
              (ground F).card + 1 - ((F₀₀).filter (fun A => A ⊆ E')).card := by
            have := ht.c00; omega
          rw [e3, mul_comm (projQ r _ + projQ r _)] at hlowC_raw; exact hlowC_raw
        exact both_atomic_b4_c5_arith hbh4_n18.2 hk3 hk4 hR (by omega) hc5 huC huCR hvCR
          (by have := ht.c00; omega) hI1 hincC hcapU hlowC
          (projQ_bounds r _) (projQ_bounds r _) (projQ_le_four r _) (projQ_le_four r _)
      · by_cases hb_eq4 : (ground F \ E).card = 4
        · -- `b = 4, h = 0, c ≥ 5, 13 ≤ n ≤ 17` → kernel `rfl` certificate
          have hh0 : h = 0 := by omega
          have hn17 : (ground F).card ≤ 17 := by omega
          let w := ht.mkCertWitness hF hk3 hk4 h13 (by omega) hinc hat hat' hb4 hc5 hbc hbh4
            hdisjX hX₁ hY₁ hrealE hX₂ hY₂ hrealE'
          exact w.absurd_b4_13_17 hb_eq4 hh0 hn17
        · -- `b ≥ 5, c ≥ 5`
          have hb5 : 5 ≤ (ground F \ E).card := by omega
          by_cases hn65 : (ground F).card ≤ 65
          · -- `13 ≤ n ≤ 65` → kernel `rfl` certificate
            let w := ht.mkCertWitness hF hk3 hk4 h13 hn65 hinc hat hat' hb4 hc5 hbc hbh4
              hdisjX hX₁ hY₁ hrealE hX₂ hY₂ hrealE'
            exact w.absurd_ge5_13_65 hb5 (by
              change ¬ ((ground F \ E).card - h - 2 < 3 ∧ 18 ≤ (ground F).card)
              rintro ⟨h1, h2⟩; exact hbh4_n18 ⟨by omega, h2⟩)
          · -- `n ≥ 66` → analytic tail, WLOG `dC ≤ dB`
            rcases le_total ((F₀₀).filter (fun A => A ⊆ E')).card (D₀₀).card with hle | hle
            · exact ht.incomparable_both_atomic_ge5_large_le hF hk3 hk4 (by omega) hinc hat hat'
                hb5 hc5 hdisjX hle
            · exact ht.swap.incomparable_both_atomic_ge5_large_le hF hk3 hk4 (by omega)
                ⟨hinc.2, hinc.1⟩ hat' hat hc5 hb5 hdisjX.symm hle

/-- **Complete both-atomic exclusion (`n ≥ 13`).** An incomparable `TwoZero` pair in bands
`k = 3, 4` on `n ≥ 13` points (with sparse triples) cannot have two atomic complements. -/
theorem incomparable_both_atomic_absurd (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h13 : 13 ≤ (ground F).card)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E') (hat : AtomicBlock F E) (hat' : AtomicBlock F E') :
    False := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hlarge, hlarge'⟩ := ht.realized_both hF hk3 hk4 h13
  rcases ht.sides_disjoint_incomparable hF hinc hlarge hlarge' with hdisjX | hdisjY
  · rcases le_total (ground F \ E).card (ground F \ E').card with hbc | hcb
    · exact ht.incomparable_both_atomic_xdisj hF hk3 hk4 h13 htri hinc hat hat' hbc hdisjX
    · exact ht.swap.incomparable_both_atomic_xdisj hF hk3 hk4 h13 htri ⟨hinc.2, hinc.1⟩
        hat' hat hcb hdisjX.symm
  · have hdisjX' : Disjoint
        (((F.filter (fun A => y ∈ A ∧ x ∉ A)).erase (avoidTop F x)).filter (fun A => A ⊆ E))
        (((F.filter (fun A => y ∈ A ∧ x ∉ A)).erase (avoidTop F x)).filter (fun A => A ⊆ E')) := by
      have e : F.filter (fun A => y ∈ A ∧ x ∉ A) = F₀₁ := by
        ext A; simp only [mem_filter]; tauto
      rw [e]; exact hdisjY
    rcases le_total (ground F \ E).card (ground F \ E').card with hbc | hcb
    · exact ht.swap_xy.incomparable_both_atomic_xdisj hF hk3 hk4 h13 htri hinc hat hat' hbc hdisjX'
    · exact ht.swap_xy.swap.incomparable_both_atomic_xdisj hF hk3 hk4 h13 htri ⟨hinc.2, hinc.1⟩
        hat' hat hcb hdisjX'.symm

end TwoZero

end FranklHeightSix
