import MathProofs.FranklHeightSix.Band.NestedSmall
import MathProofs.FranklHeightSix.Band.NestedSmall.CompleteScalar
import MathProofs.FranklHeightSix.Band.TwoZero.Symmetry

/-!
# Complete exclusion of nested exceptional members (`n ≥ 13`)

Every nested `TwoZero` pair (`E' ⊆ E` or `E ⊆ E'`) in bands `k = 3, 4` on `n ≥ 13` points (with
at most two three-element members through each point) is impossible (`TwoZero.nested_absurd`).
Together with `TwoZero.nested_attached_absurd` (already eliminating attached smaller complements
and audit gap G1), this module proves `TwoZero.nested_atomic_absurd` for all `n ≥ 13`, replacing
both finite nested censuses (`s4/nested_both_final.cpp`, `s5/nested_both_lambda1_joint.cpp`) with
a purely analytic proof.
-/

namespace FranklHeightSix

open Finset

open scoped PairCells

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}

namespace TwoZero

variable {x y : α} {E E' : Finset α} {k : ℕ}

/-- Every `G ∈ D00(E)` in a nested pair `E' ⊂ E` has empty or full `Q`-trace (`Q = E \ E'`). -/
theorem q_trace_empty_or_full_00 (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hlarge : 3 ≤ (ground F \ E).card) {X₀ Y₀ : Finset α} (hX₀ : X₀ ∈ F₁₀) (hY₀ : Y₀ ∈ F₀₁)
    (hrealE' : X₀ ∪ Y₀ = E') (hsub : E' ⊂ E) {G : Finset α} (hG : G ∈ D₀₀) :
    G ⊆ E' ∨ E \ E' ⊆ G := by
  obtain ⟨hG00, hGE⟩ := mem_filter.1 hG
  obtain ⟨hGF, -, hyG⟩ := mem_filter.1 hG00
  obtain ⟨hX₀F, hxX₀, hyX₀⟩ := mem_filter.1 hX₀
  have hGX : G ∪ X₀ ∈ F₁₀ := mem_filter.2 ⟨hF.counterexample.closed _ hGF _ hX₀F,
    mem_union_right _ hxX₀, by rw [mem_union, not_or]; exact ⟨hyG, hyX₀⟩⟩
  have hGXE : G ∪ X₀ ⊆ E := union_subset hGE ((hrealE' ▸ subset_union_left).trans hsub.subset)
  have hY₀E' : Y₀ ⊆ E' := hrealE' ▸ subset_union_right
  rcases ht.union_eq_or_nested hF hlarge hGX hY₀ hGXE (hY₀E'.trans hsub.subset) with hE | hE'
  · right
    intro z hz
    obtain ⟨hzE, hzE'⟩ := mem_sdiff.1 hz
    have hzU : z ∈ G ∪ X₀ ∪ Y₀ := hE.symm ▸ hzE
    rw [union_assoc, hrealE'] at hzU
    exact (mem_union.1 hzU).resolve_right hzE'
  · left
    exact (subset_union_left.trans subset_union_left).trans hE'.le

/-- Three-cell bound at a gap point `z₀ ∈ E \ E'`:
`F_full + (d - 1) + U + V ≤ r + 2 + (u + v)`. -/
theorem card_qfull_le_three_cell (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hsub : E' ⊂ E) (hlarge : 3 ≤ (ground F \ E).card)
    {X₀ Y₀ : Finset α} (hX₀ : X₀ ∈ F₁₀) (hY₀ : Y₀ ∈ F₀₁) (hrealE' : X₀ ∪ Y₀ = E') :
    (((F₀₀).filter (fun G => ¬ G ⊆ E)).filter (fun G => E \ E' ⊆ G)).card + ((D₀₀).card - 1) +
        ((R₁₀).card + (R₀₁).card) ≤
      (ground F).card + 1 + k +
        (((F₁₀).filter (fun A => A ⊆ E')).card + ((F₀₁).filter (fun A => A ⊆ E')).card) := by
  obtain ⟨z₀, hz₀⟩ := sdiff_nonempty.2 hsub.not_subset
  obtain ⟨hz₀E, hz₀E'⟩ := mem_sdiff.1 hz₀
  have hDsub : D₀₀ \ (F₀₀).filter (fun A => A ⊆ E') ⊆ (D₀₀).filter (z₀ ∈ ·) := by
    intro G hG
    obtain ⟨hGD, hGE'⟩ := mem_sdiff.1 hG
    refine mem_filter.2 ⟨hGD, ?_⟩
    rcases ht.q_trace_empty_or_full_00 hF hlarge hX₀ hY₀ hrealE' hsub hGD with h' | h'
    · exact (hGE' (mem_filter.2 ⟨(mem_filter.1 hGD).1, h'⟩)).elim
    · exact h' hz₀
  have hD_card : (D₀₀).card - 1 ≤ ((D₀₀).filter (z₀ ∈ ·)).card := by
    have h1 := card_sdiff_add_card_inter D₀₀ ((F₀₀).filter (fun A => A ⊆ E'))
    have h2 : (D₀₀ ∩ (F₀₀).filter (fun A => A ⊆ E')).card ≤ 1 := by
      refine (card_le_card inter_subset_right).trans ?_
      exact ht.card_D00_nested_le_one hF hsub hX₀ (hrealE' ▸ subset_union_left)
    have h3 := card_le_card hDsub
    omega
  have hF_disj : Disjoint (((F₀₀).filter (fun G => ¬ G ⊆ E)).filter (fun G => E \ E' ⊆ G))
      ((D₀₀).filter (z₀ ∈ ·)) := by
    rw [disjoint_left]
    intro G h1 h2
    exact (mem_filter.1 (mem_filter.1 h1).1).2 (mem_filter.1 (mem_filter.1 h2).1).2
  have h00_le : (((F₀₀).filter (fun G => ¬ G ⊆ E)).filter (fun G => E \ E' ⊆ G)).card +
      ((D₀₀).filter (z₀ ∈ ·)).card ≤ freq F₀₀ z₀ := by
    rw [← card_union_of_disjoint hF_disj]
    refine card_le_card fun G hG => ?_
    rcases mem_union.1 hG with hG | hG
    · exact mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 hG).1).1, (mem_filter.1 hG).2 hz₀⟩
    · exact mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 hG).1).1, (mem_filter.1 hG).2⟩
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
  have hXinc : (F₁₀).filter (fun A => A ⊆ E') ⊆ R₁₀ := fun A hA =>
    mem_filter.2 ⟨(mem_filter.1 hA).1, (mem_filter.1 hA).2.trans hsub.subset⟩
  have hYinc : (F₀₁).filter (fun A => A ⊆ E') ⊆ R₀₁ := fun A hA =>
    mem_filter.2 ⟨(mem_filter.1 hA).1, (mem_filter.1 hA).2.trans hsub.subset⟩
  have hXs := card_sdiff_add_card_eq_card hXinc
  have hYs := card_sdiff_add_card_eq_card hYinc
  have hXle : (R₁₀ \ (F₁₀).filter (fun A => A ⊆ E')).card ≤ freq F₁₀ z₀ := card_le_card hXsub
  have hYle : (R₀₁ \ (F₀₁).filter (fun A => A ⊆ E')).card ≤ freq F₀₁ z₀ := card_le_card hYsub
  -- Pointwise three-cell cap at `z₀ ∈ E \ E'`: `f10 + f01 + f00 ≤ n + 1 + k`
  have hpt := ht.toBandPair.point hF (ht.E_subset hz₀E)
  rw [ht.both, freq_insert ht.not_mem_insert, freq_insert ht.not_stair',
    ite_eq_left hz₀E, ite_eq_right hz₀E'] at hpt
  omega

/-- Upper bound on `W_out(B)` keeping `2 U V` on the left. -/
theorem wout_B_nested_le (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hsub : E' ⊂ E) (hlarge : 3 ≤ (ground F \ E).card)
    {X₁ Y₁ : Finset α} (hX₁ : X₁ ∈ F₁₀) (_hY₁ : Y₁ ∈ F₀₁) (hrealE : X₁ ∪ Y₁ = E)
    {X₂ Y₂ : Finset α} (hX₂ : X₂ ∈ F₁₀) (_hY₂ : Y₂ ∈ F₀₁) (hrealE' : X₂ ∪ Y₂ = E')
    {R : ℕ} (hR : R + 2 = (ground F).card + k) :
    R * ∑ z ∈ E, freq F₀₀ z + 2 * ((R₁₀).card * (R₀₁).card) ≤
      (E \ E').card *
          (((F₁₀).filter (fun A => A ⊆ E')).card * ((F₀₁).filter (fun A => A ⊆ E')).card) +
        R * R * 2 + (E \ E').card * R := by
  have hlarge' : 3 ≤ (ground F \ E').card :=
    hlarge.trans (card_le_card (sdiff_subset_sdiff (subset_refl _) hsub.subset))
  have havg := ht.avg_uncapped hF hR E
  have hpair := ht.pair_sum_le_nested hF hsub hlarge (erase_subset _ _) (erase_subset _ _)
    (ht.card_P10 hF hR) (ht.card_P01 hF hR) ht.E_subset
  rw [LargeCross.filter_P10 (ht.not_cy_subset_of_large hF hlarge hX₁ (hrealE ▸ subset_union_left)),
    LargeCross.filter_P01 (ht.not_cx_subset_of_large hF hlarge hX₁ (hrealE ▸ subset_union_left)),
    LargeCross.filter_P10 (ht.swap.not_cy_subset_of_large hF hlarge' hX₂
      (hrealE' ▸ subset_union_left)),
    LargeCross.filter_P01 (ht.swap.not_cx_subset_of_large hF hlarge' hX₂
      (hrealE' ▸ subset_union_left)),
    Finset.sdiff_self, card_empty, zero_mul, Nat.sub_zero] at hpair
  have he : (∑ z ∈ E, ((if z ∈ E then 0 else 1) + if z ∈ E' then 0 else 1)) = (E \ E').card := by
    have hcongr : ∑ z ∈ E, ((if z ∈ E then 0 else 1) + if z ∈ E' then 0 else 1) =
        ∑ z ∈ E, if z ∈ E' then 0 else 1 :=
      sum_congr rfl fun z hz => by rw [ite_eq_left hz, zero_add]
    rw [hcongr, sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, mul_one,
      ← sdiff_eq_filter]
  rw [he] at havg
  nlinarith [havg, hpair]

/-- Lower bound on `W_out(B)` combining `max((d - 1)², 3d)` on `D00(E)` with separate quotas on
non-`Q`-full (`q₁ + q₂ + (q - 2)`) and `Q`-full (`(q₁ - 1) + (q₂ - 1) + q`) `B`-active rows. -/
theorem wout_B_nested_ge (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hsub : E' ⊂ E) (hlarge : 3 ≤ (ground F \ E).card)
    {X₁ : Finset α} (hX₁ : X₁ ∈ F₁₀) (hX₁E : X₁ ⊆ E)
    {X₂ Y₂ : Finset α} (hX₂ : X₂ ∈ F₁₀) (hY₂ : Y₂ ∈ F₀₁) (hrealE' : X₂ ∪ Y₂ = E') :
    let r := (ground F).card + k - 1
    let q₁ := projQ r (R₁₀).card
    let q₂ := projQ r (R₀₁).card
    let q := (E \ E').card
    let A := (F₀₀).filter (fun G => ¬ G ⊆ E)
    let Ffull := (A.filter (fun G => E \ E' ⊆ G)).card
    max (((D₀₀).card - 1) ^ 2) (3 * (D₀₀).card) +
        (A.card - Ffull) * (q₁ + q₂ + (q - 2)) + Ffull * ((q₁ - 1) + (q₂ - 1) + q) ≤
      ∑ z ∈ E, freq F₀₀ z := by
  intro r q₁ q₂ q A Ffull
  rw [LargeCross.wout_split]
  have hsq := sq_le_sum_card_of_heightLE_two (LargeCross.unionClosed_D00 hF)
    (ht.heightLE_D00_two hF hlarge hX₁ hX₁E)
  have h3 := card_nsmul_le_sum D₀₀ (fun G => G.card) 3 fun G hG =>
    hF.counterexample.three_le_card (mem_filter.1 (mem_filter.1 hG).1).1
  rw [smul_eq_mul, mul_comm] at h3
  have hmax : max (((D₀₀).card - 1) ^ 2) (3 * (D₀₀).card) ≤ ∑ G ∈ D₀₀, G.card := max_le hsq h3
  have hsplit := sum_filter_add_sum_filter_not A (fun G => E \ E' ⊆ G) (fun G => (E ∩ G).card)
  have hc10 := card_filter_add_card_filter_not (s := F₁₀) (fun A => A ⊆ E)
  have hc01 := card_filter_add_card_filter_not (s := F₀₁) (fun A => A ⊆ E)
  have h10 : ((F₁₀).filter (fun A => ¬ A ⊆ E)).card = r - (R₁₀).card := by have := ht.c10; omega
  have h01 : ((F₀₁).filter (fun A => ¬ A ⊆ E)).card = r - (R₀₁).card := by have := ht.c01; omega
  have hdisj : ∀ G : Finset α, (E' ∩ G).card + ((E \ E') ∩ G).card = (E ∩ G).card := fun G => by
    have hd : Disjoint (E' ∩ G) ((E \ E') ∩ G) := by
      rw [disjoint_left]; intro z h1 h2; exact (mem_sdiff.1 (mem_inter.1 h2).1).2 (mem_inter.1 h1).1
    have hu : (E' ∩ G) ∪ ((E \ E') ∩ G) = E ∩ G := by
      ext z; simp only [mem_union, mem_inter, mem_sdiff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨⟨h1, -⟩, h2⟩); exact ⟨hsub.subset h1, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; by_cases h : z ∈ E'; exact Or.inl ⟨h, h2⟩; exact Or.inr ⟨⟨h1, h⟩, h2⟩
    rw [← card_union_of_disjoint hd, hu]
  have hfull := card_nsmul_le_sum (A.filter (fun G => E \ E' ⊆ G)) (fun G => (E ∩ G).card)
    ((q₁ - 1) + (q₂ - 1) + q) fun G hG => by
      obtain ⟨hGA, hQG⟩ := mem_filter.1 hG
      obtain ⟨hG00, hGE⟩ := mem_filter.1 hGA
      obtain ⟨g₁, g₂, hg, -, hu, hv⟩ := ht.proj_nested hF hsub hlarge hX₂ hY₂ hrealE' hG00 hGE
      rw [h10] at hu; rw [h01] at hv
      have hq1 := projQ_le_of_le_mul_pow hu
      have hq2 := projQ_le_of_le_mul_pow hv
      have hQi : ((E \ E') ∩ G).card = q := by rw [inter_eq_left.2 hQG]
      have hd := hdisj G
      omega
  have hnon := card_nsmul_le_sum (A.filter (fun G => ¬ E \ E' ⊆ G)) (fun G => (E ∩ G).card)
    (q₁ + q₂ + (q - 2)) fun G hG => by
      obtain ⟨hGA, hnotQ⟩ := mem_filter.1 hG
      obtain ⟨hG00, hGE⟩ := mem_filter.1 hGA
      obtain ⟨g₁, g₂, hg, hnon', -, -⟩ := ht.proj_nested hF hsub hlarge hX₂ hY₂ hrealE' hG00 hGE
      obtain ⟨hu, hv⟩ := hnon' hnotQ
      rw [h10] at hu; rw [h01] at hv
      have hq1 := projQ_le_of_le_mul_pow hu
      have hq2 := projQ_le_of_le_mul_pow hv
      -- `E' ∪ G ∈ stair F x y`, so `G` misses at most two points of `Q = E \ E' ⊆ U \ E'`
      have hE'G : E' ∪ G ∈ stair F x y := by
        have hm : E' ∪ G ∈ F₁₁ := mem_filter.2 ⟨hF.counterexample.closed _ ht.swap.E_mem _
          (mem_filter.1 hG00).1, mem_union_left _ ht.swap.x_mem_E,
          mem_union_left _ ht.swap.y_mem_E⟩
        rw [ht.both] at hm
        rcases mem_insert.1 hm with hE | hm
        · exact (hnotQ fun z hz => by
            obtain ⟨hzE, hzE'⟩ := mem_sdiff.1 hz
            exact (mem_union.1 (hE.symm ▸ hzE)).resolve_left hzE').elim
        rcases mem_insert.1 hm with hE' | hst
        · exact (hGE ((subset_union_right.trans hE'.le).trans hsub.subset)).elim
        · exact hst
      have htr := trace_le_of_mem_stair
        (ht.swap.principal_le_two hF hX₂ (hrealE' ▸ subset_union_left)) hE'G
      have hmiss : ((E \ E') \ G).card ≤ 2 :=
        (card_le_card (sdiff_subset_sdiff
          (sdiff_subset_sdiff ht.E_subset (subset_refl E')) (subset_refl G))).trans htr
      have hQs := card_sdiff_add_card_inter (E \ E') G
      have hd := hdisj G
      omega
  rw [smul_eq_mul] at hfull hnon
  have hcard : Ffull + (A.filter (fun G => ¬ E \ E' ⊆ G)).card = A.card :=
    card_filter_add_card_filter_not (s := A) (fun G => E \ E' ⊆ G)
  have hsub_eq : (A.filter (fun G => ¬ E \ E' ⊆ G)).card = A.card - Ffull := by omega
  rw [hsub_eq] at hnon
  have hsumA : (A.card - Ffull) * (q₁ + q₂ + (q - 2)) + Ffull * ((q₁ - 1) + (q₂ - 1) + q) ≤
      ∑ G ∈ A, (E ∩ G).card := by
    rw [← hsplit]
    have h1 : (A.card - Ffull) * (q₁ + q₂ + (q - 2)) ≤
        ∑ x ∈ A with ¬E \ E' ⊆ x, #(E ∩ x) := hnon
    have h2 : Ffull * ((q₁ - 1) + (q₂ - 1) + q) ≤ ∑ x ∈ A with E \ E' ⊆ x, #(E ∩ x) := hfull
    linarith
  have hfin := Nat.add_le_add hmax hsumA
  rw [← add_assoc] at hfin
  exact hfin

/-- Helper with `projQ r V ≤ projQ r U` refuting nested atomic `E' ⊂ E` for all `n ≥ 13`. -/
theorem nested_atomic_le (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h13 : 13 ≤ (ground F).card)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (hsub : E' ⊂ E) (hat : AtomicBlock F E)
    (hqle : projQ ((ground F).card + k - 1) (R₀₁).card ≤
      projQ ((ground F).card + k - 1) (R₁₀).card) : False := by
  obtain ⟨X₁, hX₁, Y₁, hY₁, hrealE, X₂, hX₂, Y₂, hY₂, hrealE', hlarge, hlarge'⟩ :=
    ht.realized_both hF hk3 hk4 h13
  have hq4 : (E \ E').card ≤ 4 := (ht.nestedGapSmall hF hk3 hk4 h13).2 hsub.subset
  have hq1 : 1 ≤ (E \ E').card := by
    have := card_sdiff_add_card_eq_card hsub.subset; have := card_lt_card hsub; omega
  obtain ⟨R, hR⟩ : ∃ R, R + 2 = (ground F).card + k := ⟨(ground F).card + k - 2, by omega⟩
  have hWB := ht.wout_B_nested_le hF hsub hlarge hX₁ hY₁ hrealE hX₂ hY₂ hrealE' hR
  have hW := ht.nested_weight_le hF hsub hlarge hX₁ hY₁ hrealE hX₂ hY₂ hrealE' hR
  have huv := ht.sides_of_nested hF hsub hlarge'
  have hlEq : (ground F \ E').card = (ground F \ E).card + (E \ E').card := by
    have := card_sdiff_add_card_eq_card ht.E_subset
    have := card_sdiff_add_card_eq_card ht.swap.E_subset
    have := card_sdiff_add_card_eq_card hsub.subset; omega
  have hpL : 4 * (((F₁₀).filter (fun A => A ⊆ E')).card *
      ((F₀₁).filter (fun A => A ⊆ E')).card) ≤
      ((ground F).card - (ground F \ E).card - (E \ E').card) ^ 2 := by
    have h1 : 4 * (((F₁₀).filter (fun A => A ⊆ E')).card *
        ((F₀₁).filter (fun A => A ⊆ E')).card) ≤
        (((F₁₀).filter (fun A => A ⊆ E')).card + ((F₀₁).filter (fun A => A ⊆ E')).card) ^ 2 := by
      nlinarith [sq_nonneg ((((F₁₀).filter (fun A => A ⊆ E')).card : ℤ) -
        ((F₀₁).filter (fun A => A ⊆ E')).card)]
    exact h1.trans (Nat.pow_le_pow_left (by omega) 2)
  have hVau := hF.cell00_triple_weight_four (x := x) (y := y) htri (by rw [ht.c00]; omega)
  rw [ht.c00] at hVau
  have hlow := ht.wout_B_nested_ge hF hsub hlarge hX₁ (hrealE ▸ subset_union_left) hX₂ hY₂ hrealE'
  have hD : (F₀₀).filter (fun G => G ⊆ E) = D₀₀ := rfl
  have hR10 : (F₁₀).filter (fun A => A ⊆ E) = R₁₀ := rfl
  have hR01 : (F₀₁).filter (fun A => A ⊆ E) = R₀₁ := rfl
  have hR10' : (F₁₀).filter (fun G => G ⊆ E) = R₁₀ := rfl
  have hR01' : (F₀₁).filter (fun G => G ⊆ E) = R₀₁ := rfl
  have hA_card : ((F₀₀).filter (fun G => ¬ G ⊆ E)).card =
      (ground F).card + 1 - (D₀₀).card := by
    have h1 := card_filter_add_card_filter_not (s := F₀₀) (fun G => G ⊆ E)
    have h2 := ht.c00
    rw [hD] at h1
    omega
  have hlow' : max (((D₀₀).card - 1) ^ 2) (3 * (D₀₀).card) +
      ((ground F).card + 1 - (D₀₀).card -
        (((F₀₀).filter (fun G => ¬ G ⊆ E)).filter (fun G => E \ E' ⊆ G)).card) *
        (projQ ((ground F).card + k - 1) (R₁₀).card + projQ ((ground F).card + k - 1) (R₀₁).card +
          ((E \ E').card - 2)) +
      (((F₀₀).filter (fun G => ¬ G ⊆ E)).filter (fun G => E \ E' ⊆ G)).card *
        (projQ ((ground F).card + k - 1) (R₁₀).card - 1 +
          (projQ ((ground F).card + k - 1) (R₀₁).card - 1) + (E \ E').card) ≤
      ∑ z ∈ E, freq F₀₀ z := by
    have h := hlow
    dsimp only at h
    convert h using 1
    rw [hA_card]
  have hFle : (((F₀₀).filter (fun G => ¬ G ⊆ E)).filter (fun G => E \ E' ⊆ G)).card ≤
      (ground F).card + 1 - (D₀₀).card := by
    rw [← hA_card]; exact card_le_card (filter_subset _ _)
  have hinc_raw := ht.incidence_three_cells hF hsub.not_subset hat
  have hdiff : ((ground F \ E) \ E').card ≤ (ground F \ E).card := card_le_card sdiff_subset
  have hinc : ((ground F \ E).card - 1) *
      (((ground F).card + k - 1) - (R₁₀).card + (((ground F).card + k - 1) - (R₀₁).card) +
        ((ground F).card + 1 - (D₀₀).card)) ≤
      (ground F \ E).card * ((ground F).card + 2 + k) := by
    have e1 : ((F₁₀).filter (fun G => ¬ G ⊆ E)).card = (ground F).card + k - 1 - (R₁₀).card := by
      have hc := card_filter_add_card_filter_not (s := F₁₀) (fun G => G ⊆ E)
      rw [hR10'] at hc
      have := ht.c10
      have := h13
      omega
    have e2 : ((F₀₁).filter (fun G => ¬ G ⊆ E)).card = (ground F).card + k - 1 - (R₀₁).card := by
      have hc := card_filter_add_card_filter_not (s := F₀₁) (fun G => G ⊆ E)
      rw [hR01'] at hc
      have := ht.c01
      have := h13
      omega
    have e3 : ((F₀₀).filter (fun G => ¬ G ⊆ E)).card = (ground F).card + 1 - (D₀₀).card := hA_card
    rw [e1, e2, e3, mul_add] at hinc_raw
    have hterm : ((ground F \ E).card - 1) * 2 + ((ground F \ E) \ E').card ≤
        (ground F \ E).card * 2 + (ground F \ E).card := by omega
    have hcomb : ((ground F \ E).card - 1) *
          (((ground F).card + k - 1) - (R₁₀).card +
            (((ground F).card + k - 1) - (R₀₁).card) + ((ground F).card + 1 - (D₀₀).card)) +
        ((ground F \ E).card - 1) * ((ground F).card + 2 + k) ≤
        (ground F \ E).card * ((ground F).card + 2 + k) +
          ((ground F \ E).card - 1) * ((ground F).card + 2 + k) := by
      have := Nat.mul_le_mul_right ((ground F \ E).card - 1)
        (show (ground F).card + 1 + k ≤ (ground F).card + 2 + k by omega)
      linarith
    omega
  have hcapV_raw := ht.incidence_two_cells_right hF hsub.not_subset hat
  have hcapV : ((ground F \ E).card - 1) *
      (((ground F).card + k - 1) - (R₀₁).card + ((ground F).card + 1 - (D₀₀).card)) ≤
      (ground F \ E).card * ((ground F).card + k - 1) := by
    have e2 : ((F₀₁).filter (fun G => ¬ G ⊆ E)).card = (ground F).card + k - 1 - (R₀₁).card := by
      have hc := card_filter_add_card_filter_not (s := F₀₁) (fun G => G ⊆ E)
      rw [hR01'] at hc
      have := ht.c01
      have := h13
      omega
    rw [e2, hA_card] at hcapV_raw
    exact hcapV_raw
  have hqf3 := ht.card_qfull_le_three_cell hF hsub hlarge hX₂ hY₂ hrealE'
  have hbu := projQ_bounds ((ground F).card + k - 1) (R₁₀).card
  have hbv := projQ_bounds ((ground F).card + k - 1) (R₀₁).card
  have hb' : (ground F \ E').card = (ground F \ E).card + (E \ E').card := hlEq
  rw [hb'] at huv
  exact nested_atomic_dispatch (n := (ground F).card) (k := k) (R := R)
    (r := (ground F).card + k - 1)
    (b := (ground F \ E).card) (q := (E \ E').card)
    (U := (R₁₀).card) (V := (R₀₁).card) (d := (D₀₀).card)
    (u := ((F₁₀).filter (fun A => A ⊆ E')).card)
    (v := ((F₀₁).filter (fun A => A ⊆ E')).card)
    (Ffull := (((F₀₀).filter (fun G => ¬ G ⊆ E)).filter (fun G => E \ E' ⊆ G)).card)
    (pL := ((F₁₀).filter (fun A => A ⊆ E')).card * ((F₀₁).filter (fun A => A ⊆ E')).card)
    (W := ∑ z ∈ ground F, freq F₀₀ z) (WB := ∑ z ∈ E, freq F₀₀ z)
    (q₁ := projQ ((ground F).card + k - 1) (R₁₀).card)
    (q₂ := projQ ((ground F).card + k - 1) (R₀₁).card)
    h13 hk3 hk4 hR (by omega) hlarge hq1 hq4 hqle (projQ_le_four _ _)
    (by have hc := card_filter_add_card_filter_not (s := F₁₀) (fun G => G ⊆ E)
        rw [hR10'] at hc; have := ht.c10; omega)
    (by have hc := card_filter_add_card_filter_not (s := F₀₁) (fun G => G ⊆ E)
        rw [hR01'] at hc; have := ht.c01; omega)
    (by
      have h1 : (D₀₀).card ≤ (F₀₀).card := card_le_card (filter_subset _ _)
      have := ht.c00
      omega) hFle
    (by omega) (by omega) (by have := hVau; omega) hW hWB hinc hcapV (by omega) hlow'
    ⟨hbu.1, hbu.2.1, hbu.2.2.1⟩ ⟨hbv.1, hbv.2.1⟩

/-- **Complete nested atomic exclusion (`n ≥ 13`).** -/
theorem nested_atomic_absurd (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h13 : 13 ≤ (ground F).card)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (hsub : E' ⊂ E) (hat : AtomicBlock F E) : False := by
  rcases le_total (projQ ((ground F).card + k - 1) (R₀₁).card)
      (projQ ((ground F).card + k - 1) (R₁₀).card) with hle | hle
  · exact ht.nested_atomic_le hF hk3 hk4 h13 htri hsub hat hle
  · refine ht.swap_xy.nested_atomic_le hF hk3 hk4 h13 htri hsub hat ?_
    have e1 : F.filter (fun A => y ∈ A ∧ x ∉ A) = F₀₁ := by ext A; simp only [mem_filter]; tauto
    have e2 : F.filter (fun A => y ∉ A ∧ x ∈ A) = F₁₀ := by ext A; simp only [mem_filter]; tauto
    rw [e1, e2]
    exact hle

/-- **Complete nested exclusion (`n ≥ 13`).** No `TwoZero` pair in bands `k = 3, 4` on `n ≥ 13`
points (with sparse triples) can have `E' ⊆ E` or `E ⊆ E'`. -/
theorem nested_absurd (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h13 : 13 ≤ (ground F).card)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (hnested : E' ⊆ E ∨ E ⊆ E') : False := by
  rcases hnested with h1 | h2
  · have hsub : E' ⊂ E := Finset.ssubset_iff_subset_ne.2 ⟨h1, ht.ne_extra.symm⟩
    by_cases hat : AtomicBlock F E
    · exact ht.nested_atomic_absurd hF hk3 hk4 h13 htri hsub hat
    · exact ht.nested_attached_absurd hF hk3 hk4 h13 htri hsub hat
  · have hsub : E ⊂ E' := Finset.ssubset_iff_subset_ne.2 ⟨h2, ht.ne_extra⟩
    by_cases hat : AtomicBlock F E'
    · exact ht.swap.nested_atomic_absurd hF hk3 hk4 h13 htri hsub hat
    · exact ht.swap.nested_attached_absurd hF hk3 hk4 h13 htri hsub hat

end TwoZero

end FranklHeightSix
