import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathProofs.FranklHeightSixRestrictions.PlaneOccupancyCap
import MathProofs.FranklHeightSixRestrictions.MinimumPointSystem

/-!
# High-mass bridge (Part 1): long-line coplanarity, marginal propagation, and four-stage bootstrap

For any `FranklHeightSix.IsMinimum 6 F` with `n = |ground F| ≥ 23,000` and `t = |F| / 2 > 19 n`:

1. **Retained-plane tuple injection** (`tuple_injection_two`, `tuple_injection_three`,
   `pair_planes_union_bound`, `retained_planes_greedy_closure`, `noncoplanar_triple_excluded_norm`):
   excludes any noncoplanar triple of rank-2 lines whenever the `0.69 t` plane cap and explicit
   rational residual/pure-sum margins hold.
2. **At most four long lines, coplanar if ≥ 3** (`at_most_four_coplanar_long_lines_norm`): from
   seeded triple coplanarity and the `0.69 t` plane cap.
3. **Marginal propagation** (`marginal_propagation_exterior_norm`): removing all rank-2 lines of
   size `≥ b₀ + 1` leaves an exterior `E` of size `≤ 34.763 * b₀`.
4. **Four-stage bootstrap** (`high_mass_near_cover_lines`): square-root stage (`b₀ = ⌊2.8√n⌋ + 1`)
   forces a macro line `> 0.089 n`, then seeded stages `b₀ = 170, 100, 70` force `1 ≤ |ℒ| ≤ 4`
   rank-2 lines of size `≥ 71` (coplanar if `≥ 3`) leaving at most `2434` exterior points.
-/

namespace FranklHeightSixRestrictions

open Finset
open scoped BigOperators

namespace HighMassLines

section NormalizedHelpers

variable {α : Type*} [DecidableEq α]

/-- Any two distinct rank-2 lines in a normalized family lie in at most one rank-3 plane. -/
theorem unique_rank_three_plane_of_two_lines
    {G : Finset (Finset α)} {U H₁ H₂ P₁ P₂ : Finset α}
    (h : Normalized G U (chainRank G))
    (hH₁ : H₁ ∈ G) (hr₁ : chainRank G H₁ = 2)
    (hH₂ : H₂ ∈ G) (hr₂ : chainRank G H₂ = 2) (hne : H₁ ≠ H₂)
    (hP₁ : P₁ ∈ G) (hrP₁ : chainRank G P₁ = 3) (h1P₁ : H₁ ⊆ P₁) (h2P₁ : H₂ ⊆ P₁)
    (hP₂ : P₂ ∈ G) (hrP₂ : chainRank G P₂ = 3) (h1P₂ : H₁ ⊆ P₂) (h2P₂ : H₂ ⊆ P₂) :
    P₁ = P₂ := by
  have hI : P₁ ∩ P₂ ∈ G := h.closed hP₁ hP₂
  have hH1I : H₁ ⊆ P₁ ∩ P₂ := subset_inter h1P₁ h1P₂
  have hH2I : H₂ ⊆ P₁ ∩ P₂ := subset_inter h2P₁ h2P₂
  have hssub : H₁ ⊂ P₁ ∩ P₂ := Finset.ssubset_iff_subset_ne.2 ⟨hH1I, fun hEq => by
    have h21 : H₂ ⊆ H₁ := hEq ▸ hH2I
    have := h.mono hH₂ hH₁ (Finset.ssubset_iff_subset_ne.2 ⟨h21, hne.symm⟩)
    omega⟩
  have hrI : 3 ≤ chainRank G (P₁ ∩ P₂) := by
    have := h.mono hH₁ hI hssub; omega
  have hEq1 : P₁ ∩ P₂ = P₁ := by
    by_contra hne1
    have := h.mono hI hP₁ (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, hne1⟩)
    omega
  have hEq2 : P₁ ∩ P₂ = P₂ := by
    by_contra hne2
    have := h.mono hI hP₂ (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_right, hne2⟩)
    omega
  exact hEq1.symm.trans hEq2

/-- Two-plane simultaneous tuple recovery injection. -/
theorem tuple_injection_two
    {G : Finset (Finset α)} {U P₁ P₂ W : Finset α}
    (h : Normalized G U (chainRank G))
    (hP₁ : P₁ ∈ G) (hr₁ : chainRank G P₁ = 3)
    (hP₂ : P₂ ∈ G) (hr₂ : chainRank G P₂ = 3)
    (hrI : chainRank G (P₁ ∩ P₂) = 2)
    (Pure₁ Pure₂ : Finset (Finset α))
    (hPure₁ : ∀ X ∈ Pure₁, X ∈ G ∧ P₁ ⊆ X ∧ ¬ P₂ ⊆ X)
    (hPure₂ : ∀ X ∈ Pure₂, X ∈ G ∧ P₂ ⊆ X ∧ ¬ P₁ ⊆ X)
    (hW : W ∈ G) (hEW : U \ (P₁ ∪ P₂) ⊆ W) :
    Pure₁.card * Pure₂.card * occurs G W ≤ G.card ^ 2 := by
  let _ := hW
  let SW := G.filter (W ⊆ ·)
  let M := P₁ ∪ P₂
  let E' := U \ M
  have hI_mem : P₁ ∩ P₂ ∈ G := h.closed hP₁ hP₂
  have htrace₁ : ∀ X ∈ Pure₁, X ∩ M = P₁ := by
    intro X hX
    obtain ⟨hXG, hP1X, hnotP2⟩ := hPure₁ X hX
    have hXP2 : X ∩ P₂ = P₁ ∩ P₂ := by
      have hmem : X ∩ P₂ ∈ G := h.closed hXG hP₂
      have hsub1 : P₁ ∩ P₂ ⊆ X ∩ P₂ := subset_inter (inter_subset_left.trans hP1X) inter_subset_right
      rcases rank_gap_forces_equal G (chainRank G) h.mono hI_mem hmem hP₂ hsub1 inter_subset_right
          (by omega) with hEq | hEq
      · exact hEq
      · exact False.elim (hnotP2 (hEq ▸ inter_subset_left))
    ext z
    simp only [M, mem_inter, mem_union]
    constructor
    · rintro ⟨hzX, hz1 | hz2⟩
      · exact hz1
      · exact (mem_inter.1 (hXP2 ▸ mem_inter.2 ⟨hzX, hz2⟩)).1
    · intro hz1
      exact ⟨hP1X hz1, Or.inl hz1⟩
  have htrace₂ : ∀ X ∈ Pure₂, X ∩ M = P₂ := by
    intro X hX
    obtain ⟨hXG, hP2X, hnotP1⟩ := hPure₂ X hX
    have hXP1 : X ∩ P₁ = P₁ ∩ P₂ := by
      have hmem : X ∩ P₁ ∈ G := h.closed hXG hP₁
      have hsub1 : P₁ ∩ P₂ ⊆ X ∩ P₁ := subset_inter (inter_subset_right.trans hP2X) inter_subset_left
      rcases rank_gap_forces_equal G (chainRank G) h.mono hI_mem hmem hP₁ hsub1 inter_subset_right
          (by omega) with hEq | hEq
      · exact hEq
      · exact False.elim (hnotP1 (hEq ▸ inter_subset_left))
    ext z
    simp only [M, mem_inter, mem_union]
    constructor
    · rintro ⟨hzX, hz1 | hz2⟩
      · exact (mem_inter.1 (hXP1 ▸ mem_inter.2 ⟨hzX, hz1⟩)).2
      · exact hz2
    · intro hz2
      exact ⟨hP2X hz2, Or.inr hz2⟩
  let dom := (Pure₁ ×ˢ Pure₂) ×ˢ SW
  let cod := G ×ˢ G
  let f : (Finset α × Finset α) × Finset α → Finset α × Finset α :=
    fun t => (t.1.1 ∩ t.2, t.1.2 ∩ t.2)
  have hmaps : Set.MapsTo f (dom : Set _) (cod : Set _) := by
    intro t ht
    obtain ⟨h12, hY⟩ := mem_product.1 (mem_coe.1 ht)
    obtain ⟨hX1, hX2⟩ := mem_product.1 h12
    exact mem_coe.2 (mem_product.2 ⟨h.closed (hPure₁ _ hX1).1 (mem_filter.1 hY).1,
      h.closed (hPure₂ _ hX2).1 (mem_filter.1 hY).1⟩)
  have hinj : Set.InjOn f (dom : Set _) := by
    intro a ha b hb hEq
    obtain ⟨ha12, haY⟩ := mem_product.1 (mem_coe.1 ha)
    obtain ⟨ha1, ha2⟩ := mem_product.1 ha12
    obtain ⟨hb12, hbY⟩ := mem_product.1 (mem_coe.1 hb)
    obtain ⟨hb1, hb2⟩ := mem_product.1 hb12
    have h1 : a.1.1 ∩ a.2 = b.1.1 ∩ b.2 := congrArg Prod.fst hEq
    have h2 : a.1.2 ∩ a.2 = b.1.2 ∩ b.2 := congrArg Prod.snd hEq
    have reconX1 : ∀ X ∈ Pure₁, ∀ Y ∈ SW, X = P₁ ∪ ((X ∩ Y) ∩ E') := by
      intro X hX Y hY
      have hEY : E' ⊆ Y := hEW.trans (mem_filter.1 hY).2
      have hXU : X ⊆ U := h.subset X (hPure₁ X hX).1
      ext z; simp only [mem_union, mem_inter]
      constructor
      · intro hzX
        by_cases hzM : z ∈ M
        · exact Or.inl (htrace₁ X hX ▸ mem_inter.2 ⟨hzX, hzM⟩)
        · have hzE : z ∈ E' := mem_sdiff.2 ⟨hXU hzX, hzM⟩
          exact Or.inr ⟨⟨hzX, hEY hzE⟩, hzE⟩
      · rintro (hz1 | ⟨⟨hzX, _⟩, _⟩)
        · exact (hPure₁ X hX).2.1 hz1
        · exact hzX
    have reconX2 : ∀ X ∈ Pure₂, ∀ Y ∈ SW, X = P₂ ∪ ((X ∩ Y) ∩ E') := by
      intro X hX Y hY
      have hEY : E' ⊆ Y := hEW.trans (mem_filter.1 hY).2
      have hXU : X ⊆ U := h.subset X (hPure₂ X hX).1
      ext z; simp only [mem_union, mem_inter]
      constructor
      · intro hzX
        by_cases hzM : z ∈ M
        · exact Or.inl (htrace₂ X hX ▸ mem_inter.2 ⟨hzX, hzM⟩)
        · have hzE : z ∈ E' := mem_sdiff.2 ⟨hXU hzX, hzM⟩
          exact Or.inr ⟨⟨hzX, hEY hzE⟩, hzE⟩
      · rintro (hz2 | ⟨⟨hzX, _⟩, _⟩)
        · exact (hPure₂ X hX).2.1 hz2
        · exact hzX
    have reconY : ∀ X₁ ∈ Pure₁, ∀ X₂ ∈ Pure₂, ∀ Y ∈ SW,
        Y = E' ∪ ((X₁ ∩ Y) ∩ P₁) ∪ ((X₂ ∩ Y) ∩ P₂) := by
      intro X₁ hX₁ X₂ hX₂ Y hY
      have hEY : E' ⊆ Y := hEW.trans (mem_filter.1 hY).2
      have hYU : Y ⊆ U := h.subset Y (mem_filter.1 hY).1
      ext z; simp only [mem_union, mem_inter]
      constructor
      · intro hzY
        by_cases hz1 : z ∈ P₁
        · exact Or.inl (Or.inr ⟨⟨(hPure₁ X₁ hX₁).2.1 hz1, hzY⟩, hz1⟩)
        · by_cases hz2 : z ∈ P₂
          · exact Or.inr ⟨⟨(hPure₂ X₂ hX₂).2.1 hz2, hzY⟩, hz2⟩
          · exact Or.inl (Or.inl (mem_sdiff.2 ⟨hYU hzY, by simp [M, hz1, hz2]⟩))
      · rintro ((hzE | ⟨⟨_, hzY⟩, _⟩) | ⟨⟨_, hzY⟩, _⟩)
        · exact hEY hzE
        · exact hzY
        · exact hzY
    have e1 : a.1.1 = b.1.1 := by rw [reconX1 _ ha1 _ haY, reconX1 _ hb1 _ hbY, h1]
    have e2 : a.1.2 = b.1.2 := by rw [reconX2 _ ha2 _ haY, reconX2 _ hb2 _ hbY, h2]
    have eY : a.2 = b.2 := by
      rw [reconY _ ha1 _ ha2 _ haY, reconY _ hb1 _ hb2 _ hbY, h1, h2]
    exact Prod.ext (Prod.ext e1 e2) eY
  have hcard := card_le_card_of_injOn f hmaps hinj
  simp only [dom, cod, card_product] at hcard
  change Pure₁.card * Pure₂.card * occurs G W ≤ G.card * G.card at hcard
  simpa [sq] using hcard

/-- Three-plane simultaneous tuple recovery injection. -/
theorem tuple_injection_three
    {G : Finset (Finset α)} {U P₁ P₂ P₃ W : Finset α}
    (h : Normalized G U (chainRank G))
    (hP₁ : P₁ ∈ G) (hr₁ : chainRank G P₁ = 3)
    (hP₂ : P₂ ∈ G) (hr₂ : chainRank G P₂ = 3)
    (hP₃ : P₃ ∈ G) (hr₃ : chainRank G P₃ = 3)
    (hr12 : chainRank G (P₁ ∩ P₂) = 2)
    (hr13 : chainRank G (P₁ ∩ P₃) = 2)
    (hr23 : chainRank G (P₂ ∩ P₃) = 2)
    (Pure₁ Pure₂ Pure₃ : Finset (Finset α))
    (hPure₁ : ∀ X ∈ Pure₁, X ∈ G ∧ P₁ ⊆ X ∧ ¬ P₂ ⊆ X ∧ ¬ P₃ ⊆ X)
    (hPure₂ : ∀ X ∈ Pure₂, X ∈ G ∧ P₂ ⊆ X ∧ ¬ P₁ ⊆ X ∧ ¬ P₃ ⊆ X)
    (hPure₃ : ∀ X ∈ Pure₃, X ∈ G ∧ P₃ ⊆ X ∧ ¬ P₁ ⊆ X ∧ ¬ P₂ ⊆ X)
    (hW : W ∈ G) (hEW : U \ (P₁ ∪ P₂ ∪ P₃) ⊆ W) :
    Pure₁.card * Pure₂.card * Pure₃.card * occurs G W ≤ G.card ^ 3 := by
  let _ := hW
  let SW := G.filter (W ⊆ ·)
  let M := P₁ ∪ P₂ ∪ P₃
  let E' := U \ M
  have htrace_aux : ∀ {P Q X : Finset α}, P ∈ G → Q ∈ G → X ∈ G →
      chainRank G Q = 3 → chainRank G (P ∩ Q) = 2 → P ⊆ X → ¬ Q ⊆ X → X ∩ Q = P ∩ Q := by
    intro P Q X hP hQ hX hrQ hrPQ hPX hnotQ
    have hPQ : P ∩ Q ∈ G := h.closed hP hQ
    have hXQ : X ∩ Q ∈ G := h.closed hX hQ
    have hsub : P ∩ Q ⊆ X ∩ Q := subset_inter (inter_subset_left.trans hPX) inter_subset_right
    rcases rank_gap_forces_equal G (chainRank G) h.mono hPQ hXQ hQ hsub inter_subset_right
        (by omega) with hEq | hEq
    · exact hEq
    · exact False.elim (hnotQ (hEq ▸ inter_subset_left))
  have htr1 : ∀ X ∈ Pure₁, X ∩ M = P₁ := by
    intro X hX
    obtain ⟨hXG, h1, hnot2, hnot3⟩ := hPure₁ X hX
    have e2 := htrace_aux hP₁ hP₂ hXG hr₂ hr12 h1 hnot2
    have e3 := htrace_aux hP₁ hP₃ hXG hr₃ hr13 h1 hnot3
    ext z; simp only [M, mem_inter, mem_union]
    constructor
    · rintro ⟨hzX, (hz1 | hz2) | hz3⟩
      · exact hz1
      · exact (mem_inter.1 (e2 ▸ mem_inter.2 ⟨hzX, hz2⟩)).1
      · exact (mem_inter.1 (e3 ▸ mem_inter.2 ⟨hzX, hz3⟩)).1
    · intro hz1; exact ⟨h1 hz1, Or.inl (Or.inl hz1)⟩
  have htr2 : ∀ X ∈ Pure₂, X ∩ M = P₂ := by
    intro X hX
    obtain ⟨hXG, h2, hnot1, hnot3⟩ := hPure₂ X hX
    have hr21 : chainRank G (P₂ ∩ P₁) = 2 := by rw [inter_comm]; exact hr12
    have e1 := htrace_aux hP₂ hP₁ hXG hr₁ hr21 h2 hnot1
    have e3 := htrace_aux hP₂ hP₃ hXG hr₃ hr23 h2 hnot3
    ext z; simp only [M, mem_inter, mem_union]
    constructor
    · rintro ⟨hzX, (hz1 | hz2) | hz3⟩
      · exact (mem_inter.1 (e1 ▸ mem_inter.2 ⟨hzX, hz1⟩)).1
      · exact hz2
      · exact (mem_inter.1 (e3 ▸ mem_inter.2 ⟨hzX, hz3⟩)).1
    · intro hz2; exact ⟨h2 hz2, Or.inl (Or.inr hz2)⟩
  have htr3 : ∀ X ∈ Pure₃, X ∩ M = P₃ := by
    intro X hX
    obtain ⟨hXG, h3, hnot1, hnot2⟩ := hPure₃ X hX
    have hr31 : chainRank G (P₃ ∩ P₁) = 2 := by rw [inter_comm]; exact hr13
    have hr32 : chainRank G (P₃ ∩ P₂) = 2 := by rw [inter_comm]; exact hr23
    have e1 := htrace_aux hP₃ hP₁ hXG hr₁ hr31 h3 hnot1
    have e2 := htrace_aux hP₃ hP₂ hXG hr₂ hr32 h3 hnot2
    ext z; simp only [M, mem_inter, mem_union]
    constructor
    · rintro ⟨hzX, (hz1 | hz2) | hz3⟩
      · exact (mem_inter.1 (e1 ▸ mem_inter.2 ⟨hzX, hz1⟩)).1
      · exact (mem_inter.1 (e2 ▸ mem_inter.2 ⟨hzX, hz2⟩)).1
      · exact hz3
    · intro hz3; exact ⟨h3 hz3, Or.inr hz3⟩
  let dom := ((Pure₁ ×ˢ Pure₂) ×ˢ Pure₃) ×ˢ SW
  let cod := (G ×ˢ G) ×ˢ G
  let f : ((Finset α × Finset α) × Finset α) × Finset α → (Finset α × Finset α) × Finset α :=
    fun t => ((t.1.1.1 ∩ t.2, t.1.1.2 ∩ t.2), t.1.2 ∩ t.2)
  have hmaps : Set.MapsTo f (dom : Set _) (cod : Set _) := by
    intro t ht
    obtain ⟨h123, hY⟩ := mem_product.1 (mem_coe.1 ht)
    obtain ⟨h12, hX3⟩ := mem_product.1 h123
    obtain ⟨hX1, hX2⟩ := mem_product.1 h12
    have hYG := (mem_filter.1 hY).1
    exact mem_coe.2 (mem_product.2 ⟨mem_product.2
      ⟨h.closed (hPure₁ _ hX1).1 hYG, h.closed (hPure₂ _ hX2).1 hYG⟩,
      h.closed (hPure₃ _ hX3).1 hYG⟩)
  have reconX : ∀ {P X Y : Finset α}, X ∈ G → P ⊆ X → X ∩ M = P → Y ∈ SW →
      X = P ∪ ((X ∩ Y) ∩ E') := by
    intro P X Y hXG hPX htr hY
    have hEY : E' ⊆ Y := hEW.trans (mem_filter.1 hY).2
    have hXU : X ⊆ U := h.subset X hXG
    ext z; simp only [mem_union, mem_inter]
    constructor
    · intro hzX
      by_cases hzM : z ∈ M
      · exact Or.inl (htr ▸ mem_inter.2 ⟨hzX, hzM⟩)
      · have hzE : z ∈ E' := mem_sdiff.2 ⟨hXU hzX, hzM⟩
        exact Or.inr ⟨⟨hzX, hEY hzE⟩, hzE⟩
    · rintro (hzP | ⟨⟨hzX, _⟩, _⟩)
      · exact hPX hzP
      · exact hzX
  have reconY : ∀ X₁ ∈ Pure₁, ∀ X₂ ∈ Pure₂, ∀ X₃ ∈ Pure₃, ∀ Y ∈ SW,
      Y = E' ∪ ((X₁ ∩ Y) ∩ P₁) ∪ ((X₂ ∩ Y) ∩ P₂) ∪ ((X₃ ∩ Y) ∩ P₃) := by
    intro X₁ hX₁ X₂ hX₂ X₃ hX₃ Y hY
    have hEY : E' ⊆ Y := hEW.trans (mem_filter.1 hY).2
    have hYU : Y ⊆ U := h.subset Y (mem_filter.1 hY).1
    ext z; simp only [mem_union, mem_inter]
    constructor
    · intro hzY
      by_cases hz1 : z ∈ P₁
      · exact Or.inl (Or.inl (Or.inr ⟨⟨(hPure₁ X₁ hX₁).2.1 hz1, hzY⟩, hz1⟩))
      · by_cases hz2 : z ∈ P₂
        · exact Or.inl (Or.inr ⟨⟨(hPure₂ X₂ hX₂).2.1 hz2, hzY⟩, hz2⟩)
        · by_cases hz3 : z ∈ P₃
          · exact Or.inr ⟨⟨(hPure₃ X₃ hX₃).2.1 hz3, hzY⟩, hz3⟩
          · exact Or.inl (Or.inl (Or.inl (mem_sdiff.2 ⟨hYU hzY, by simp [M, hz1, hz2, hz3]⟩)))
    · rintro (((hzE | ⟨⟨_, hzY⟩, _⟩) | ⟨⟨_, hzY⟩, _⟩) | ⟨⟨_, hzY⟩, _⟩)
      · exact hEY hzE
      · exact hzY
      · exact hzY
      · exact hzY
  have hinj : Set.InjOn f (dom : Set _) := by
    intro a ha b hb hEq
    obtain ⟨ha123, haY⟩ := mem_product.1 (mem_coe.1 ha)
    obtain ⟨ha12, ha3⟩ := mem_product.1 ha123
    obtain ⟨ha1, ha2⟩ := mem_product.1 ha12
    obtain ⟨hb123, hbY⟩ := mem_product.1 (mem_coe.1 hb)
    obtain ⟨hb12, hb3⟩ := mem_product.1 hb123
    obtain ⟨hb1, hb2⟩ := mem_product.1 hb12
    have h1 : a.1.1.1 ∩ a.2 = b.1.1.1 ∩ b.2 := congrArg (fun p => p.1.1) hEq
    have h2 : a.1.1.2 ∩ a.2 = b.1.1.2 ∩ b.2 := congrArg (fun p => p.1.2) hEq
    have h3 : a.1.2 ∩ a.2 = b.1.2 ∩ b.2 := congrArg Prod.snd hEq
    have e1 : a.1.1.1 = b.1.1.1 := by
      rw [reconX (hPure₁ _ ha1).1 (hPure₁ _ ha1).2.1 (htr1 _ ha1) haY,
          reconX (hPure₁ _ hb1).1 (hPure₁ _ hb1).2.1 (htr1 _ hb1) hbY, h1]
    have e2 : a.1.1.2 = b.1.1.2 := by
      rw [reconX (hPure₂ _ ha2).1 (hPure₂ _ ha2).2.1 (htr2 _ ha2) haY,
          reconX (hPure₂ _ hb2).1 (hPure₂ _ hb2).2.1 (htr2 _ hb2) hbY, h2]
    have e3 : a.1.2 = b.1.2 := by
      rw [reconX (hPure₃ _ ha3).1 (hPure₃ _ ha3).2.1 (htr3 _ ha3) haY,
          reconX (hPure₃ _ hb3).1 (hPure₃ _ hb3).2.1 (htr3 _ hb3) hbY, h3]
    have eY : a.2 = b.2 := by
      rw [reconY _ ha1 _ ha2 _ ha3 _ haY, reconY _ hb1 _ hb2 _ hb3 _ hbY, h1, h2, h3]
    exact Prod.ext (Prod.ext (Prod.ext e1 e2) e3) eY
  have hcard := card_le_card_of_injOn f hmaps hinj
  simp only [dom, cod, card_product] at hcard
  change Pure₁.card * Pure₂.card * Pure₃.card * occurs G W ≤ G.card * G.card * G.card at hcard
  have hcube : G.card * G.card * G.card = G.card ^ 3 := by ring
  exact hcard.trans_eq hcube

/-- Three-term product lower bound: if `p₁ + p₂ + p₃ > 0.81 t`, each `p_i ≥ 0.02 t`, and
each `p_i < 0.69 t`, then `p₁ * p₂ * p₃ > 0.000828 * t^3`. -/
theorem three_pure_product_lower {p₁ p₂ p₃ t : ℝ} (ht : 0 < t)
    (hsum : (81 / 100 : ℝ) * t < p₁ + p₂ + p₃)
    (hlo1 : (2 / 100 : ℝ) * t ≤ p₁) (hlo2 : (2 / 100 : ℝ) * t ≤ p₂) (hlo3 : (2 / 100 : ℝ) * t ≤ p₃)
    (hhi1 : p₁ < (69 / 100 : ℝ) * t) (hhi2 : p₂ < (69 / 100 : ℝ) * t) (hhi3 : p₃ < (69 / 100 : ℝ) * t) :
    (828 / 1000000 : ℝ) * t ^ 3 < p₁ * p₂ * p₃ := by
  have sorted : ∀ {a b c : ℝ}, a ≤ b → b ≤ c → (81 / 100 : ℝ) * t < a + b + c →
      (2 / 100 : ℝ) * t ≤ a → c < (69 / 100 : ℝ) * t →
      (828 / 1000000 : ℝ) * t ^ 3 < a * b * c := by
    intro a b c hab hbc hs ha hc
    by_cases ha6 : a ≤ (6 / 100 : ℝ) * t
    · have hb6 : (6 / 100 : ℝ) * t < b := by linarith
      have hbc_prod : (414 / 10000 : ℝ) * t ^ 2 < b * c := by
        have h1 : (75 / 100 * t - c) * c < b * c := by nlinarith
        have h2 : (414 / 10000 : ℝ) * t ^ 2 ≤ (75 / 100 * t - c) * c := by
          have : (75 / 100 * t - c) * c - (414 / 10000) * t ^ 2 =
              (c - 6 / 100 * t) * (69 / 100 * t - c) := by ring
          have hnn : 0 ≤ (c - 6 / 100 * t) * (69 / 100 * t - c) := by nlinarith
          linarith
        linarith
      nlinarith
    · push Not at ha6
      have hc27 : (27 / 100 : ℝ) * t < c := by linarith
      have hb6 : (6 / 100 : ℝ) * t < b := by linarith
      have h1 : (36 / 10000 : ℝ) * t ^ 2 < a * b := by nlinarith
      have h2 : (972 / 1000000 : ℝ) * t ^ 3 < a * b * c := by nlinarith
      have ht3 : 0 < t ^ 3 := by positivity
      linarith
  rcases le_total p₁ p₂ with h12 | h21
  · rcases le_total p₂ p₃ with h23 | h32
    · exact sorted h12 h23 hsum hlo1 hhi3
    · rcases le_total p₁ p₃ with h13 | h31
      · simpa [mul_assoc, mul_comm, mul_left_comm] using sorted h13 h32 (by linarith) hlo1 hhi2
      · simpa [mul_assoc, mul_comm, mul_left_comm] using sorted h31 h12 (by linarith) hlo3 hhi2
  · rcases le_total p₁ p₃ with h13 | h31
    · simpa [mul_assoc, mul_comm, mul_left_comm] using sorted h21 h13 (by linarith) hlo2 hhi3
    · rcases le_total p₂ p₃ with h23 | h32
      · simpa [mul_assoc, mul_comm, mul_left_comm] using sorted h23 h31 (by linarith) hlo2 hhi1
      · simpa [mul_assoc, mul_comm, mul_left_comm] using sorted h32 h21 (by linarith) hlo3 hhi1

/-- Two-term product lower bound: if `p₁ + p₂ > 0.77 t` and both `< 0.69 t`, then
`p₁ * p₂ > 0.0552 * t^2`. -/
theorem two_pure_product_lower {p₁ p₂ t : ℝ} (ht : 0 < t)
    (hsum : (77 / 100 : ℝ) * t < p₁ + p₂)
    (hhi1 : p₁ < (69 / 100 : ℝ) * t) (hhi2 : p₂ < (69 / 100 : ℝ) * t) :
    (552 / 10000 : ℝ) * t ^ 2 < p₁ * p₂ := by
  have hlo1 : (8 / 100 : ℝ) * t < p₁ := by linarith
  have h1 : (77 / 100 * t - p₁) * p₁ < p₂ * p₁ := by nlinarith
  have h2 : (552 / 10000 : ℝ) * t ^ 2 ≤ (77 / 100 * t - p₁) * p₁ := by
    have : (77 / 100 * t - p₁) * p₁ - (552 / 10000) * t ^ 2 =
        (p₁ - 8 / 100 * t) * (69 / 100 * t - p₁) := by ring
    have hnn : 0 ≤ (p₁ - 8 / 100 * t) * (69 / 100 * t - p₁) := by nlinarith
    linarith
  linarith

/-- Greedy exterior closure from retained rank-3 planes: given a nonempty collection `𝒮'` of
rank-3 planes in `G` with union `A'set`, if `c_bound ≥ ∑ P ∈ 𝒮', (|U| - |P|)` and
`|U| < 3 |A'set| - 2 t - 4 c_bound`, then there exists `W ∈ G` containing `U \ ⋃ 𝒮'` with
`|U| < occurs G W`. -/
theorem retained_planes_greedy_closure
    {G : Finset (Finset α)} {U : Finset α} {t c_bound : ℕ}
    (hnorm : Normalized G U (chainRank G))
    (hGcard : G.card = 2 * t) (hUt : U.card < 2 * t)
    (ht_freq : ∀ x ∈ U, t ≤ pointOccurs G x)
    (𝒮' : Finset (Finset α))
    (h𝒮' : ∀ P ∈ 𝒮', P ∈ G ∧ chainRank G P = 3)
    (hc_le : (∑ P ∈ 𝒮', (U.card - P.card)) ≤ c_bound)
    (hres_gt : (U.card : ℝ) <
      3 * ((G.filter (fun X => ∃ P ∈ 𝒮', P ⊆ X)).card : ℝ) - 2 * (t : ℝ) - 4 * (c_bound : ℝ)) :
    ∃ W ∈ G, U \ 𝒮'.biUnion id ⊆ W ∧ U.card < occurs G W := by
  classical
  let A'set := G.filter (fun X => ∃ P ∈ 𝒮', P ⊆ X)
  let Res := G.filter (fun X => ∀ P ∈ 𝒮', ¬ P ⊆ X)
  let M := 𝒮'.biUnion id
  let E' := U \ M
  have hRes_card : A'set.card + Res.card = 2 * t := by
    have hp := filter_partition G (fun X => ∃ P ∈ 𝒮', P ⊆ X)
    have hnot : G.filter (fun X => ¬ ∃ P ∈ 𝒮', P ⊆ X) = Res := by
      ext X; simp only [Res, mem_filter]; push Not; rfl
    rw [hnot, hGcard] at hp
    exact hp
  have hy_in_A' : ∀ y ∈ E', (A'set.filter (y ∈ ·)).card ≤ c_bound := by
    intro y hyE'
    have hyM : y ∉ M := (mem_sdiff.1 hyE').2
    have hsub : A'set.filter (y ∈ ·) ⊆ 𝒮'.biUnion (fun P => G.filter (fun X => P ⊆ X ∧ y ∈ X)) := by
      intro X hX
      obtain ⟨hXA', hyX⟩ := mem_filter.1 hX
      obtain ⟨hXG, P, hP𝒮', hPX⟩ := mem_filter.1 hXA'
      exact mem_biUnion.2 ⟨P, hP𝒮', mem_filter.2 ⟨hXG, hPX, hyX⟩⟩
    calc (A'set.filter (y ∈ ·)).card
        ≤ (𝒮'.biUnion (fun P => G.filter (fun X => P ⊆ X ∧ y ∈ X))).card := card_le_card hsub
      _ ≤ ∑ P ∈ 𝒮', (G.filter (fun X => P ⊆ X ∧ y ∈ X)).card := card_biUnion_le
      _ ≤ ∑ P ∈ 𝒮', (U.card - P.card) := by
          refine sum_le_sum fun P hP𝒮' => ?_
          obtain ⟨hPG, hrP⟩ := h𝒮' P hP𝒮'
          have hyP : y ∉ P := fun hyP => hyM (mem_biUnion.2 ⟨P, hP𝒮', hyP⟩)
          by_cases hex : ∃ X ∈ G, insert y P ⊆ X
          · obtain ⟨C, hCG, hsubC, hleast⟩ := least_of_closed G hnorm.closed (insert y P) hex
            have hPC : P ⊆ C := (subset_insert y P).trans hsubC
            have hssub : P ⊂ C := Finset.ssubset_iff_subset_ne.2
              ⟨hPC, fun hEq => hyP (hEq ▸ hsubC (mem_insert_self y P))⟩
            have hrC : 4 ≤ chainRank G C := by have := hnorm.mono hPG hCG hssub; omega
            have hcap := card_fiber_le_of_rank_four G (G.filter (C ⊆ ·)) hnorm.closed
              (chainRank G) hnorm.mono hnorm.top hCG hrC (E := U \ C)
              (fun X hX => ⟨(mem_filter.1 hX).1, (mem_filter.1 hX).2,
                sdiff_subset_sdiff (hnorm.subset X (mem_filter.1 hX).1) Subset.rfl⟩)
            have hCge : P.card + 1 ≤ C.card := by
              have := card_le_card hsubC
              rwa [card_insert_of_notMem hyP] at this
            have hCU : C.card ≤ U.card := card_le_card (hnorm.subset C hCG)
            have hUC : (U \ C).card = U.card - C.card := card_sdiff_of_subset (hnorm.subset C hCG)
            have hsubF : G.filter (fun X => P ⊆ X ∧ y ∈ X) ⊆ G.filter (C ⊆ ·) := fun X hX =>
              mem_filter.2 ⟨(mem_filter.1 hX).1, hleast X (mem_filter.1 hX).1
                (insert_subset_iff.2 ⟨(mem_filter.1 hX).2.2, (mem_filter.1 hX).2.1⟩)⟩
            have hle1 := card_le_card hsubF
            omega
          · push Not at hex
            have : (G.filter (fun X => P ⊆ X ∧ y ∈ X)).card = 0 := by
              rw [card_eq_zero, filter_eq_empty_iff]
              intro X hXG ⟨hPX, hyX⟩
              exact hex X hXG (insert_subset_iff.2 ⟨hyX, hPX⟩)
            omega
      _ ≤ c_bound := hc_le
  have hmiss_y : ∀ y ∈ E', (Res.filter (y ∉ ·)).card + t ≤ Res.card + c_bound := by
    intro y hyE'
    have hyU : y ∈ U := (mem_sdiff.1 hyE').1
    have htot := ht_freq y hyU
    have hpart_y : (A'set.filter (y ∈ ·)).card + (Res.filter (y ∈ ·)).card = pointOccurs G y := by
      have hdisj : Disjoint (A'set.filter (y ∈ ·)) (Res.filter (y ∈ ·)) := by
        rw [disjoint_left]
        intro X h1 h2
        obtain ⟨_, P, hP, hPX⟩ := mem_filter.1 (mem_filter.1 h1).1
        exact (mem_filter.1 (mem_filter.1 h2).1).2 P hP hPX
      have hunion : A'set.filter (y ∈ ·) ∪ Res.filter (y ∈ ·) = G.filter (y ∈ ·) := by
        ext X; simp only [A'set, Res, mem_union, mem_filter]
        constructor
        · rintro (⟨⟨hXG, _⟩, hyX⟩ | ⟨⟨hXG, _⟩, hyX⟩) <;> exact ⟨hXG, hyX⟩
        · rintro ⟨hXG, hyX⟩
          by_cases hE : ∃ P ∈ 𝒮', P ⊆ X
          · exact Or.inl ⟨⟨hXG, hE⟩, hyX⟩
          · push Not at hE; exact Or.inr ⟨⟨hXG, hE⟩, hyX⟩
      rw [← card_union_of_disjoint hdisj, hunion]; rfl
    have hRes_part := filter_partition Res (y ∈ ·)
    have hA'y := hy_in_A' y hyE'
    omega
  have hoccS : ∀ S ⊆ E', 1 ≤ S.card → S.card ≤ 4 → U.card < occurs G S := by
    intro S hSE' hS1 hS4
    have hmiss_sum : (Res.filter (fun X => ¬ S ⊆ X)).card ≤ ∑ y ∈ S, (Res.filter (y ∉ ·)).card := by
      have hsub : Res.filter (fun X => ¬ S ⊆ X) ⊆ S.biUnion (fun y => Res.filter (y ∉ ·)) := by
        intro X hX
        obtain ⟨hXR, hnot⟩ := mem_filter.1 hX
        obtain ⟨y, hyS, hyX⟩ := not_subset.1 hnot
        exact mem_biUnion.2 ⟨y, hyS, mem_filter.2 ⟨hXR, hyX⟩⟩
      exact (card_le_card hsub).trans card_biUnion_le
    have hRes_split := filter_partition Res (S ⊆ ·)
    have hRes_le : (Res.filter (S ⊆ ·)).card ≤ occurs G S :=
      card_le_card (filter_subset_filter _ (filter_subset _ _))
    have hmiss_r : ∀ y ∈ S, ((Res.filter (y ∉ ·)).card : ℝ) ≤
        (Res.card : ℝ) - (t : ℝ) + (c_bound : ℝ) := by
      intro y hyS
      have := hmiss_y y (hSE' hyS)
      have : ((Res.filter (y ∉ ·)).card : ℝ) + (t : ℝ) ≤ (Res.card : ℝ) + (c_bound : ℝ) := by
        exact_mod_cast this
      linarith
    have hgap_nn : 0 ≤ (Res.card : ℝ) - (t : ℝ) + (c_bound : ℝ) := by
      obtain ⟨y₀, hy₀S⟩ := card_pos.1 (by omega : 0 < S.card)
      have := hmiss_r y₀ hy₀S
      linarith [Nat.cast_nonneg (α := ℝ) (Res.filter (y₀ ∉ ·)).card]
    have hsum_r : ((Res.filter (fun X => ¬ S ⊆ X)).card : ℝ) ≤
        4 * ((Res.card : ℝ) - (t : ℝ) + (c_bound : ℝ)) := by
      have h1 : ((Res.filter (fun X => ¬ S ⊆ X)).card : ℝ) ≤
          ∑ y ∈ S, ((Res.filter (y ∉ ·)).card : ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast hmiss_sum
      have h2 : ∑ y ∈ S, ((Res.filter (y ∉ ·)).card : ℝ) ≤
          (S.card : ℝ) * ((Res.card : ℝ) - (t : ℝ) + (c_bound : ℝ)) := by
        calc ∑ y ∈ S, ((Res.filter (y ∉ ·)).card : ℝ)
            ≤ ∑ _y ∈ S, ((Res.card : ℝ) - (t : ℝ) + (c_bound : ℝ)) := sum_le_sum hmiss_r
          _ = (S.card : ℝ) * ((Res.card : ℝ) - (t : ℝ) + (c_bound : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      have hS4r : (S.card : ℝ) ≤ 4 := by exact_mod_cast hS4
      nlinarith
    have hRes_r : (A'set.card : ℝ) + (Res.card : ℝ) = 2 * (t : ℝ) := by exact_mod_cast hRes_card
    have hSp_r : ((Res.filter (S ⊆ ·)).card : ℝ) + ((Res.filter (fun X => ¬ S ⊆ X)).card : ℝ) =
        (Res.card : ℝ) := by exact_mod_cast hRes_split
    have hocc_r : ((Res.filter (S ⊆ ·)).card : ℝ) ≤ (occurs G S : ℝ) := by exact_mod_cast hRes_le
    have hgt_r : (U.card : ℝ) < (occurs G S : ℝ) := by linarith
    exact_mod_cast hgt_r
  obtain ⟨W, hWG, hEW, _, S, hSE', _, hWleast⟩ := greedy_closure_rank_le_three hnorm hoccS
  have hWocc : U.card < occurs G W := by
    rcases Nat.eq_zero_or_pos S.card with hS0 | hSpos
    · have hSempty : S = ∅ := card_eq_zero.1 hS0
      have hW0 : W = ∅ := subset_empty.1 (hWleast ∅ hnorm.zero (by simp [hSempty]))
      have : occurs G W = 2 * t := by rw [hW0]; unfold occurs; simp [hGcard]
      omega
    · have hEq : occurs G W = occurs G S := by
        unfold occurs; congr 1; ext X; simp only [mem_filter]
        exact ⟨fun ⟨hX, hWX⟩ => ⟨hX, (hSE'.trans hEW).trans hWX⟩, fun ⟨hX, hSX⟩ => ⟨hX, hWleast X hX hSX⟩⟩
      rw [hEq]
      exact hoccS S hSE' hSpos (by omega)
  exact ⟨W, hWG, hEW, hWocc⟩

/-- Normalized form of `noncoplanar_triple_excluded`: clean, modular, fast. -/
theorem noncoplanar_triple_excluded_norm
    {G : Finset (Finset α)} {U H₁ H₂ H₃ : Finset α} {t : ℕ}
    (hnorm : Normalized G U (chainRank G))
    (hGcard : G.card = 2 * t)
    (ht_freq : ∀ x ∈ U, t ≤ pointOccurs G x)
    (hn : 23000 ≤ U.card) (ht19 : 19 * U.card < t)
    (hcap69 : ∀ P ∈ G, chainRank G P = 3 → (occurs G P : ℝ) < (69 / 100 : ℝ) * (t : ℝ))
    (hH₁ : H₁ ∈ G) (hr₁ : chainRank G H₁ = 2) (hk₁ : 3 ≤ H₁.card) (hs₁ : ∀ x ∈ H₁, {x} ∈ G)
    (hH₂ : H₂ ∈ G) (hr₂ : chainRank G H₂ = 2) (hk₂ : 3 ≤ H₂.card) (hs₂ : ∀ x ∈ H₂, {x} ∈ G)
    (hH₃ : H₃ ∈ G) (hr₃ : chainRank G H₃ = 2) (hk₃ : 3 ≤ H₃.card) (hs₃ : ∀ x ∈ H₃, {x} ∈ G)
    (hne12 : H₁ ≠ H₂) (hne13 : H₁ ≠ H₃) (hne23 : H₂ ≠ H₃)
    (hnoncop : ∀ P ∈ G, chainRank G P = 3 → ¬ (H₁ ⊆ P ∧ H₂ ⊆ P ∧ H₃ ⊆ P))
    {lam B_sum : ℝ}
    (hlam : 1 / ((H₁.card - 1 : ℕ) : ℝ) + 1 / ((H₂.card - 1 : ℕ) : ℝ) +
      1 / ((H₃.card - 1 : ℕ) : ℝ) ≤ lam)
    (hBsum : ∀ P₁₂ P₁₃ P₂₃ : Finset α,
      P₁₂ ∈ G → chainRank G P₁₂ = 3 → H₁ ⊆ P₁₂ → H₂ ⊆ P₁₂ →
      P₁₃ ∈ G → chainRank G P₁₃ = 3 → H₁ ⊆ P₁₃ → H₃ ⊆ P₁₃ →
      P₂₃ ∈ G → chainRank G P₂₃ = 3 → H₂ ⊆ P₂₃ → H₃ ⊆ P₂₃ →
      B_sum ≤ (P₁₂.card : ℝ) + (P₁₃.card : ℝ) + (P₂₃.card : ℝ))
    (h_res3 : (U.card : ℝ) < (1 - 3 * lam) * (t : ℝ) - 18 * (U.card : ℝ) + 4 * B_sum)
    (h_res2 : (U.card : ℝ) < (1 - 3 * lam - 12 / 100) * (t : ℝ) - 14 * (U.card : ℝ))
    (h_pure : (81 / 100 : ℝ) * (t : ℝ) < (1 - lam) * (t : ℝ) - 3 * (U.card : ℝ)) :
    False := by
  classical
  have hnr : (23000 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hn
  have htr : 19 * (U.card : ℝ) < (t : ℝ) := by exact_mod_cast ht19
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  -- Line occurrence lower bounds in `ℝ`.
  have line_lo : ∀ {H : Finset α}, H ∈ G → chainRank G H = 2 → 3 ≤ H.card →
      (∀ x ∈ H, {x} ∈ G) → (1 - 1 / ((H.card - 1 : ℕ) : ℝ)) * (t : ℝ) ≤ (occurs G H : ℝ) := by
    intro H hH hrH hk hsing
    have hnat := rank_two_occurs_lower_nat hnorm hH hrH hsing ht_freq
    rw [hGcard] at hnat
    have hoccle : occurs G H ≤ 2 * t := hGcard ▸ card_filter_le _ _
    have hk1 : 1 ≤ H.card := by omega
    have hden : (0 : ℝ) < ((H.card - 1 : ℕ) : ℝ) := by
      have : 0 < H.card - 1 := by omega
      exact_mod_cast this
    have hcast : ((H.card - 1 : ℕ) : ℝ) = (H.card : ℝ) - 1 := by
      simpa using (Nat.cast_sub hk1 : ((H.card - 1 : ℕ) : ℝ) = (H.card : ℝ) - (1 : ℕ))
    have h1 : H.card * t + occurs G H ≤ H.card * occurs G H + 2 * t := by omega
    have hr : (H.card : ℝ) * (t : ℝ) + (occurs G H : ℝ) ≤
        (H.card : ℝ) * (occurs G H : ℝ) + 2 * (t : ℝ) := by exact_mod_cast h1
    have hmul : ((H.card - 1 : ℕ) : ℝ) * ((t : ℝ) - (occurs G H : ℝ)) ≤ (t : ℝ) := by
      rw [hcast]; nlinarith
    have hdiv : (t : ℝ) - (occurs G H : ℝ) ≤ (t : ℝ) / ((H.card - 1 : ℕ) : ℝ) :=
      (le_div_iff₀ hden).2 (by linarith)
    have hrew : (1 - 1 / ((H.card - 1 : ℕ) : ℝ)) * (t : ℝ) = (t : ℝ) - (t : ℝ) / ((H.card - 1 : ℕ) : ℝ) := by
      ring
    linarith
  have hpair_sum : (1 - lam) * (t : ℝ) ≤
      (occurs G (H₁ ∪ H₂) : ℝ) + (occurs G (H₁ ∪ H₃) : ℝ) + (occurs G (H₂ ∪ H₃) : ℝ) := by
    have hpt : ∀ X ∈ G,
        (if H₁ ⊆ X then 1 else 0) + (if H₂ ⊆ X then 1 else 0) + (if H₃ ⊆ X then 1 else 0) ≤
        1 + (if H₁ ∪ H₂ ⊆ X then 1 else 0) + (if H₁ ∪ H₃ ⊆ X then 1 else 0) +
          (if H₂ ∪ H₃ ⊆ X then 1 else 0) := by
      intro X _
      simp only [union_subset_iff]
      by_cases c1 : H₁ ⊆ X <;> by_cases c2 : H₂ ⊆ X <;> by_cases c3 : H₃ ⊆ X <;> simp [c1, c2, c3]
    have hsum_nat := sum_le_sum hpt
    simp only [sum_add_distrib, ← card_filter, sum_const, smul_eq_mul, mul_one] at hsum_nat
    change occurs G H₁ + occurs G H₂ + occurs G H₃ ≤
      G.card + occurs G (H₁ ∪ H₂) + occurs G (H₁ ∪ H₃) + occurs G (H₂ ∪ H₃) at hsum_nat
    rw [hGcard] at hsum_nat
    have hsum_r : (occurs G H₁ : ℝ) + (occurs G H₂ : ℝ) + (occurs G H₃ : ℝ) ≤
        2 * (t : ℝ) + (occurs G (H₁ ∪ H₂) : ℝ) + (occurs G (H₁ ∪ H₃) : ℝ) +
          (occurs G (H₂ ∪ H₃) : ℝ) := by exact_mod_cast hsum_nat
    have l1 := line_lo hH₁ hr₁ hk₁ hs₁
    have l2 := line_lo hH₂ hr₂ hk₂ hs₂
    have l3 := line_lo hH₃ hr₃ hk₃ hs₃
    nlinarith
  -- Rank-≥4 container bound helper.
  have rank4_le_n : ∀ {S : Finset α}, (∀ C ∈ G, S ⊆ C → 4 ≤ chainRank G C) → occurs G S ≤ U.card := by
    intro S hS4
    by_cases hex : ∃ X ∈ G, S ⊆ X
    · obtain ⟨C, hCG, hSC, hleast⟩ := least_of_closed G hnorm.closed S hex
      have hr4 := hS4 C hCG hSC
      have hcap := card_fiber_le_of_rank_four G (G.filter (C ⊆ ·)) hnorm.closed
        (chainRank G) hnorm.mono hnorm.top hCG hr4 (E := U \ C)
        (fun X hX => ⟨(mem_filter.1 hX).1, (mem_filter.1 hX).2,
          sdiff_subset_sdiff (hnorm.subset X (mem_filter.1 hX).1) Subset.rfl⟩)
      have hCpos : 1 ≤ C.card := (by omega : 1 ≤ chainRank G C).trans chainRank_le_card
      have hCU : C.card ≤ U.card := card_le_card (hnorm.subset C hCG)
      have hUC : (U \ C).card = U.card - C.card := card_sdiff_of_subset (hnorm.subset C hCG)
      have hoccEq : occurs G S = occurs G C := by
        unfold occurs; congr 1; ext X; simp only [mem_filter]
        exact ⟨fun ⟨hX, h1⟩ => ⟨hX, hleast X hX h1⟩, fun ⟨hX, h1⟩ => ⟨hX, hSC.trans h1⟩⟩
      change occurs G C ≤ (U \ C).card + 1 at hcap
      omega
    · push Not at hex
      have : occurs G S = 0 := by
        unfold occurs; rw [card_eq_zero, filter_eq_empty_iff]
        exact fun X hX => hex X hX
      omega
  have triple_le_n : occurs G (H₁ ∪ H₂ ∪ H₃) ≤ U.card := by
    refine rank4_le_n fun C hCG hsub => ?_
    have h1C : H₁ ⊆ C := (subset_union_left.trans subset_union_left).trans hsub
    have h2C : H₂ ⊆ C := (subset_union_right.trans subset_union_left).trans hsub
    have h3C : H₃ ⊆ C := subset_union_right.trans hsub
    have hssub : H₁ ⊂ C := Finset.ssubset_iff_subset_ne.2 ⟨h1C, fun hEq => by
      have := hnorm.mono hH₂ hH₁ (Finset.ssubset_iff_subset_ne.2 ⟨hEq ▸ h2C, hne12.symm⟩)
      omega⟩
    have hr3 : 3 ≤ chainRank G C := by have := hnorm.mono hH₁ hCG hssub; omega
    by_contra hlt; exact hnoncop C hCG (by omega) ⟨h1C, h2C, h3C⟩
  -- Define the set `𝒮` of existing rank-3 pair planes and the 3 disjoint singleton-or-empty slots.
  let 𝒮 := G.filter (fun P => chainRank G P = 3 ∧
    ((H₁ ⊆ P ∧ H₂ ⊆ P) ∨ (H₁ ⊆ P ∧ H₃ ⊆ P) ∨ (H₂ ⊆ P ∧ H₃ ⊆ P)))
  let S12 := 𝒮.filter (fun P => H₁ ⊆ P ∧ H₂ ⊆ P)
  let S13 := 𝒮.filter (fun P => H₁ ⊆ P ∧ H₃ ⊆ P)
  let S23 := 𝒮.filter (fun P => H₂ ⊆ P ∧ H₃ ⊆ P)
  have hslot_le1 : ∀ {A B : Finset α}, A ∈ G → chainRank G A = 2 → B ∈ G → chainRank G B = 2 →
      A ≠ B → (𝒮.filter (fun P => A ⊆ P ∧ B ⊆ P)).card ≤ 1 := by
    intro A B hA hrA hB hrB hne
    refine card_le_one.2 fun P hP P' hP' => ?_
    have hP1 := mem_filter.1 (mem_filter.1 hP).1
    have hP2 := mem_filter.1 (mem_filter.1 hP').1
    exact unique_rank_three_plane_of_two_lines hnorm hA hrA hB hrB hne
      hP1.1 hP1.2.1 (mem_filter.1 hP).2.1 (mem_filter.1 hP).2.2
      hP2.1 hP2.2.1 (mem_filter.1 hP').2.1 (mem_filter.1 hP').2.2
  have hc12_le : S12.card ≤ 1 := hslot_le1 hH₁ hr₁ hH₂ hr₂ hne12
  have hc13_le : S13.card ≤ 1 := hslot_le1 hH₁ hr₁ hH₃ hr₃ hne13
  have hc23_le : S23.card ≤ 1 := hslot_le1 hH₂ hr₂ hH₃ hr₃ hne23
  have hd12_13 : Disjoint S12 S13 := disjoint_left.2 fun P h1 h2 =>
    hnoncop P (mem_filter.1 (mem_filter.1 h1).1).1 (mem_filter.1 (mem_filter.1 h1).1).2.1
      ⟨(mem_filter.1 h1).2.1, (mem_filter.1 h1).2.2, (mem_filter.1 h2).2.2⟩
  have hd12_23 : Disjoint S12 S23 := disjoint_left.2 fun P h1 h2 =>
    hnoncop P (mem_filter.1 (mem_filter.1 h1).1).1 (mem_filter.1 (mem_filter.1 h1).1).2.1
      ⟨(mem_filter.1 h1).2.1, (mem_filter.1 h1).2.2, (mem_filter.1 h2).2.2⟩
  have hd13_23 : Disjoint S13 S23 := disjoint_left.2 fun P h1 h2 =>
    hnoncop P (mem_filter.1 (mem_filter.1 h1).1).1 (mem_filter.1 (mem_filter.1 h1).1).2.1
      ⟨(mem_filter.1 h1).2.1, (mem_filter.1 h2).2.1, (mem_filter.1 h1).2.2⟩
  have hpart : S12 ∪ S13 ∪ S23 = 𝒮 := by
    ext P; simp only [S12, S13, S23, mem_union, mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h; rcases (mem_filter.1 h).2.2 with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨h, h1⟩)
      · exact Or.inl (Or.inr ⟨h, h2⟩)
      · exact Or.inr ⟨h, h3⟩
  have hcard𝒮 : 𝒮.card = S12.card + S13.card + S23.card := by
    rw [← hpart, card_union_of_disjoint (disjoint_union_left.2 ⟨hd12_23, hd13_23⟩),
      card_union_of_disjoint hd12_13]
  have h𝒮_le3 : 𝒮.card ≤ 3 := by omega
  have htwo_planes : ∀ P ∈ 𝒮, ∀ P' ∈ 𝒮, P ≠ P' → H₁ ∪ H₂ ∪ H₃ ⊆ P ∪ P' := by
    intro P hP P' hP' hne
    obtain ⟨hPG, hrP, hPc⟩ := mem_filter.1 hP
    obtain ⟨hP'G, hrP', hP'c⟩ := mem_filter.1 hP'
    rcases hPc with ⟨a1, a2⟩ | ⟨a1, a3⟩ | ⟨a2, a3⟩ <;>
    rcases hP'c with ⟨b1, b2⟩ | ⟨b1, b3⟩ | ⟨b2, b3⟩
    · exact False.elim (hne (unique_rank_three_plane_of_two_lines hnorm hH₁ hr₁ hH₂ hr₂ hne12 hPG hrP a1 a2 hP'G hrP' b1 b2))
    · exact union_subset (union_subset (a1.trans subset_union_left) (a2.trans subset_union_left)) (b3.trans subset_union_right)
    · exact union_subset (union_subset (a1.trans subset_union_left) (a2.trans subset_union_left)) (b3.trans subset_union_right)
    · exact union_subset (union_subset (a1.trans subset_union_left) (b2.trans subset_union_right)) (a3.trans subset_union_left)
    · exact False.elim (hne (unique_rank_three_plane_of_two_lines hnorm hH₁ hr₁ hH₃ hr₃ hne13 hPG hrP a1 a3 hP'G hrP' b1 b3))
    · exact union_subset (union_subset (a1.trans subset_union_left) (b2.trans subset_union_right)) (a3.trans subset_union_left)
    · exact union_subset (union_subset (b1.trans subset_union_right) (a2.trans subset_union_left)) (a3.trans subset_union_left)
    · exact union_subset (union_subset (b1.trans subset_union_right) (a2.trans subset_union_left)) (a3.trans subset_union_left)
    · exact False.elim (hne (unique_rank_three_plane_of_two_lines hnorm hH₂ hr₂ hH₃ hr₃ hne23 hPG hrP a2 a3 hP'G hrP' b2 b3))
  have hinter_rank2 : ∀ P ∈ 𝒮, ∀ P' ∈ 𝒮, P ≠ P' → chainRank G (P ∩ P') = 2 := by
    intro P hP P' hP' hne
    obtain ⟨hPG, hrP, hPc⟩ := mem_filter.1 hP
    obtain ⟨hP'G, hrP', hP'c⟩ := mem_filter.1 hP'
    have hI : P ∩ P' ∈ G := hnorm.closed hPG hP'G
    have hssub : P ∩ P' ⊂ P := Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, fun hEq => by
      have := hnorm.mono hPG hP'G (Finset.ssubset_iff_subset_ne.2 ⟨hEq ▸ inter_subset_right, hne⟩)
      omega⟩
    have hrlt : chainRank G (P ∩ P') < 3 := by have := hnorm.mono hI hPG hssub; omega
    have hge2 : ∃ H ∈ G, chainRank G H = 2 ∧ H ⊆ P ∩ P' := by
      rcases hPc with ⟨a1, a2⟩ | ⟨a1, a3⟩ | ⟨a2, a3⟩ <;>
      rcases hP'c with ⟨b1, b2⟩ | ⟨b1, b3⟩ | ⟨b2, b3⟩
      · exact ⟨H₁, hH₁, hr₁, subset_inter a1 b1⟩
      · exact ⟨H₁, hH₁, hr₁, subset_inter a1 b1⟩
      · exact ⟨H₂, hH₂, hr₂, subset_inter a2 b2⟩
      · exact ⟨H₁, hH₁, hr₁, subset_inter a1 b1⟩
      · exact ⟨H₁, hH₁, hr₁, subset_inter a1 b1⟩
      · exact ⟨H₃, hH₃, hr₃, subset_inter a3 b3⟩
      · exact ⟨H₂, hH₂, hr₂, subset_inter a2 b2⟩
      · exact ⟨H₃, hH₃, hr₃, subset_inter a3 b3⟩
      · exact ⟨H₂, hH₂, hr₂, subset_inter a2 b2⟩
    obtain ⟨H, hHG, hrH, hHI⟩ := hge2
    rcases eq_or_ne H (P ∩ P') with hEq | hneH
    · rw [← hEq, hrH]
    · have := hnorm.mono hHG hI (Finset.ssubset_iff_subset_ne.2 ⟨hHI, hneH⟩); omega
  have hpair_star : ∀ {A B P X : Finset α}, A ∈ G → chainRank G A = 2 → B ∈ G → chainRank G B = 2 →
      A ≠ B → P ∈ G → chainRank G P = 3 → A ⊆ P → B ⊆ P → X ∈ G → A ∪ B ⊆ X → P ⊆ X := by
    intro A B P X hA hrA hB hrB hne hPG hrP hAP hBP hXG hABX
    have hI : P ∩ X ∈ G := hnorm.closed hPG hXG
    have hAI : A ⊆ P ∩ X := subset_inter hAP (subset_union_left.trans hABX)
    have hBI : B ⊆ P ∩ X := subset_inter hBP (subset_union_right.trans hABX)
    have hssub : A ⊂ P ∩ X := Finset.ssubset_iff_subset_ne.2 ⟨hAI, fun hEq => by
      have := hnorm.mono hB hA (Finset.ssubset_iff_subset_ne.2 ⟨hEq ▸ hBI, hne.symm⟩); omega⟩
    have hrI : 3 ≤ chainRank G (P ∩ X) := by have := hnorm.mono hA hI hssub; omega
    have hEq : P ∩ X = P := by
      by_contra hneP
      have := hnorm.mono hI hPG (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, hneP⟩); omega
    exact hEq ▸ inter_subset_right
  -- Union `Aset` and `Multi`.
  let Aset := G.filter (fun X => ∃ P ∈ 𝒮, P ⊆ X)
  let Multi := G.filter (fun X => ∃ P ∈ 𝒮, ∃ P' ∈ 𝒮, P ≠ P' ∧ P ⊆ X ∧ P' ⊆ X)
  have hMulti_le : Multi.card ≤ U.card := by
    have hsub : Multi ⊆ G.filter (H₁ ∪ H₂ ∪ H₃ ⊆ ·) := fun X hX => by
      obtain ⟨hXG, P, hP, P', hP', hne, hPX, hP'X⟩ := mem_filter.1 hX
      exact mem_filter.2 ⟨hXG, (htwo_planes P hP P' hP' hne).trans (union_subset hPX hP'X)⟩
    exact (card_le_card hsub).trans triple_le_n
  have hMulti_all : ∀ X ∈ Multi, ∀ P ∈ 𝒮, P ⊆ X := by
    intro X hX P hP
    obtain ⟨hXG, P₁, hP₁, P₂, hP₂, hne12', hP₁X, hP₂X⟩ := mem_filter.1 hX
    have h123 : H₁ ∪ H₂ ∪ H₃ ⊆ X := (htwo_planes P₁ hP₁ P₂ hP₂ hne12').trans (union_subset hP₁X hP₂X)
    obtain ⟨hPG, hrP, hPc⟩ := mem_filter.1 hP
    rcases hPc with ⟨a1, a2⟩ | ⟨a1, a3⟩ | ⟨a2, a3⟩
    · exact hpair_star hH₁ hr₁ hH₂ hr₂ hne12 hPG hrP a1 a2 hXG (subset_union_left.trans h123)
    · exact hpair_star hH₁ hr₁ hH₃ hr₃ hne13 hPG hrP a1 a3 hXG
        (union_subset ((subset_union_left.trans subset_union_left).trans h123) (subset_union_right.trans h123))
    · exact hpair_star hH₂ hr₂ hH₃ hr₃ hne23 hPG hrP a2 a3 hXG
        (union_subset ((subset_union_right.trans subset_union_left).trans h123) (subset_union_right.trans h123))
  -- Lower bound `Aset.card ≥ (1 - lam) t - 2 n`.
  have hA_lo : (1 - lam) * (t : ℝ) - 2 * (U.card : ℝ) ≤ (Aset.card : ℝ) := by
    have hslot_occ : ∀ {A B : Finset α}, A ∈ G → chainRank G A = 2 → B ∈ G → chainRank G B = 2 →
        A ≠ B → (∀ P ∈ G, chainRank G P = 3 → A ⊆ P → B ⊆ P → P ∈ 𝒮) →
        occurs G (A ∪ B) ≤ (∑ P ∈ 𝒮.filter (fun P => A ⊆ P ∧ B ⊆ P), occurs G P) +
          (1 - (𝒮.filter (fun P => A ⊆ P ∧ B ⊆ P)).card) * U.card := by
      intro A B hA hrA hB hrB hne hmem𝒮
      let Sl := 𝒮.filter (fun P => A ⊆ P ∧ B ⊆ P)
      by_cases hneS : Sl.Nonempty
      · obtain ⟨P, hP⟩ := hneS
        have hP𝒮 := (mem_filter.1 hP).1
        have hAB := (mem_filter.1 hP).2
        have hPG := (mem_filter.1 hP𝒮).1
        have hrP := (mem_filter.1 hP𝒮).2.1
        have hEqOcc : occurs G (A ∪ B) = occurs G P := by
          unfold occurs; congr 1; ext X; simp only [mem_filter]
          exact ⟨fun ⟨hXG, hABX⟩ => ⟨hXG, hpair_star hA hrA hB hrB hne hPG hrP hAB.1 hAB.2 hXG hABX⟩,
            fun ⟨hXG, hPX⟩ => ⟨hXG, union_subset (hAB.1.trans hPX) (hAB.2.trans hPX)⟩⟩
        rw [hEqOcc]
        exact (single_le_sum (fun _ _ => Nat.zero_le _) hP).trans (Nat.le_add_right _ _)
      · have hcard0 : Sl.card = 0 := card_eq_zero.2 (not_nonempty_iff_eq_empty.1 hneS)
        rw [hcard0]; simp only [Nat.sub_zero, one_mul]
        refine (rank4_le_n fun C hCG hAB_C => ?_).trans (Nat.le_add_left _ _)
        have hssub : A ⊂ C := Finset.ssubset_iff_subset_ne.2 ⟨subset_union_left.trans hAB_C, fun hEq => by
          have := hnorm.mono hB hA (Finset.ssubset_iff_subset_ne.2 ⟨hEq ▸ (subset_union_right.trans hAB_C), hne.symm⟩)
          omega⟩
        have hr3 : 3 ≤ chainRank G C := by have := hnorm.mono hA hCG hssub; omega
        by_contra hlt
        have hC𝒮 := hmem𝒮 C hCG (by omega) (subset_union_left.trans hAB_C) (subset_union_right.trans hAB_C)
        exact hneS ⟨C, mem_filter.2 ⟨hC𝒮, subset_union_left.trans hAB_C, subset_union_right.trans hAB_C⟩⟩
    have b12 := hslot_occ hH₁ hr₁ hH₂ hr₂ hne12 (fun P hPG hrP a b => mem_filter.2 ⟨hPG, hrP, Or.inl ⟨a, b⟩⟩)
    have b13 := hslot_occ hH₁ hr₁ hH₃ hr₃ hne13 (fun P hPG hrP a b => mem_filter.2 ⟨hPG, hrP, Or.inr (Or.inl ⟨a, b⟩)⟩)
    have b23 := hslot_occ hH₂ hr₂ hH₃ hr₃ hne23 (fun P hPG hrP a b => mem_filter.2 ⟨hPG, hrP, Or.inr (Or.inr ⟨a, b⟩)⟩)
    have hsum_eq : (∑ P ∈ S12, occurs G P) + (∑ P ∈ S13, occurs G P) + (∑ P ∈ S23, occurs G P) =
        ∑ P ∈ 𝒮, occurs G P := by
      rw [← sum_union hd12_13, ← sum_union (disjoint_union_left.2 ⟨hd12_23, hd13_23⟩), hpart]
    have hdc : ∑ P ∈ 𝒮, occurs G P ≤ Aset.card + (𝒮.card - 1) * U.card := by
      have hrew : ∑ P ∈ 𝒮, occurs G P = ∑ X ∈ G, (𝒮.filter (· ⊆ X)).card := by
        simp only [occurs, card_filter]; exact sum_comm
      rw [hrew]
      have hpt2 : ∀ X ∈ G, (𝒮.filter (· ⊆ X)).card ≤
          (if X ∈ Aset then 1 else 0) + (if X ∈ Multi then 𝒮.card - 1 else 0) := by
        intro X hXG
        by_cases hA : X ∈ Aset
        · rw [ite_eq_left hA]
          by_cases hM : X ∈ Multi
          · rw [ite_eq_left hM]
            have hle := card_le_card (filter_subset (· ⊆ X) 𝒮)
            have hpos : 1 ≤ 𝒮.card := by
              obtain ⟨_, P, hP, _⟩ := mem_filter.1 hA; exact card_pos.2 ⟨P, hP⟩
            omega
          · rw [ite_eq_right hM, add_zero, card_le_one]
            intro P₁ hP₁ P₂ hP₂; by_contra hne
            exact hM (mem_filter.2 ⟨hXG, P₁, (mem_filter.1 hP₁).1, P₂, (mem_filter.1 hP₂).1,
              hne, (mem_filter.1 hP₁).2, (mem_filter.1 hP₂).2⟩)
        · rw [ite_eq_right hA, zero_add]
          have h0 : (𝒮.filter (· ⊆ X)).card = 0 := by
            rw [card_eq_zero, filter_eq_empty_iff]
            intro P hP hPX; exact hA (mem_filter.2 ⟨hXG, P, hP, hPX⟩)
          omega
      calc ∑ X ∈ G, (𝒮.filter (· ⊆ X)).card
          ≤ ∑ X ∈ G, ((if X ∈ Aset then 1 else 0) + (if X ∈ Multi then 𝒮.card - 1 else 0)) :=
            sum_le_sum hpt2
        _ = (G.filter (· ∈ Aset)).card + (G.filter (· ∈ Multi)).card * (𝒮.card - 1) := by
            rw [sum_add_distrib, ← card_filter, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
        _ = Aset.card + Multi.card * (𝒮.card - 1) := by
            have e1 : G.filter (· ∈ Aset) = Aset := by
              rw [filter_mem_eq_inter, inter_eq_right.2 (filter_subset _ _)]
            have e2 : G.filter (· ∈ Multi) = Multi := by
              rw [filter_mem_eq_inter, inter_eq_right.2 (filter_subset _ _)]
            rw [e1, e2]
        _ ≤ Aset.card + (𝒮.card - 1) * U.card := by
            rw [Nat.mul_comm]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hMulti_le) _
    have h𝒮pos : 1 ≤ 𝒮.card := by
      by_contra h0
      have h𝒮0 : 𝒮.card = 0 := by omega
      have hsum0 : ∑ P ∈ 𝒮, occurs G P = 0 := by rw [card_eq_zero.1 h𝒮0, sum_empty]
      have htot : occurs G (H₁ ∪ H₂) + occurs G (H₁ ∪ H₃) + occurs G (H₂ ∪ H₃) ≤ 3 * U.card := by
        change occurs G (H₁ ∪ H₂) ≤ (∑ P ∈ S12, occurs G P) + (1 - S12.card) * U.card at b12
        change occurs G (H₁ ∪ H₃) ≤ (∑ P ∈ S13, occurs G P) + (1 - S13.card) * U.card at b13
        change occurs G (H₂ ∪ H₃) ≤ (∑ P ∈ S23, occurs G P) + (1 - S23.card) * U.card at b23
        have : (1 - S12.card) * U.card + (1 - S13.card) * U.card + (1 - S23.card) * U.card ≤ 3 * U.card := by
          rw [← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
        omega
      have htot_r : (occurs G (H₁ ∪ H₂) : ℝ) + (occurs G (H₁ ∪ H₃) : ℝ) + (occurs G (H₂ ∪ H₃) : ℝ) ≤
          3 * (U.card : ℝ) := by exact_mod_cast htot
      linarith
    have hnat : occurs G (H₁ ∪ H₂) + occurs G (H₁ ∪ H₃) + occurs G (H₂ ∪ H₃) ≤ Aset.card + 2 * U.card := by
      change occurs G (H₁ ∪ H₂) ≤ (∑ P ∈ S12, occurs G P) + (1 - S12.card) * U.card at b12
      change occurs G (H₁ ∪ H₃) ≤ (∑ P ∈ S13, occurs G P) + (1 - S13.card) * U.card at b13
      change occurs G (H₂ ∪ H₃) ≤ (∑ P ∈ S23, occurs G P) + (1 - S23.card) * U.card at b23
      have h2sum : (1 - S12.card) * U.card + (1 - S13.card) * U.card + (1 - S23.card) * U.card +
          (𝒮.card - 1) * U.card = 2 * U.card := by
        rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
        congr 1; omega
      omega
    have hr : (occurs G (H₁ ∪ H₂) : ℝ) + (occurs G (H₁ ∪ H₃) : ℝ) + (occurs G (H₂ ∪ H₃) : ℝ) ≤
        (Aset.card : ℝ) + 2 * (U.card : ℝ) := by exact_mod_cast hnat
    linarith
  -- Pure classes and retained subset `𝒮'` (via `set` so `isDefEq` never unfolds nested filters).
  set Pure : Finset α → Finset (Finset α) := fun P =>
    G.filter (fun X => P ⊆ X ∧ ∀ P' ∈ 𝒮, P' ≠ P → ¬ P' ⊆ X) with hPure_def
  set 𝒮' : Finset (Finset α) := 𝒮.filter (fun P => t ≤ 50 * (Pure P).card) with h𝒮'_def
  have hPure_disj : (𝒮 : Set (Finset α)).PairwiseDisjoint Pure := by
    intro P _ P' hP' hne
    rw [Function.onFun, disjoint_left]
    intro X hX1 hX2
    rw [hPure_def] at hX1 hX2
    exact (mem_filter.1 hX1).2.2 P' (mem_coe.1 hP') hne.symm (mem_filter.1 hX2).2.1
  have hPure_Multi_disj : Disjoint Multi (𝒮.biUnion Pure) := by
    rw [disjoint_left]
    intro X hXM hXU
    rcases mem_biUnion.1 hXU with ⟨P, _, hXP⟩
    rw [hPure_def] at hXP
    obtain ⟨_, P₁, hP₁, P₂, hP₂, hne12', hP₁X, hP₂X⟩ := mem_filter.1 hXM
    by_cases h1 : P₁ = P
    · subst h1; exact (mem_filter.1 hXP).2.2 P₂ hP₂ hne12'.symm hP₂X
    · exact (mem_filter.1 hXP).2.2 P₁ hP₁ h1 hP₁X
  have hAset_card : Aset.card = Multi.card + ∑ P ∈ 𝒮, (Pure P).card := by
    have hAset_eq : Aset = Multi ∪ 𝒮.biUnion Pure := by
      ext X; simp only [Aset, Multi, mem_union, mem_biUnion, hPure_def, mem_filter]
      constructor
      · rintro ⟨hXG, P, hP𝒮, hPX⟩
        by_cases hother : ∃ P' ∈ 𝒮, P' ≠ P ∧ P' ⊆ X
        · obtain ⟨P', hP'𝒮, hne, hP'X⟩ := hother
          exact Or.inl ⟨hXG, P, hP𝒮, P', hP'𝒮, hne.symm, hPX, hP'X⟩
        · push Not at hother
          exact Or.inr ⟨P, hP𝒮, hXG, hPX, hother⟩
      · rintro (⟨hXG, P, hP𝒮, _, _, _, hPX, _⟩ | ⟨P, hP𝒮, hXG, hPX, _⟩) <;> exact ⟨hXG, P, hP𝒮, hPX⟩
    rw [hAset_eq, card_union_of_disjoint hPure_Multi_disj, card_biUnion hPure_disj]
  have h𝒮'_sub : 𝒮' ⊆ 𝒮 := h𝒮'_def ▸ filter_subset _ _
  have h𝒮'_ne : 𝒮'.Nonempty := by
    by_contra h0
    have hlt : ∀ P ∈ 𝒮, 50 * (Pure P).card < t := fun P hP => by
      by_contra hge; exact h0 ⟨P, h𝒮'_def ▸ mem_filter.2 ⟨hP, by omega⟩⟩
    have hsum_lt : 50 * ∑ P ∈ 𝒮, (Pure P).card ≤ 3 * t := by
      rw [mul_sum]
      exact (sum_le_sum fun P hP => le_of_lt (hlt P hP)).trans
        (by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right t h𝒮_le3)
    have hsum_r : (∑ P ∈ 𝒮, (Pure P).card : ℝ) ≤ (6 / 100 : ℝ) * (t : ℝ) := by
      have : (50 : ℝ) * (∑ P ∈ 𝒮, (Pure P).card : ℝ) ≤ 3 * (t : ℝ) := by exact_mod_cast hsum_lt
      linarith
    have hA_r : (Aset.card : ℝ) = (Multi.card : ℝ) + (∑ P ∈ 𝒮, (Pure P).card : ℝ) := by exact_mod_cast hAset_card
    have hM_r : (Multi.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hMulti_le
    linarith
  set A'set : Finset (Finset α) := G.filter (fun X => ∃ P ∈ 𝒮', P ⊆ X) with hA'set_def
  have hA'set_card : A'set.card = Multi.card + ∑ P ∈ 𝒮', (Pure P).card := by
    have hEq : A'set = Multi ∪ 𝒮'.biUnion Pure := by
      ext X
      rw [hA'set_def, mem_filter, mem_union, mem_biUnion]
      constructor
      · rintro ⟨hXG, P, hP𝒮', hPX⟩
        have hP𝒮 : P ∈ 𝒮 := h𝒮'_sub hP𝒮'
        by_cases hother : ∃ P' ∈ 𝒮, P' ≠ P ∧ P' ⊆ X
        · obtain ⟨P', hP'𝒮, hne, hP'X⟩ := hother
          exact Or.inl (mem_filter.2 ⟨hXG, P, hP𝒮, P', hP'𝒮, hne.symm, hPX, hP'X⟩)
        · push Not at hother
          exact Or.inr ⟨P, hP𝒮', hPure_def ▸ mem_filter.2 ⟨hXG, hPX, hother⟩⟩
      · rintro (hM | ⟨P, hP𝒮', hXP⟩)
        · obtain ⟨P₀, hP₀𝒮'⟩ := h𝒮'_ne
          exact ⟨(mem_filter.1 hM).1, P₀, hP₀𝒮', hMulti_all X hM P₀ (h𝒮'_sub hP₀𝒮')⟩
        · rw [hPure_def] at hXP
          exact ⟨(mem_filter.1 hXP).1, P, hP𝒮', (mem_filter.1 hXP).2.1⟩
    have hdisj' : Disjoint Multi (𝒮'.biUnion Pure) :=
      hPure_Multi_disj.mono_right (biUnion_subset_biUnion_of_subset_left Pure h𝒮'_sub)
    have hpw' : (𝒮' : Set (Finset α)).PairwiseDisjoint Pure := hPure_disj.subset h𝒮'_sub
    rw [hEq, card_union_of_disjoint hdisj', card_biUnion hpw']
  have hPure_hi : ∀ P ∈ 𝒮, ((Pure P).card : ℝ) < (69 / 100 : ℝ) * (t : ℝ) := by
    intro P hP
    have hcap := hcap69 P (mem_filter.1 hP).1 (mem_filter.1 hP).2.1
    have hle : ((Pure P).card : ℝ) ≤ (occurs G P : ℝ) := by
      exact_mod_cast card_le_card (show Pure P ⊆ G.filter (P ⊆ ·) from fun X hX => by
        rw [hPure_def] at hX; exact mem_filter.2 ⟨(mem_filter.1 hX).1, (mem_filter.1 hX).2.1⟩)
    linarith
  have h𝒮'_le3 : 𝒮'.card ≤ 3 := (card_le_card h𝒮'_sub).trans h𝒮_le3
  have h𝒮'_pos : 1 ≤ 𝒮'.card := card_pos.2 h𝒮'_ne
  have hdrop_le : 𝒮'.card ≤ 2 → (∑ P ∈ 𝒮 \ 𝒮', (Pure P).card : ℝ) ≤ (4 / 100 : ℝ) * (t : ℝ) := by
    intro hle2
    have hcd : (𝒮 \ 𝒮').card ≤ 2 := by
      have := card_sdiff_add_card_inter 𝒮 𝒮'
      rw [inter_eq_right.2 h𝒮'_sub] at this
      omega
    have hlt : ∀ P ∈ 𝒮 \ 𝒮', 50 * (Pure P).card < t := fun P hP => by
      by_contra hge; exact (mem_sdiff.1 hP).2 (h𝒮'_def ▸ mem_filter.2 ⟨(mem_sdiff.1 hP).1, by omega⟩)
    have hnat : 50 * ∑ P ∈ 𝒮 \ 𝒮', (Pure P).card ≤ 2 * t := by
      rw [mul_sum]
      exact (sum_le_sum fun P hP => le_of_lt (hlt P hP)).trans
        (by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right t hcd)
    have hr : (50 : ℝ) * (∑ P ∈ 𝒮 \ 𝒮', (Pure P).card : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hnat
    linarith
  rcases (show 𝒮'.card = 1 ∨ 𝒮'.card = 2 ∨ 𝒮'.card = 3 by omega) with h1 | h2 | h3
  · obtain ⟨P₁, h𝒮'eq⟩ := card_eq_one.1 h1
    have hP₁𝒮 : P₁ ∈ 𝒮 := h𝒮'_sub (h𝒮'eq ▸ mem_singleton_self P₁)
    have hdrop := hdrop_le (by omega)
    have hsp : ∑ P ∈ 𝒮, (Pure P).card = (Pure P₁).card + ∑ P ∈ 𝒮 \ 𝒮', (Pure P).card := by
      rw [← sum_sdiff h𝒮'_sub, h𝒮'eq, sum_singleton, add_comm]
    have hA_r : (Aset.card : ℝ) = (Multi.card : ℝ) + ((Pure P₁).card : ℝ) +
        (∑ P ∈ 𝒮 \ 𝒮', (Pure P).card : ℝ) := by rw [hAset_card, hsp]; push_cast; ring
    have hM_r : (Multi.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hMulti_le
    have hP₁_hi := hPure_hi P₁ hP₁𝒮
    linarith
  · obtain ⟨P₁, P₂, hne12', h𝒮'eq⟩ := card_eq_two.1 h2
    have hP₁𝒮 : P₁ ∈ 𝒮 := h𝒮'_sub (h𝒮'eq ▸ mem_insert_self P₁ {P₂})
    have hP₂𝒮 : P₂ ∈ 𝒮 := h𝒮'_sub (h𝒮'eq ▸ by simp)
    have hdrop := hdrop_le (by omega)
    have hA'_lo : (1 - lam - 4 / 100) * (t : ℝ) - 2 * (U.card : ℝ) ≤ (A'set.card : ℝ) := by
      have hsp : ∑ P ∈ 𝒮, (Pure P).card = (∑ P ∈ 𝒮', (Pure P).card) + ∑ P ∈ 𝒮 \ 𝒮', (Pure P).card := by
        rw [← sum_sdiff h𝒮'_sub, add_comm]
      have h1 : (Aset.card : ℝ) = (A'set.card : ℝ) + (∑ P ∈ 𝒮 \ 𝒮', (Pure P).card : ℝ) := by
        rw [hAset_card, hA'set_card, hsp]; push_cast; ring
      linarith
    have hc_le : ∑ P ∈ 𝒮', (U.card - P.card) ≤ 2 * U.card :=
      (sum_le_sum fun _ _ => Nat.sub_le _ _).trans (by rw [sum_const, smul_eq_mul, h2])
    obtain ⟨W, hWG, hEW, hWgt⟩ := retained_planes_greedy_closure hnorm hGcard (by omega) ht_freq 𝒮'
      (fun P hP => ⟨(mem_filter.1 (h𝒮'_sub hP)).1, (mem_filter.1 (h𝒮'_sub hP)).2.1⟩)
      hc_le (by rw [← hA'set_def]; push_cast; linarith)
    have hEW2 : U \ (P₁ ∪ P₂) ⊆ W := by simpa [h𝒮'eq] using hEW
    have hinj := tuple_injection_two hnorm (mem_filter.1 hP₁𝒮).1 (mem_filter.1 hP₁𝒮).2.1
      (mem_filter.1 hP₂𝒮).1 (mem_filter.1 hP₂𝒮).2.1
      (hinter_rank2 P₁ hP₁𝒮 P₂ hP₂𝒮 hne12') (Pure P₁) (Pure P₂)
      (fun X hX => by rw [hPure_def] at hX; exact ⟨(mem_filter.1 hX).1, (mem_filter.1 hX).2.1, (mem_filter.1 hX).2.2 P₂ hP₂𝒮 hne12'.symm⟩)
      (fun X hX => by rw [hPure_def] at hX; exact ⟨(mem_filter.1 hX).1, (mem_filter.1 hX).2.1, (mem_filter.1 hX).2.2 P₁ hP₁𝒮 hne12'⟩)
      hWG hEW2
    rw [hGcard] at hinj
    have hprod_r : ((Pure P₁).card : ℝ) * ((Pure P₂).card : ℝ) * (occurs G W : ℝ) ≤ 4 * (t : ℝ) ^ 2 := by
      have : ((Pure P₁).card : ℝ) * ((Pure P₂).card : ℝ) * (occurs G W : ℝ) ≤ (2 * (t : ℝ)) ^ 2 := by
        exact_mod_cast hinj
      linarith
    have hsum_pure : (77 / 100 : ℝ) * (t : ℝ) < ((Pure P₁).card : ℝ) + ((Pure P₂).card : ℝ) := by
      have h1 : A'set.card = Multi.card + ((Pure P₁).card + (Pure P₂).card) := by
        rw [hA'set_card, h𝒮'eq, sum_pair hne12']
      have h2 : (A'set.card : ℝ) = (Multi.card : ℝ) + ((Pure P₁).card : ℝ) + ((Pure P₂).card : ℝ) := by
        rw [h1]; push_cast; ring
      have hM_r : (Multi.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hMulti_le
      linarith
    have hpl := two_pure_product_lower ht_pos hsum_pure (hPure_hi P₁ hP₁𝒮) (hPure_hi P₂ hP₂𝒮)
    have hW_r : (23000 : ℝ) < (occurs G W : ℝ) := by
      have : (U.card : ℝ) < (occurs G W : ℝ) := by exact_mod_cast hWgt
      linarith
    nlinarith [sq_nonneg (t : ℝ)]
  · have h𝒮'eq𝒮 : 𝒮' = 𝒮 := eq_of_subset_of_card_le h𝒮'_sub (by omega)
    obtain ⟨P₁, P₂, P₃, hne12', hne13', hne23', h𝒮'eq⟩ := card_eq_three.1 h3
    have hP₁𝒮' : P₁ ∈ 𝒮' := h𝒮'eq ▸ mem_insert_self P₁ _
    have hP₂𝒮' : P₂ ∈ 𝒮' := h𝒮'eq ▸ by simp
    have hP₃𝒮' : P₃ ∈ 𝒮' := h𝒮'eq ▸ by simp
    have hP₁𝒮 : P₁ ∈ 𝒮 := h𝒮'eq𝒮 ▸ hP₁𝒮'
    have hP₂𝒮 : P₂ ∈ 𝒮 := h𝒮'eq𝒮 ▸ hP₂𝒮'
    have hP₃𝒮 : P₃ ∈ 𝒮 := h𝒮'eq𝒮 ▸ hP₃𝒮'
    have h𝒮3 : 𝒮.card = 3 := h𝒮'eq𝒮 ▸ h3
    have h12_eq1 : S12.card = 1 := by omega
    have h13_eq1 : S13.card = 1 := by omega
    have h23_eq1 : S23.card = 1 := by omega
    obtain ⟨Q12, hQ12eq⟩ := card_eq_one.1 h12_eq1
    obtain ⟨Q13, hQ13eq⟩ := card_eq_one.1 h13_eq1
    obtain ⟨Q23, hQ23eq⟩ := card_eq_one.1 h23_eq1
    have hQ12m : Q12 ∈ S12 := hQ12eq ▸ mem_singleton_self Q12
    have hQ13m : Q13 ∈ S13 := hQ13eq ▸ mem_singleton_self Q13
    have hQ23m : Q23 ∈ S23 := hQ23eq ▸ mem_singleton_self Q23
    have hsum_Q : Q12.card + Q13.card + Q23.card = P₁.card + P₂.card + P₃.card := by
      have h1 : ∑ P ∈ 𝒮, P.card = Q12.card + Q13.card + Q23.card := by
        rw [← hpart, sum_union (disjoint_union_left.2 ⟨hd12_23, hd13_23⟩), sum_union hd12_13,
          hQ12eq, hQ13eq, hQ23eq, sum_singleton, sum_singleton, sum_singleton]
      have h2 : ∑ P ∈ 𝒮, P.card = P₁.card + P₂.card + P₃.card := by
        rw [← h𝒮'eq𝒮, h𝒮'eq, sum_insert (by simp [hne12', hne13']), sum_insert (by simp [hne23']),
          sum_singleton, add_assoc]
      omega
    have hB := hBsum Q12 Q13 Q23
      (mem_filter.1 (mem_filter.1 hQ12m).1).1 (mem_filter.1 (mem_filter.1 hQ12m).1).2.1 (mem_filter.1 hQ12m).2.1 (mem_filter.1 hQ12m).2.2
      (mem_filter.1 (mem_filter.1 hQ13m).1).1 (mem_filter.1 (mem_filter.1 hQ13m).1).2.1 (mem_filter.1 hQ13m).2.1 (mem_filter.1 hQ13m).2.2
      (mem_filter.1 (mem_filter.1 hQ23m).1).1 (mem_filter.1 (mem_filter.1 hQ23m).1).2.1 (mem_filter.1 hQ23m).2.1 (mem_filter.1 hQ23m).2.2
    have hPsum_ge : B_sum ≤ (P₁.card : ℝ) + (P₂.card : ℝ) + (P₃.card : ℝ) := by
      have : (Q12.card : ℝ) + (Q13.card : ℝ) + (Q23.card : ℝ) =
          (P₁.card : ℝ) + (P₂.card : ℝ) + (P₃.card : ℝ) := by exact_mod_cast hsum_Q
      linarith
    have hA'eqA : A'set.card = Aset.card := by rw [hA'set_card, hAset_card, h𝒮'eq𝒮]
    have hc_eq : ∑ P ∈ 𝒮', (U.card - P.card) = (U.card - P₁.card) + (U.card - P₂.card) + (U.card - P₃.card) := by
      rw [h𝒮'eq, sum_insert (by simp [hne12', hne13']), sum_insert (by simp [hne23']), sum_singleton, add_assoc]
    have hc_r : ((∑ P ∈ 𝒮', (U.card - P.card) : ℕ) : ℝ) ≤ 3 * (U.card : ℝ) - B_sum := by
      rw [hc_eq]
      have h1 : P₁.card ≤ U.card := card_le_card (hnorm.subset P₁ (mem_filter.1 hP₁𝒮).1)
      have h2 : P₂.card ≤ U.card := card_le_card (hnorm.subset P₂ (mem_filter.1 hP₂𝒮).1)
      have h3' : P₃.card ≤ U.card := card_le_card (hnorm.subset P₃ (mem_filter.1 hP₃𝒮).1)
      push_cast [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3']
      linarith
    obtain ⟨W, hWG, hEW, hWgt⟩ := retained_planes_greedy_closure hnorm hGcard (by omega) ht_freq 𝒮'
      (fun P hP => ⟨(mem_filter.1 (h𝒮'_sub hP)).1, (mem_filter.1 (h𝒮'_sub hP)).2.1⟩)
      le_rfl (by rw [← hA'set_def, hA'eqA]; linarith)
    have hEW3 : U \ (P₁ ∪ P₂ ∪ P₃) ⊆ W := by simpa [h𝒮'eq, union_assoc] using hEW
    have hinj := tuple_injection_three hnorm
      (mem_filter.1 hP₁𝒮).1 (mem_filter.1 hP₁𝒮).2.1
      (mem_filter.1 hP₂𝒮).1 (mem_filter.1 hP₂𝒮).2.1
      (mem_filter.1 hP₃𝒮).1 (mem_filter.1 hP₃𝒮).2.1
      (hinter_rank2 P₁ hP₁𝒮 P₂ hP₂𝒮 hne12')
      (hinter_rank2 P₁ hP₁𝒮 P₃ hP₃𝒮 hne13')
      (hinter_rank2 P₂ hP₂𝒮 P₃ hP₃𝒮 hne23')
      (Pure P₁) (Pure P₂) (Pure P₃)
      (fun X hX => by rw [hPure_def] at hX; exact ⟨(mem_filter.1 hX).1, (mem_filter.1 hX).2.1,
        (mem_filter.1 hX).2.2 P₂ hP₂𝒮 hne12'.symm, (mem_filter.1 hX).2.2 P₃ hP₃𝒮 hne13'.symm⟩)
      (fun X hX => by rw [hPure_def] at hX; exact ⟨(mem_filter.1 hX).1, (mem_filter.1 hX).2.1,
        (mem_filter.1 hX).2.2 P₁ hP₁𝒮 hne12', (mem_filter.1 hX).2.2 P₃ hP₃𝒮 hne23'.symm⟩)
      (fun X hX => by rw [hPure_def] at hX; exact ⟨(mem_filter.1 hX).1, (mem_filter.1 hX).2.1,
        (mem_filter.1 hX).2.2 P₁ hP₁𝒮 hne13', (mem_filter.1 hX).2.2 P₂ hP₂𝒮 hne23'⟩)
      hWG hEW3
    rw [hGcard] at hinj
    have hprod_r : ((Pure P₁).card : ℝ) * ((Pure P₂).card : ℝ) * ((Pure P₃).card : ℝ) *
        (occurs G W : ℝ) ≤ 8 * (t : ℝ) ^ 3 := by
      have : ((Pure P₁).card : ℝ) * ((Pure P₂).card : ℝ) * ((Pure P₃).card : ℝ) *
          (occurs G W : ℝ) ≤ (2 * (t : ℝ)) ^ 3 := by exact_mod_cast hinj
      linarith
    have hp_lo : ∀ P ∈ 𝒮', (2 / 100 : ℝ) * (t : ℝ) ≤ ((Pure P).card : ℝ) := fun P hP => by
      rw [h𝒮'_def] at hP
      have : (t : ℝ) ≤ 50 * ((Pure P).card : ℝ) := by exact_mod_cast (mem_filter.1 hP).2
      linarith
    have hsum_pure : (81 / 100 : ℝ) * (t : ℝ) <
        ((Pure P₁).card : ℝ) + ((Pure P₂).card : ℝ) + ((Pure P₃).card : ℝ) := by
      have h1 : A'set.card = Multi.card + (Pure P₁).card + (Pure P₂).card + (Pure P₃).card := by
        rw [hA'set_card, h𝒮'eq, sum_insert (by simp [hne12', hne13']), sum_insert (by simp [hne23']),
          sum_singleton]; omega
      have h2 : (A'set.card : ℝ) = (Multi.card : ℝ) + ((Pure P₁).card : ℝ) +
          ((Pure P₂).card : ℝ) + ((Pure P₃).card : ℝ) := by rw [h1]; push_cast; ring
      have hM_r : (Multi.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hMulti_le
      rw [hA'eqA] at h2
      linarith
    have hpl := three_pure_product_lower ht_pos hsum_pure
      (hp_lo P₁ hP₁𝒮') (hp_lo P₂ hP₂𝒮') (hp_lo P₃ hP₃𝒮')
      (hPure_hi P₁ hP₁𝒮) (hPure_hi P₂ hP₂𝒮) (hPure_hi P₃ hP₃𝒮)
    have hW_r : (23000 : ℝ) < (occurs G W : ℝ) := by
      have : (U.card : ℝ) < (occurs G W : ℝ) := by exact_mod_cast hWgt
      linarith
    have ht3 : 0 < (t : ℝ) ^ 3 := by positivity
    have hmul : (828 / 1000000 : ℝ) * (t : ℝ) ^ 3 * (23000 : ℝ) <
        ((Pure P₁).card : ℝ) * ((Pure P₂).card : ℝ) * ((Pure P₃).card : ℝ) * (occurs G W : ℝ) :=
      mul_lt_mul'' hpl hW_r (by positivity) (by positivity)
    linarith

/-- Normalized form: if every triple containing a seed in `ℒ` is coplanar and every line in `ℒ`
has size `≥ 71` with closed constituent singletons, then `ℒ.card ≤ 4` and if `3 ≤ ℒ.card` all
lines in `ℒ` lie in a single rank-3 plane. -/
theorem at_most_four_coplanar_long_lines_norm
    {G : Finset (Finset α)} {U : Finset α} {t : ℕ}
    (hnorm : Normalized G U (chainRank G))
    (hGcard : G.card = 2 * t) (ht_pos : 0 < t)
    (ht_freq : ∀ x ∈ U, t ≤ pointOccurs G x)
    (hcap69 : ∀ P ∈ G, chainRank G P = 3 → (occurs G P : ℝ) < (69 / 100 : ℝ) * (t : ℝ))
    (ℒ : Finset (Finset α))
    (hℒ : ∀ L ∈ ℒ, L ∈ G ∧ chainRank G L = 2 ∧ 71 ≤ L.card ∧ ∀ x ∈ L, {x} ∈ G)
    (hseed_exists : ℒ.Nonempty → ∃ H₀ ∈ ℒ, ∀ L₁ ∈ ℒ, ∀ L₂ ∈ ℒ,
      H₀ ≠ L₁ → H₀ ≠ L₂ → L₁ ≠ L₂ →
      ∃ P ∈ G, chainRank G P = 3 ∧ H₀ ⊆ P ∧ L₁ ⊆ P ∧ L₂ ⊆ P) :
    ℒ.card ≤ 4 ∧
      (3 ≤ ℒ.card → ∃ P ∈ G, chainRank G P = 3 ∧ ∀ L ∈ ℒ, L ⊆ P) := by
  have hcoplanar : 3 ≤ ℒ.card → ∃ P ∈ G, chainRank G P = 3 ∧ ∀ L ∈ ℒ, L ⊆ P := by
    intro h3
    obtain ⟨H₀, hH₀ℒ, htr⟩ := hseed_exists (card_pos.1 (by omega))
    have hrest : 2 ≤ (ℒ.erase H₀).card := by rw [card_erase_of_mem hH₀ℒ]; omega
    obtain ⟨L₁, hL₁e, L₂, hL₂e, hne12⟩ := one_lt_card.1 (by omega : 1 < (ℒ.erase H₀).card)
    have hL₁ℒ := mem_of_mem_erase hL₁e
    have hL₂ℒ := mem_of_mem_erase hL₂e
    have hne01 : H₀ ≠ L₁ := (mem_erase.1 hL₁e).1.symm
    have hne02 : H₀ ≠ L₂ := (mem_erase.1 hL₂e).1.symm
    obtain ⟨P, hPG, hrP, h0P, h1P, h2P⟩ := htr L₁ hL₁ℒ L₂ hL₂ℒ hne01 hne02 hne12
    refine ⟨P, hPG, hrP, fun L hLℒ => ?_⟩
    by_cases hL0 : L = H₀
    · exact hL0 ▸ h0P
    · by_cases hL1 : L = L₁
      · exact hL1 ▸ h1P
      · obtain ⟨P', hP'G, hrP', h0P', h1P', hLP'⟩ := htr L₁ hL₁ℒ L hLℒ hne01 (Ne.symm hL0) (Ne.symm hL1)
        have hEq := unique_rank_three_plane_of_two_lines hnorm
          (hℒ H₀ hH₀ℒ).1 (hℒ H₀ hH₀ℒ).2.1 (hℒ L₁ hL₁ℒ).1 (hℒ L₁ hL₁ℒ).2.1 hne01
          hPG hrP h0P h1P hP'G hrP' h0P' h1P'
        exact hEq ▸ hLP'
  refine ⟨?_, hcoplanar⟩
  by_contra hgt4
  push Not at hgt4
  obtain ⟨P, hPG, hrP, hsubP⟩ := hcoplanar (by omega)
  obtain ⟨𝒮5, h𝒮5sub, h𝒮5card⟩ := exists_subset_card_eq (by omega : 5 ≤ ℒ.card)
  have hL_lo : ∀ L ∈ 𝒮5, 69 * t ≤ 70 * occurs G L := by
    intro L hL
    obtain ⟨hLG, hrL, hk71, hsing⟩ := hℒ L (h𝒮5sub hL)
    have hnat := rank_two_occurs_lower_nat hnorm hLG hrL hsing ht_freq
    rw [hGcard] at hnat
    have hoccle : occurs G L ≤ 2 * t := hGcard ▸ card_filter_le _ _
    have hL1 : 1 ≤ L.card := by omega
    have h1 : (L.card - 1) * t ≤ (L.card - 1) * occurs G L + t := by
      zify [hL1, hoccle] at hnat ⊢; nlinarith
    have h2 : (L.card - 1) * (t - occurs G L) ≤ t := by
      by_cases hle : t ≤ occurs G L
      · simp [Nat.sub_eq_zero_of_le hle]
      · have h3 : (L.card - 1) * (t - occurs G L) + (L.card - 1) * occurs G L = (L.card - 1) * t := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        omega
    have h3 : 70 * (t - occurs G L) ≤ t := (Nat.mul_le_mul_right _ (by omega : 70 ≤ L.card - 1)).trans h2
    omega
  have hsum_up : ∑ L ∈ 𝒮5, occurs G L ≤ 2 * t + 4 * occurs G P := by
    have hrew : ∑ L ∈ 𝒮5, occurs G L = ∑ X ∈ G, (𝒮5.filter (· ⊆ X)).card := by
      simp only [occurs, card_filter]; exact sum_comm
    rw [hrew]
    have hpt : ∀ X ∈ G, (𝒮5.filter (· ⊆ X)).card ≤ 1 + (if P ⊆ X then 4 else 0) := by
      intro X hXG
      by_cases hPX : P ⊆ X
      · rw [ite_eq_left hPX]
        exact (card_le_card (filter_subset _ _)).trans (by omega)
      · rw [ite_eq_right hPX, add_zero, card_le_one]
        intro L₁ hL₁ L₂ hL₂; by_contra hne
        have h1 := hℒ L₁ (h𝒮5sub (mem_filter.1 hL₁).1)
        have h2 := hℒ L₂ (h𝒮5sub (mem_filter.1 hL₂).1)
        have hI : P ∩ X ∈ G := hnorm.closed hPG hXG
        have hL1I : L₁ ⊆ P ∩ X := subset_inter (hsubP L₁ (h𝒮5sub (mem_filter.1 hL₁).1)) (mem_filter.1 hL₁).2
        have hL2I : L₂ ⊆ P ∩ X := subset_inter (hsubP L₂ (h𝒮5sub (mem_filter.1 hL₂).1)) (mem_filter.1 hL₂).2
        have hssub : L₁ ⊂ P ∩ X := Finset.ssubset_iff_subset_ne.2 ⟨hL1I, fun hEq => by
          have := hnorm.mono h2.1 h1.1 (Finset.ssubset_iff_subset_ne.2 ⟨hEq ▸ hL2I, Ne.symm hne⟩); omega⟩
        have hrI : 3 ≤ chainRank G (P ∩ X) := by have := hnorm.mono h1.1 hI hssub; omega
        have hEq : P ∩ X = P := by
          by_contra hneP
          have := hnorm.mono hI hPG (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, hneP⟩); omega
        exact hPX (hEq ▸ inter_subset_right)
    calc ∑ X ∈ G, (𝒮5.filter (· ⊆ X)).card
        ≤ ∑ X ∈ G, (1 + (if P ⊆ X then 4 else 0)) := sum_le_sum hpt
      _ = G.card + 4 * occurs G P := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_ite, sum_const_zero,
            add_zero, sum_const, smul_eq_mul, Nat.mul_comm]; rfl
      _ = 2 * t + 4 * occurs G P := by rw [hGcard]
  have hsum_lo : 5 * (69 * t) ≤ 70 * ∑ L ∈ 𝒮5, occurs G L := by
    rw [mul_sum]
    calc 5 * (69 * t) = ∑ _L ∈ 𝒮5, (69 * t) := by rw [sum_const, smul_eq_mul, h𝒮5card]
      _ ≤ ∑ L ∈ 𝒮5, 70 * occurs G L := sum_le_sum hL_lo
  have hcap := hcap69 P hPG hrP
  have hsum_r : (5 * (69 * t) : ℝ) ≤ 70 * (2 * (t : ℝ) + 4 * (occurs G P : ℝ)) := by
    have hnat : 5 * (69 * t) ≤ 70 * (2 * t + 4 * occurs G P) := hsum_lo.trans (Nat.mul_le_mul_left 70 hsum_up)
    exact_mod_cast hnat
  have htr_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 ht_pos
  linarith

/-- Normalized form of marginal propagation through ranks 3, 4, 5. -/
theorem marginal_propagation_exterior_norm
    {G : Finset (Finset α)} {U E : Finset α} {t b₀ : ℕ}
    (hnorm : Normalized G U (chainRank G))
    (hGcard : G.card = 2 * t) (htbig : 437000 < t) (ht19 : 19 * U.card < t)
    (ht_freq : ∀ x ∈ U, t ≤ pointOccurs G x)
    (hcap69 : ∀ P ∈ G, chainRank G P = 3 → (occurs G P : ℝ) < (69 / 100 : ℝ) * (t : ℝ))
    (hEU : E ⊆ U)
    (hb₀ : ∀ A ∈ G, chainRank G A ≤ 2 → (A ∩ E).card ≤ b₀) :
    (E.card : ℝ) ≤ (34763 / 1000 : ℝ) * (b₀ : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    have : 0 < t := by omega
    exact_mod_cast this
  have hstep : ∀ {X : Finset α} {b : ℝ}, X ∈ G →
      (∀ Y ∈ G, Y ⊂ X → ((Y ∩ E).card : ℝ) ≤ b) →
      ((X ∩ E).card : ℝ) * ((t : ℝ) - (occurs G X : ℝ)) ≤ b * (2 * (t : ℝ) - (occurs G X : ℝ)) := by
    intro X b hXG hprop
    have hsum1 : (X ∩ E).card * t ≤ ∑ x ∈ X ∩ E, pointOccurs G x := by
      calc (X ∩ E).card * t = ∑ _x ∈ X ∩ E, t := by simp
        _ ≤ ∑ x ∈ X ∩ E, pointOccurs G x := sum_le_sum fun x hx => ht_freq x (hEU (mem_inter.1 hx).2)
    rw [point_double_count] at hsum1
    have hsum1_r : ((X ∩ E).card : ℝ) * (t : ℝ) ≤ ∑ A ∈ G, (((X ∩ E) ∩ A).card : ℝ) := by
      rw [← Nat.cast_sum]; exact_mod_cast hsum1
    have hpt : ∀ A ∈ G, (((X ∩ E) ∩ A).card : ℝ) ≤
        if X ⊆ A then ((X ∩ E).card : ℝ) else b := by
      intro A hAG
      by_cases hXA : X ⊆ A
      · rw [ite_eq_left hXA, inter_eq_left.2 (inter_subset_left.trans hXA)]
      · rw [ite_eq_right hXA]
        have hI : X ∩ A ∈ G := hnorm.closed hXG hAG
        have hssub : X ∩ A ⊂ X := Finset.ssubset_iff_subset_ne.2
          ⟨inter_subset_left, fun hEq => hXA (hEq ▸ inter_subset_right)⟩
        rw [show (X ∩ E) ∩ A = (X ∩ A) ∩ E by ext z; simp [and_left_comm, and_comm]]
        exact hprop (X ∩ A) hI hssub
    have hsum2 : ∑ A ∈ G, (((X ∩ E) ∩ A).card : ℝ) ≤
        ((X ∩ E).card : ℝ) * (occurs G X : ℝ) + b * (2 * (t : ℝ) - (occurs G X : ℝ)) := by
      calc ∑ A ∈ G, (((X ∩ E) ∩ A).card : ℝ)
          ≤ ∑ A ∈ G, (if X ⊆ A then ((X ∩ E).card : ℝ) else b) := sum_le_sum hpt
        _ = (∑ A ∈ G.filter (X ⊆ ·), ((X ∩ E).card : ℝ)) +
              (∑ A ∈ G.filter (fun A => ¬ X ⊆ A), b) := by
            rw [← sum_filter_add_sum_filter_not G (X ⊆ ·)]
            congr 1
            · refine sum_congr rfl fun A hA => ite_eq_left (mem_filter.1 hA).2
            · refine sum_congr rfl fun A hA => ite_eq_right (mem_filter.1 hA).2
        _ = (occurs G X : ℝ) * ((X ∩ E).card : ℝ) +
              ((G.filter (fun A => ¬ X ⊆ A)).card : ℝ) * b := by
            simp only [sum_const, nsmul_eq_mul, occurs]
        _ = ((X ∩ E).card : ℝ) * (occurs G X : ℝ) + b * (2 * (t : ℝ) - (occurs G X : ℝ)) := by
            have hp := filter_partition G (X ⊆ ·)
            change occurs G X + (G.filter (fun A => ¬ X ⊆ A)).card = G.card at hp
            rw [hGcard] at hp
            have hpr : (occurs G X : ℝ) + ((G.filter (fun A => ¬ X ⊆ A)).card : ℝ) = 2 * (t : ℝ) := by
              exact_mod_cast hp
            rw [show ((G.filter (fun A => ¬ X ⊆ A)).card : ℝ) = 2 * (t : ℝ) - (occurs G X : ℝ) by linarith]
            ring
    linarith
  have hb0_nn : (0 : ℝ) ≤ (b₀ : ℝ) := by positivity
  have hr3 : ∀ A ∈ G, chainRank G A ≤ 3 → ((A ∩ E).card : ℝ) ≤ (131 / 31 : ℝ) * (b₀ : ℝ) := by
    intro A hAG hrA
    by_cases h2 : chainRank G A ≤ 2
    · have : ((A ∩ E).card : ℝ) ≤ (b₀ : ℝ) := by exact_mod_cast hb₀ A hAG h2
      linarith
    · have hcap := hcap69 A hAG (by omega)
      have hst := hstep (b := (b₀ : ℝ)) hAG (fun Y hYG hss => by
        have := hnorm.mono hYG hAG hss; exact_mod_cast hb₀ Y hYG (by omega))
      have hpos : 0 < (t : ℝ) - (occurs G A : ℝ) := by linarith
      have h1 : 2 * (t : ℝ) - (occurs G A : ℝ) ≤ (131 / 31 : ℝ) * ((t : ℝ) - (occurs G A : ℝ)) := by linarith
      nlinarith
  have hr4 : ∀ A ∈ G, chainRank G A ≤ 4 →
      ((A ∩ E).card : ℝ) ≤ (37 / 18 : ℝ) * ((131 / 31 : ℝ) * (b₀ : ℝ)) := by
    intro A hAG hrA
    by_cases h3 : chainRank G A ≤ 3
    · have := hr3 A hAG h3; linarith
    · have hcap := card_fiber_le_of_rank_four G (G.filter (A ⊆ ·)) hnorm.closed
        (chainRank G) hnorm.mono hnorm.top hAG (by omega) (E := U \ A)
        (fun X hX => ⟨(mem_filter.1 hX).1, (mem_filter.1 hX).2,
          sdiff_subset_sdiff (hnorm.subset X (mem_filter.1 hX).1) Subset.rfl⟩)
      have hApos : 1 ≤ A.card := (by omega : 1 ≤ chainRank G A).trans chainRank_le_card
      have hAU : A.card ≤ U.card := card_le_card (hnorm.subset A hAG)
      have hUC : (U \ A).card = U.card - A.card := card_sdiff_of_subset (hnorm.subset A hAG)
      have hocc_le_n : occurs G A ≤ U.card := by change occurs G A ≤ (U \ A).card + 1 at hcap; omega
      have hocc_r : 19 * (occurs G A : ℝ) < (t : ℝ) := by
        have : 19 * occurs G A < t := by omega
        exact_mod_cast this
      have hst := hstep (b := (131 / 31 : ℝ) * (b₀ : ℝ)) hAG (fun Y hYG hss => by
        have := hnorm.mono hYG hAG hss; exact hr3 Y hYG (by omega))
      have hpos : 0 < (t : ℝ) - (occurs G A : ℝ) := by linarith
      have h1 : 2 * (t : ℝ) - (occurs G A : ℝ) ≤ (37 / 18 : ℝ) * ((t : ℝ) - (occurs G A : ℝ)) := by linarith
      have hbr_nn : 0 ≤ (131 / 31 : ℝ) * (b₀ : ℝ) := by positivity
      nlinarith
  have hr5 : ∀ A ∈ G, ((A ∩ E).card : ℝ) ≤
      (2001 / 1000 : ℝ) * ((37 / 18 : ℝ) * ((131 / 31 : ℝ) * (b₀ : ℝ))) := by
    intro A hAG
    have htop := hnorm.top A hAG
    by_cases h4 : chainRank G A ≤ 4
    · have := hr4 A hAG h4; linarith
    · have hocc1 : occurs G A = 1 := by
        unfold occurs
        have hEq : G.filter (A ⊆ ·) = {A} := by
          ext X; simp only [mem_filter, mem_singleton]
          constructor
          · rintro ⟨hXG, hAX⟩
            by_contra hne
            have := hnorm.mono hAG hXG (Finset.ssubset_iff_subset_ne.2 ⟨hAX, Ne.symm hne⟩)
            have := hnorm.top X hXG; omega
          · rintro rfl; exact ⟨hAG, Subset.rfl⟩
        rw [hEq, card_singleton]
      have hst := hstep (b := (37 / 18 : ℝ) * ((131 / 31 : ℝ) * (b₀ : ℝ))) hAG (fun Y hYG hss => by
        have := hnorm.mono hYG hAG hss; exact hr4 Y hYG (by omega))
      rw [hocc1] at hst
      have htbig_r : (437000 : ℝ) < (t : ℝ) := by exact_mod_cast htbig
      have hpos : 0 < (t : ℝ) - 1 := by linarith
      have h1 : 2 * (t : ℝ) - 1 ≤ (2001 / 1000 : ℝ) * ((t : ℝ) - 1) := by linarith
      have hbr_nn : 0 ≤ (37 / 18 : ℝ) * ((131 / 31 : ℝ) * (b₀ : ℝ)) := by positivity
      have hst' : ((A ∩ E).card : ℝ) * ((t : ℝ) - 1) ≤
          (37 / 18 : ℝ) * ((131 / 31 : ℝ) * (b₀ : ℝ)) * (2 * (t : ℝ) - 1) := by
        simpa using hst
      nlinarith
  have havg : E.card * t ≤ ∑ A ∈ G, (E ∩ A).card := by
    rw [← point_double_count]
    calc E.card * t = ∑ _x ∈ E, t := by simp
      _ ≤ ∑ x ∈ E, pointOccurs G x := sum_le_sum fun x hx => ht_freq x (hEU hx)
  have havg_r : (E.card : ℝ) * (t : ℝ) ≤
      2 * (t : ℝ) * ((2001 / 1000 : ℝ) * ((37 / 18 : ℝ) * ((131 / 31 : ℝ) * (b₀ : ℝ)))) := by
    have h1 : (E.card : ℝ) * (t : ℝ) ≤ ∑ A ∈ G, ((A ∩ E).card : ℝ) := by
      have hsw : ∑ A ∈ G, (E ∩ A).card = ∑ A ∈ G, (A ∩ E).card :=
        sum_congr rfl fun A _ => by rw [inter_comm]
      rw [hsw] at havg
      rw [← Nat.cast_sum]; exact_mod_cast havg
    have h2 : ∑ A ∈ G, ((A ∩ E).card : ℝ) ≤
        (G.card : ℝ) * ((2001 / 1000 : ℝ) * ((37 / 18 : ℝ) * ((131 / 31 : ℝ) * (b₀ : ℝ)))) := by
      calc ∑ A ∈ G, ((A ∩ E).card : ℝ)
          ≤ ∑ _A ∈ G, ((2001 / 1000 : ℝ) * ((37 / 18 : ℝ) * ((131 / 31 : ℝ) * (b₀ : ℝ)))) :=
            sum_le_sum hr5
        _ = (G.card : ℝ) * _ := by simp
    have hGr : (G.card : ℝ) = 2 * (t : ℝ) := by exact_mod_cast hGcard
    rw [hGr] at h2
    linarith
  have hcoef : (2 : ℝ) * ((2001 / 1000 : ℝ) * ((37 / 18 : ℝ) * (131 / 31 : ℝ))) ≤ (34763 / 1000 : ℝ) := by
    norm_num
  nlinarith

end NormalizedHelpers

/-! ## Scalar margin helpers for the four bootstrap stages -/

section StageMargins

private lemma stage_margins_2 {n t : ℝ} (hn : 23000 ≤ n) (ht : 19 * n < t) :
    let lam : ℝ := 2 / 170 + 1 / 2046
    n < (1 - 3 * lam) * t - 18 * n + 8 * (89 / 1000) * n ∧
    n < (1 - 3 * lam - 12 / 100) * t - 14 * n ∧
    (81 / 100) * t < (1 - lam) * t - 3 * n := by
  dsimp only; refine ⟨by linarith, by linarith, by linarith⟩

private lemma stage_margins_3 {n t : ℝ} (hn : 23000 ≤ n) (ht : 19 * n < t) :
    let lam : ℝ := 2 / 100 + 1 / 4254
    n < (1 - 3 * lam) * t - 18 * n + 8 * (185 / 1000) * n ∧
    n < (1 - 3 * lam - 12 / 100) * t - 14 * n ∧
    (81 / 100) * t < (1 - lam) * t - 3 * n := by
  dsimp only; refine ⟨by linarith, by linarith, by linarith⟩

private lemma stage_margins_4 {n t : ℝ} (hn : 23000 ≤ n) (ht : 19 * n < t) :
    let lam : ℝ := 2 / 70 + 1 / 4875
    n < (1 - 3 * lam) * t - 18 * n + 8 * (212 / 1000) * n ∧
    n < (1 - 3 * lam - 12 / 100) * t - 14 * n ∧
    (81 / 100) * t < (1 - lam) * t - 3 * n := by
  dsimp only; refine ⟨by linarith, by linarith, by linarith⟩

private lemma stage1_margins {n t b : ℝ} (hn : 23000 ≤ n) (ht : 19 * n < t)
    (hb : 424 ≤ b) (hsq : 784 * n ≤ 100 * b ^ 2) :
    n < (1 - 3 * (3 / b)) * t - 18 * n + 4 * (6 * b + 3) ∧
    n < (1 - 3 * (3 / b) - 12 / 100) * t - 14 * n ∧
    (81 / 100) * t < (1 - 3 / b) * t - 3 * n := by
  have hb0 : 0 < b := by linarith
  have h3b : 3 / b ≤ 3 / 424 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hb
  have h9b : 9 / b ≤ 9 / 424 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hb
  have hpos1 : (0 : ℝ) < 1 - 3 * (3 / b) := by linarith
  have hpos2 : (0 : ℝ) < 1 - 3 * (3 / b) - 12 / 100 := by linarith
  have ht1 : (1 - 3 * (3 / b)) * (19 * n) < (1 - 3 * (3 / b)) * t := mul_lt_mul_of_pos_left ht hpos1
  have ht2 : (1 - 3 * (3 / b) - 12 / 100) * (19 * n) < (1 - 3 * (3 / b) - 12 / 100) * t :=
    mul_lt_mul_of_pos_left ht hpos2
  have hmul : 171 * n / b < 24 * b + 12 := by
    rw [div_lt_iff₀ hb0]; nlinarith
  have hrew : (1 - 3 * (3 / b)) * (19 * n) = 19 * n - 171 * n / b := by ring
  refine ⟨by linarith, by nlinarith, by nlinarith⟩

private lemma stage1_b1_upper {n b : ℝ} (hn : 23000 ≤ n) (_hb1 : 1 ≤ b)
    (hsq : 100 * (b - 1) ^ 2 ≤ 784 * n) : b < (18514 / 1000000 : ℝ) * n := by
  have hlt1 : b - 1 < (1847 / 100000 : ℝ) * n := by
    by_contra hge
    push Not at hge
    have h1 : ((1847 / 100000 : ℝ) * n) ^ 2 ≤ (b - 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hge 2
    have h2 : 784 * n < 100 * ((1847 / 100000 : ℝ) * n) ^ 2 := by
      have hsqn : 23000 * n ≤ n ^ 2 := by nlinarith
      nlinarith
    linarith
  linarith

end StageMargins

/-- **Four-stage high-mass bootstrap (`frankl-23000-high-mass.md`, stages 1–4):**
For any `FranklHeightSix.IsMinimum 6 F` with `n ≥ 23,000` and `t = |F| / 2 > 19 n`, the set `ℒ`
of all rank-2 lines of size `≥ 71` in `complementFamily F` satisfies:
- `1 ≤ ℒ.card ≤ 4`;
- if `3 ≤ ℒ.card`, all lines in `ℒ` lie in a common rank-3 plane;
- their exterior `U \ ℒ.biUnion id` has cardinality `≤ 2434`. -/
theorem high_mass_near_cover_lines {F : Finset (Finset ℕ)}
    (hF : FranklHeightSix.IsMinimum 6 F)
    (hn : 23000 ≤ (FranklHeightSix.ground F).card)
    (ht19 : 19 * (FranklHeightSix.ground F).card < F.card / 2) :
    let G := complementFamily F
    let U := FranklHeightSix.ground F
    let ℒ := G.filter (fun L => chainRank G L = 2 ∧ 71 ≤ L.card)
    1 ≤ ℒ.card ∧ ℒ.card ≤ 4 ∧
      (3 ≤ ℒ.card → ∃ P ∈ G, chainRank G P = 3 ∧ ∀ L ∈ ℒ, L ⊆ P) ∧
      (U \ ℒ.biUnion id).card ≤ 2434 := by
  dsimp only
  obtain ⟨hnorm, hGcard, _, _, ht_freq⟩ := isMinimum_complement_params hF
  have ht_ge : 365700 ≤ F.card / 2 := by omega
  have htbig : 437000 < F.card / 2 := by omega
  have hcap69 : ∀ P ∈ complementFamily F, chainRank (complementFamily F) P = 3 →
      (occurs (complementFamily F) P : ℝ) < (69 / 100 : ℝ) * (F.card / 2 : ℕ) :=
    fun P hP hrP => isMinimum_rank_three_occupancy_cap_69 hF ht_ge hP hrP
  have hnr : (23000 : ℝ) ≤ ((FranklHeightSix.ground F).card : ℝ) := by exact_mod_cast hn
  have htr : 19 * ((FranklHeightSix.ground F).card : ℝ) < ((F.card / 2 : ℕ) : ℝ) := by exact_mod_cast ht19
  -- Reusable seeded stage helper.
  have seeded_stage : ∀ {H : Finset ℕ} {α lam : ℝ} {b₀ : ℕ},
      H ∈ complementFamily F → chainRank (complementFamily F) H = 2 →
      b₀ + 1 ≤ H.card → 70 ≤ b₀ →
      α * ((FranklHeightSix.ground F).card : ℝ) < (H.card : ℝ) →
      2 / (b₀ : ℝ) + 1 / ((H.card - 1 : ℕ) : ℝ) ≤ lam →
      ((FranklHeightSix.ground F).card : ℝ) <
        (1 - 3 * lam) * ((F.card / 2 : ℕ) : ℝ) - 18 * ((FranklHeightSix.ground F).card : ℝ) +
          8 * α * ((FranklHeightSix.ground F).card : ℝ) →
      ((FranklHeightSix.ground F).card : ℝ) <
        (1 - 3 * lam - 12 / 100) * ((F.card / 2 : ℕ) : ℝ) - 14 * ((FranklHeightSix.ground F).card : ℝ) →
      (81 / 100 : ℝ) * ((F.card / 2 : ℕ) : ℝ) <
        (1 - lam) * ((F.card / 2 : ℕ) : ℝ) - 3 * ((FranklHeightSix.ground F).card : ℝ) →
      let ℒ := (complementFamily F).filter (fun L => chainRank (complementFamily F) L = 2 ∧ b₀ + 1 ≤ L.card)
      ℒ.card ≤ 4 ∧
        (3 ≤ ℒ.card → ∃ P ∈ complementFamily F, chainRank (complementFamily F) P = 3 ∧ ∀ L ∈ ℒ, L ⊆ P) ∧
        (((FranklHeightSix.ground F) \ ℒ.biUnion id).card : ℝ) ≤ (34763 / 1000 : ℝ) * (b₀ : ℝ) := by
    intro H α lam b₀ hH hrH hHb0 hb070 hHα hlam hres3 hres2 hpure
    dsimp only
    let ℒ := (complementFamily F).filter (fun L => chainRank (complementFamily F) L = 2 ∧ b₀ + 1 ≤ L.card)
    have hHℒ : H ∈ ℒ := mem_filter.2 ⟨hH, hrH, hHb0⟩
    have hseed : ∀ L₁ ∈ ℒ, ∀ L₂ ∈ ℒ, H ≠ L₁ → H ≠ L₂ → L₁ ≠ L₂ →
        ∃ P ∈ complementFamily F, chainRank (complementFamily F) P = 3 ∧ H ⊆ P ∧ L₁ ⊆ P ∧ L₂ ⊆ P := by
      intro L₁ hL₁ℒ L₂ hL₂ℒ hne01 hne02 hne12
      by_contra hnoncop
      push Not at hnoncop
      have hL₁ := mem_filter.1 hL₁ℒ
      have hL₂ := mem_filter.1 hL₂ℒ
      have hb0_pos : (0 : ℝ) < (b₀ : ℝ) := by positivity
      have hinv1 : 1 / ((L₁.card - 1 : ℕ) : ℝ) ≤ 1 / (b₀ : ℝ) :=
        one_div_le_one_div_of_le hb0_pos (by exact_mod_cast (by omega : b₀ ≤ L₁.card - 1))
      have hinv2 : 1 / ((L₂.card - 1 : ℕ) : ℝ) ≤ 1 / (b₀ : ℝ) :=
        one_div_le_one_div_of_le hb0_pos (by exact_mod_cast (by omega : b₀ ≤ L₂.card - 1))
      exact noncoplanar_triple_excluded_norm hnorm hGcard ht_freq hn ht19 hcap69
        hH hrH (by omega) (isMinimum_long_line_singletons hF hH hrH (by omega))
        hL₁.1 hL₁.2.1 (by omega) (isMinimum_long_line_singletons hF hL₁.1 hL₁.2.1 (by omega))
        hL₂.1 hL₂.2.1 (by omega) (isMinimum_long_line_singletons hF hL₂.1 hL₂.2.1 (by omega))
        hne01 hne02 hne12 (fun P hPG hrP ⟨a, b, c⟩ => hnoncop P hPG hrP a b c)
        (lam := lam) (B_sum := 2 * α * ((FranklHeightSix.ground F).card : ℝ))
        (by
          have h2b : 1 / (b₀ : ℝ) + 1 / (b₀ : ℝ) = 2 / (b₀ : ℝ) := by ring
          linarith)
        (fun P₁₂ P₁₃ P₂₃ _ _ hH12 _ _ _ hH13 _ _ _ _ _ => by
          have c1 : (H.card : ℝ) ≤ (P₁₂.card : ℝ) := by exact_mod_cast card_le_card hH12
          have c2 : (H.card : ℝ) ≤ (P₁₃.card : ℝ) := by exact_mod_cast card_le_card hH13
          have c3 : (0 : ℝ) ≤ (P₂₃.card : ℝ) := by positivity
          linarith)
        (by linarith) hres2 hpure
    have ⟨hc4, hcop⟩ := at_most_four_coplanar_long_lines_norm hnorm hGcard (by omega) ht_freq hcap69 ℒ
      (fun L hL => ⟨(mem_filter.1 hL).1, (mem_filter.1 hL).2.1, by have := (mem_filter.1 hL).2.2; omega,
        isMinimum_long_line_singletons hF (mem_filter.1 hL).1 (mem_filter.1 hL).2.1
          (by have := (mem_filter.1 hL).2.2; omega)⟩)
      (fun _ => ⟨H, hHℒ, hseed⟩)
    have hE := marginal_propagation_exterior_norm hnorm hGcard htbig ht19 ht_freq hcap69
      (E := FranklHeightSix.ground F \ ℒ.biUnion id) sdiff_subset (b₀ := b₀)
      (fun A hAG hrA => by
        by_cases hA2 : chainRank (complementFamily F) A = 2
        · by_cases hbig : b₀ + 1 ≤ A.card
          · have hAℒ : A ∈ ℒ := mem_filter.2 ⟨hAG, hA2, hbig⟩
            have h0 : A ∩ (FranklHeightSix.ground F \ ℒ.biUnion id) = ∅ := by
              ext x; simp only [mem_inter, mem_sdiff, mem_biUnion, id_eq, notMem_empty, iff_false]
              rintro ⟨hxA, _, hnot⟩; exact hnot ⟨A, hAℒ, hxA⟩
            simp [h0]
          · exact (card_le_card inter_subset_left).trans (by omega)
        · rcases (show chainRank (complementFamily F) A = 0 ∨ chainRank (complementFamily F) A = 1 by omega) with h0 | h1
          · have hA0 : A = ∅ := by
              by_contra hne
              have := hnorm.mono hnorm.zero hAG (empty_ssubset.2 (nonempty_iff_ne_empty.2 hne))
              rw [chainRank_empty] at this; omega
            simp [hA0]
          · have hc1 := isMinimum_rank_one_card_eq_one hF hAG h1
            exact (card_le_card inter_subset_left).trans (by omega))
    exact ⟨hc4, hcop, hE⟩
  -- Reusable pigeonhole helper.
  have pigeon : ∀ {ℒ : Finset (Finset ℕ)} {α : ℝ},
      (∀ L ∈ ℒ, L ⊆ FranklHeightSix.ground F) → ℒ.card ≤ 4 → 0 ≤ α →
      (((FranklHeightSix.ground F) \ ℒ.biUnion id).card : ℝ) <
        (1 - 4 * α) * ((FranklHeightSix.ground F).card : ℝ) →
      ∃ H ∈ ℒ, α * ((FranklHeightSix.ground F).card : ℝ) < (H.card : ℝ) := by
    intro ℒ α hsubU hc4 hα0 hE
    have hbiSub : ℒ.biUnion id ⊆ FranklHeightSix.ground F := biUnion_subset.2 fun L hL => hsubU L hL
    have hcard_u : (ℒ.biUnion id).card + (FranklHeightSix.ground F \ ℒ.biUnion id).card =
        (FranklHeightSix.ground F).card := by
      have := card_sdiff_add_card_eq_card hbiSub; omega
    have hbi_r : 4 * α * ((FranklHeightSix.ground F).card : ℝ) < ((ℒ.biUnion id).card : ℝ) := by
      have : ((ℒ.biUnion id).card : ℝ) + ((FranklHeightSix.ground F \ ℒ.biUnion id).card : ℝ) =
          ((FranklHeightSix.ground F).card : ℝ) := by exact_mod_cast hcard_u
      linarith
    have hsum_ge : ((ℒ.biUnion id).card : ℝ) ≤ ∑ L ∈ ℒ, (L.card : ℝ) := by
      rw [← Nat.cast_sum]; exact_mod_cast card_biUnion_le
    by_contra hno
    push Not at hno
    have hsum_le : ∑ L ∈ ℒ, (L.card : ℝ) ≤ (ℒ.card : ℝ) * (α * ((FranklHeightSix.ground F).card : ℝ)) := by
      calc ∑ L ∈ ℒ, (L.card : ℝ) ≤ ∑ _L ∈ ℒ, (α * ((FranklHeightSix.ground F).card : ℝ)) := sum_le_sum hno
        _ = (ℒ.card : ℝ) * (α * ((FranklHeightSix.ground F).card : ℝ)) := by simp
    have h4r : (ℒ.card : ℝ) ≤ 4 := by exact_mod_cast hc4
    have hαn : 0 ≤ α * ((FranklHeightSix.ground F).card : ℝ) := by positivity
    nlinarith
  -- **Stage 1:** `b₁ = Nat.sqrt (784 * n / 100) + 1`.
  let b₁ : ℕ := Nat.sqrt (784 * (FranklHeightSix.ground F).card / 100) + 1
  have hb₁_sq_lo : 784 * (FranklHeightSix.ground F).card ≤ 100 * (b₁ * b₁) := by
    have hlt := Nat.lt_succ_sqrt (784 * (FranklHeightSix.ground F).card / 100)
    change 784 * (FranklHeightSix.ground F).card / 100 < b₁ * b₁ at hlt
    omega
  have hb₁_sq_hi : 100 * ((b₁ - 1) * (b₁ - 1)) ≤ 784 * (FranklHeightSix.ground F).card := by
    have hle := Nat.sqrt_le (784 * (FranklHeightSix.ground F).card / 100)
    have hsub : b₁ - 1 = Nat.sqrt (784 * (FranklHeightSix.ground F).card / 100) := by omega
    rw [hsub]; omega
  have hb₁_ge : 424 ≤ b₁ := by
    by_contra hlt
    have : b₁ * b₁ ≤ 423 * 423 := Nat.mul_le_mul (by omega) (by omega)
    omega
  let ℒ₁ := (complementFamily F).filter (fun L => chainRank (complementFamily F) L = 2 ∧ b₁ + 1 ≤ L.card)
  have hℒ₁_trip : ∀ L₁ ∈ ℒ₁, ∀ L₂ ∈ ℒ₁, ∀ L₃ ∈ ℒ₁, L₁ ≠ L₂ → L₁ ≠ L₃ → L₂ ≠ L₃ →
      ∃ P ∈ complementFamily F, chainRank (complementFamily F) P = 3 ∧ L₁ ⊆ P ∧ L₂ ⊆ P ∧ L₃ ⊆ P := by
    intro L₁ hL₁ L₂ hL₂ L₃ hL₃ hne12 hne13 hne23
    by_contra hnoncop
    push Not at hnoncop
    have h1 := mem_filter.1 hL₁
    have h2 := mem_filter.1 hL₂
    have h3 := mem_filter.1 hL₃
    have hb1_pos : (0 : ℝ) < (b₁ : ℝ) := by positivity
    have hinv : ∀ {L : Finset ℕ}, b₁ + 1 ≤ L.card → 1 / ((L.card - 1 : ℕ) : ℝ) ≤ 1 / (b₁ : ℝ) := by
      intro L hL
      exact one_div_le_one_div_of_le hb1_pos (by exact_mod_cast (by omega : b₁ ≤ L.card - 1))
    have h2lines : ∀ {A B P : Finset ℕ}, A ∈ complementFamily F → chainRank (complementFamily F) A = 2 →
        B ∈ complementFamily F → chainRank (complementFamily F) B = 2 →
        A ≠ B → b₁ + 1 ≤ A.card → b₁ + 1 ≤ B.card → A ⊆ P → B ⊆ P → 2 * b₁ + 1 ≤ P.card := by
      intro A B P hAG hrA hBG hrB hne hA hB hAP hBP
      have hsingA := isMinimum_long_line_singletons hF hAG hrA (by omega)
      have hnot : ¬ A ⊆ B := fun hs => by
        have := hnorm.mono hAG hBG (Finset.ssubset_iff_subset_ne.2 ⟨hs, hne⟩); omega
      have hinter : (A ∩ B).card ≤ 1 :=
        rank_two_proper_trace (chainRank (complementFamily F)) hnorm.mono hnorm.zero hAG hrA
          (hnorm.closed hAG hBG) hsingA hnot
      have hu := card_union_add_card_inter A B
      have hle := card_le_card (union_subset hAP hBP)
      omega
    have hb1r_ge : (424 : ℝ) ≤ (b₁ : ℝ) := by exact_mod_cast hb₁_ge
    have hb1_sq_r : 784 * ((FranklHeightSix.ground F).card : ℝ) ≤ 100 * (b₁ : ℝ) ^ 2 := by
      have : (784 * (FranklHeightSix.ground F).card : ℝ) ≤ 100 * ((b₁ * b₁ : ℕ) : ℝ) := by
        exact_mod_cast hb₁_sq_lo
      push_cast at this; linarith
    have hm := stage1_margins hnr htr hb1r_ge hb1_sq_r
    exact noncoplanar_triple_excluded_norm hnorm hGcard ht_freq hn ht19 hcap69
      h1.1 h1.2.1 (by omega) (isMinimum_long_line_singletons hF h1.1 h1.2.1 (by omega))
      h2.1 h2.2.1 (by omega) (isMinimum_long_line_singletons hF h2.1 h2.2.1 (by omega))
      h3.1 h3.2.1 (by omega) (isMinimum_long_line_singletons hF h3.1 h3.2.1 (by omega))
      hne12 hne13 hne23 (fun P hPG hrP ⟨a, b, c⟩ => hnoncop P hPG hrP a b c)
      (lam := 3 / (b₁ : ℝ)) (B_sum := 6 * (b₁ : ℝ) + 3)
      (by
        have h3b : 1 / (b₁ : ℝ) + 1 / (b₁ : ℝ) + 1 / (b₁ : ℝ) = 3 / (b₁ : ℝ) := by ring
        have := hinv h1.2.2; have := hinv h2.2.2; have := hinv h3.2.2; linarith)
      (fun P₁₂ P₁₃ P₂₃ _ _ a1 a2 _ _ b1 b3 _ _ c2 c3 => by
        have p1 := h2lines h1.1 h1.2.1 h2.1 h2.2.1 hne12 h1.2.2 h2.2.2 a1 a2
        have p2 := h2lines h1.1 h1.2.1 h3.1 h3.2.1 hne13 h1.2.2 h3.2.2 b1 b3
        have p3 := h2lines h2.1 h2.2.1 h3.1 h3.2.1 hne23 h2.2.2 h3.2.2 c2 c3
        have : ((6 * b₁ + 3 : ℕ) : ℝ) ≤ ((P₁₂.card + P₁₃.card + P₂₃.card : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 6 * b₁ + 3 ≤ P₁₂.card + P₁₃.card + P₂₃.card)
        push_cast at this; linarith)
      hm.1 hm.2.1 hm.2.2
  have ⟨hℒ₁_c4, _⟩ := at_most_four_coplanar_long_lines_norm hnorm hGcard (by omega) ht_freq hcap69 ℒ₁
    (fun L hL => ⟨(mem_filter.1 hL).1, (mem_filter.1 hL).2.1, by have := (mem_filter.1 hL).2.2; omega,
      isMinimum_long_line_singletons hF (mem_filter.1 hL).1 (mem_filter.1 hL).2.1
        (by have := (mem_filter.1 hL).2.2; omega)⟩)
    (fun ⟨H₀, hH₀⟩ => ⟨H₀, hH₀, fun L₁ h1 L₂ h2 a b c => hℒ₁_trip H₀ hH₀ L₁ h1 L₂ h2 a b c⟩)
  have hE₁ := marginal_propagation_exterior_norm hnorm hGcard htbig ht19 ht_freq hcap69
    (E := FranklHeightSix.ground F \ ℒ₁.biUnion id) sdiff_subset (b₀ := b₁)
    (fun A hAG hrA => by
      by_cases hA2 : chainRank (complementFamily F) A = 2
      · by_cases hbig : b₁ + 1 ≤ A.card
        · have hAℒ : A ∈ ℒ₁ := mem_filter.2 ⟨hAG, hA2, hbig⟩
          have h0 : A ∩ (FranklHeightSix.ground F \ ℒ₁.biUnion id) = ∅ := by
            ext x; simp only [mem_inter, mem_sdiff, mem_biUnion, id_eq, notMem_empty, iff_false]
            rintro ⟨hxA, _, hnot⟩; exact hnot ⟨A, hAℒ, hxA⟩
          simp [h0]
        · exact (card_le_card inter_subset_left).trans (by omega)
      · rcases (show chainRank (complementFamily F) A = 0 ∨ chainRank (complementFamily F) A = 1 by omega) with h0 | h1
        · have hA0 : A = ∅ := by
            by_contra hne
            have := hnorm.mono hnorm.zero hAG (empty_ssubset.2 (nonempty_iff_ne_empty.2 hne))
            rw [chainRank_empty] at this; omega
          simp [hA0]
        · have hc1 := isMinimum_rank_one_card_eq_one hF hAG h1
          exact (card_le_card inter_subset_left).trans (by omega))
  have hb₁_lt : (b₁ : ℝ) < (18514 / 1000000 : ℝ) * ((FranklHeightSix.ground F).card : ℝ) := by
    have hsq : 100 * (((b₁ : ℝ) - 1) ^ 2) ≤ 784 * ((FranklHeightSix.ground F).card : ℝ) := by
      have hcast : ((b₁ - 1 : ℕ) : ℝ) = (b₁ : ℝ) - 1 := by
        simpa using (Nat.cast_sub (by omega : 1 ≤ b₁) : ((b₁ - 1 : ℕ) : ℝ) = (b₁ : ℝ) - (1 : ℕ))
      have hnat : ((100 * ((b₁ - 1) * (b₁ - 1)) : ℕ) : ℝ) ≤
          ((784 * (FranklHeightSix.ground F).card : ℕ) : ℝ) := by exact_mod_cast hb₁_sq_hi
      push_cast at hnat
      rw [hcast] at hnat
      have heq : 100 * ((b₁ : ℝ) - 1) ^ 2 = 100 * (((b₁ : ℝ) - 1) * ((b₁ : ℝ) - 1)) := by ring
      linarith
    exact stage1_b1_upper hnr (by exact_mod_cast (by omega : 1 ≤ b₁)) hsq
  obtain ⟨H₁, hH₁ℒ₁, hH₁_size⟩ := pigeon (ℒ := ℒ₁) (α := 89 / 1000)
    (fun L hL => hnorm.subset L (mem_filter.1 hL).1) hℒ₁_c4 (by norm_num) (by linarith)
  -- **Stage 2:** `H₁` (`> 0.089 n`), `b₀ = 170` → `H₂ > 0.185 n`.
  have hH₁_gt2046 : (2046 : ℝ) < ((H₁.card - 1 : ℕ) : ℝ) := by
    have hcast : ((H₁.card - 1 : ℕ) : ℝ) = (H₁.card : ℝ) - 1 := by
      simpa using (Nat.cast_sub (by have := (mem_filter.1 hH₁ℒ₁).2.2; omega : 1 ≤ H₁.card) :
        ((H₁.card - 1 : ℕ) : ℝ) = (H₁.card : ℝ) - (1 : ℕ))
    linarith
  have hm2 := stage_margins_2 hnr htr
  have ⟨hℒ₂_c4, _, hE₂⟩ := seeded_stage (H := H₁) (α := 89 / 1000) (lam := 2 / 170 + 1 / 2046) (b₀ := 170)
    (mem_filter.1 hH₁ℒ₁).1 (mem_filter.1 hH₁ℒ₁).2.1 (by have := (mem_filter.1 hH₁ℒ₁).2.2; omega)
    (by omega) hH₁_size
    (by
      have : 1 / ((H₁.card - 1 : ℕ) : ℝ) ≤ 1 / 2046 :=
        one_div_le_one_div_of_le (by norm_num) (le_of_lt hH₁_gt2046)
      linarith)
    hm2.1 hm2.2.1 hm2.2.2
  let ℒ₂ := (complementFamily F).filter (fun L => chainRank (complementFamily F) L = 2 ∧ 171 ≤ L.card)
  obtain ⟨H₂, hH₂ℒ₂, hH₂_size⟩ := pigeon (ℒ := ℒ₂) (α := 185 / 1000)
    (fun L hL => hnorm.subset L (mem_filter.1 hL).1) hℒ₂_c4 (by norm_num) (by
      have : (34763 / 1000 : ℝ) * (170 : ℕ) < (1 - 4 * (185 / 1000 : ℝ)) * ((FranklHeightSix.ground F).card : ℝ) := by
        push_cast; linarith
      linarith)
  -- **Stage 3:** `H₂` (`> 0.185 n`), `b₀ = 100` → `H₃ > 0.212 n`.
  have hH₂_gt4254 : (4254 : ℝ) < ((H₂.card - 1 : ℕ) : ℝ) := by
    have hcast : ((H₂.card - 1 : ℕ) : ℝ) = (H₂.card : ℝ) - 1 := by
      simpa using (Nat.cast_sub (by have := (mem_filter.1 hH₂ℒ₂).2.2; omega : 1 ≤ H₂.card) :
        ((H₂.card - 1 : ℕ) : ℝ) = (H₂.card : ℝ) - (1 : ℕ))
    linarith
  have hm3 := stage_margins_3 hnr htr
  have ⟨hℒ₃_c4, _, hE₃⟩ := seeded_stage (H := H₂) (α := 185 / 1000) (lam := 2 / 100 + 1 / 4254) (b₀ := 100)
    (mem_filter.1 hH₂ℒ₂).1 (mem_filter.1 hH₂ℒ₂).2.1 (by have := (mem_filter.1 hH₂ℒ₂).2.2; omega)
    (by omega) hH₂_size
    (by
      have : 1 / ((H₂.card - 1 : ℕ) : ℝ) ≤ 1 / 4254 :=
        one_div_le_one_div_of_le (by norm_num) (le_of_lt hH₂_gt4254)
      linarith)
    hm3.1 hm3.2.1 hm3.2.2
  let ℒ₃ := (complementFamily F).filter (fun L => chainRank (complementFamily F) L = 2 ∧ 101 ≤ L.card)
  obtain ⟨H₃, hH₃ℒ₃, hH₃_size⟩ := pigeon (ℒ := ℒ₃) (α := 212 / 1000)
    (fun L hL => hnorm.subset L (mem_filter.1 hL).1) hℒ₃_c4 (by norm_num) (by
      have : (34763 / 1000 : ℝ) * (100 : ℕ) < (1 - 4 * (212 / 1000 : ℝ)) * ((FranklHeightSix.ground F).card : ℝ) := by
        push_cast; linarith
      linarith)
  -- **Stage 4:** `H₃` (`> 0.212 n`), `b₀ = 70` → final `1 ≤ |ℒ| ≤ 4`, coplanar if `≥ 3`, exterior `≤ 2434`!
  have hH₃_gt4875 : (4875 : ℝ) < ((H₃.card - 1 : ℕ) : ℝ) := by
    have hcast : ((H₃.card - 1 : ℕ) : ℝ) = (H₃.card : ℝ) - 1 := by
      simpa using (Nat.cast_sub (by have := (mem_filter.1 hH₃ℒ₃).2.2; omega : 1 ≤ H₃.card) :
        ((H₃.card - 1 : ℕ) : ℝ) = (H₃.card : ℝ) - (1 : ℕ))
    linarith
  have hm4 := stage_margins_4 hnr htr
  have ⟨hℒ₄_c4, hℒ₄_cop, hE₄⟩ := seeded_stage (H := H₃) (α := 212 / 1000) (lam := 2 / 70 + 1 / 4875) (b₀ := 70)
    (mem_filter.1 hH₃ℒ₃).1 (mem_filter.1 hH₃ℒ₃).2.1 (by have := (mem_filter.1 hH₃ℒ₃).2.2; omega)
    (by omega) hH₃_size
    (by
      have : 1 / ((H₃.card - 1 : ℕ) : ℝ) ≤ 1 / 4875 :=
        one_div_le_one_div_of_le (by norm_num) (le_of_lt hH₃_gt4875)
      linarith)
    hm4.1 hm4.2.1 hm4.2.2
  have hH₃_in4 : H₃ ∈ (complementFamily F).filter (fun L => chainRank (complementFamily F) L = 2 ∧ 71 ≤ L.card) :=
    mem_filter.2 ⟨(mem_filter.1 hH₃ℒ₃).1, (mem_filter.1 hH₃ℒ₃).2.1,
      by have := (mem_filter.1 hH₃ℒ₃).2.2; omega⟩
  have hE₄_nat : (FranklHeightSix.ground F \
      ((complementFamily F).filter (fun L => chainRank (complementFamily F) L = 2 ∧ 71 ≤ L.card)).biUnion id).card ≤ 2434 := by
    have hlt : ((FranklHeightSix.ground F \
        ((complementFamily F).filter (fun L => chainRank (complementFamily F) L = 2 ∧ 71 ≤ L.card)).biUnion id).card : ℝ) < 2435 := by
      have : (34763 / 1000 : ℝ) * (70 : ℕ) < 2435 := by norm_num
      linarith
    have hnat : (FranklHeightSix.ground F \
        ((complementFamily F).filter (fun L => chainRank (complementFamily F) L = 2 ∧ 71 ≤ L.card)).biUnion id).card < 2435 := by
      exact_mod_cast hlt
    omega
  exact ⟨card_pos.2 ⟨H₃, hH₃_in4⟩, hℒ₄_c4, hℒ₄_cop, hE₄_nat⟩

end HighMassLines

end FranklHeightSixRestrictions
