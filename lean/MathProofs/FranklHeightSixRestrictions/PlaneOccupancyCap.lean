import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathProofs.FranklHeightSixRestrictions.Normalized

/-!
# Strong rank-three plane occupancy cap (`g(P) < 0.70t`, `0.691t`, `0.69t`)

Complete combinatorial Lean formalization of Steps 1–3 of
`research/reports/2026-11-29-frankl-height-six/frankl-plane-cap-64m.md`
(and the sharpened thresholds in `frankl-990k-cutoff.md` and `frankl-23000-cutoff.md`).

For any normalized rank-at-most-5 intersection-closed family `F` of size `2t` on ground `U`
(with `∅ ∈ F`, `U ∉ F`, and every label in at least `t` members), and any rank-3 member
`P ∈ F` having at least `3` proper closed subsets in `F` (automatic for `r = chainRank F`):
1. `rank_three_u_le_t`: `g(P) + ℓ(P) ≤ t` unconditionally for all `t`.
2. `rank_three_double_count`: exact block-hypergraph double count yielding integers `x, M, d`
   with `d^2 ≤ 2g`, `M ≤ t - (g + ℓ) - x + 2 + 2d`, and
   `(g - 1 - x)(g + ℓ - 2x) ≤ M(2t - (g + ℓ) + 1 - M)`.
3. `rank_three_occupancy_cap_of_thresholds` and explicit caps:
   - `rank_three_occupancy_cap_70`: `g(P) < (70 / 100) * t` for all `t ≥ 45,999`,
   - `rank_three_occupancy_cap_691`: `g(P) < (691 / 1000) * t` for all `t ≥ 276,000`,
   - `rank_three_occupancy_cap_69`: `g(P) < (69 / 100) * t` for all `t ≥ 365,700`.
-/

namespace FranklHeightSixRestrictions

open Finset

section PlaneOccupancyCap

variable {α : Type*} [DecidableEq α]

/-! ## Partition and linear hypergraph of rank-four blocks above `P` -/

private def pContainers (F : Finset (Finset α)) (P : Finset α) : Finset (Finset α) :=
  F.filter (P ⊆ ·)

private def pProperSub (F : Finset (Finset α)) (P : Finset α) : Finset (Finset α) :=
  F.filter (· ⊂ P)

private def pIncomp (F : Finset (Finset α)) (P : Finset α) : Finset (Finset α) :=
  F.filter (fun X => ¬ P ⊆ X ∧ ¬ X ⊂ P)

private def pF4 (F : Finset (Finset α)) (P : Finset α) (r : Finset α → ℕ) : Finset (Finset α) :=
  (pContainers F P).filter (fun X => r X = 4)

private def pF5 (F : Finset (Finset α)) (P : Finset α) (r : Finset α → ℕ) : Finset (Finset α) :=
  (pContainers F P).filter (fun X => r X = 5)

private def pE0 (F : Finset (Finset α)) (U P : Finset α) (r : Finset α → ℕ) : Finset α :=
  (U \ P) \ (pF4 F P r).biUnion (· \ P)

private def pQ0 (F : Finset (Finset α)) (U P : Finset α) (r : Finset α → ℕ) : Finset (Finset α) :=
  (pF5 F P r).filter (fun Q => (Q ∩ pE0 F U P r).Nonempty)

private def pQ1 (F : Finset (Finset α)) (U P : Finset α) (r : Finset α → ℕ) : Finset (Finset α) :=
  (pF5 F P r).filter (fun Q => ¬ (Q ∩ pE0 F U P r).Nonempty)

private def pEdge (F : Finset (Finset α)) (P : Finset α) (r : Finset α → ℕ) (Q : Finset α) :
    Finset (Finset α) :=
  (pF4 F P r).filter (· ⊆ Q)

private theorem pContainers_card_eq_occurs (F : Finset (Finset α)) (P : Finset α) :
    (pContainers F P).card = occurs F P := rfl

private theorem pProperSub_card_eq (F : Finset (Finset α)) (P : Finset α) :
    (pProperSub F P).card = (F.filter (· ⊂ P)).card := rfl

private theorem pPartition_card (F : Finset (Finset α)) (P : Finset α) :
    (pContainers F P).card + (pProperSub F P).card + (pIncomp F P).card = F.card := by
  have h1 : (pContainers F P).card + (F.filter (fun X => ¬ P ⊆ X)).card = F.card :=
    filter_partition F (P ⊆ ·)
  have h2 : (F.filter (fun X => ¬ P ⊆ X)).card =
      ((F.filter (fun X => ¬ P ⊆ X)).filter (· ⊂ P)).card +
      ((F.filter (fun X => ¬ P ⊆ X)).filter (fun X => ¬ X ⊂ P)).card :=
    (filter_partition _ (· ⊂ P)).symm
  have hsub : (F.filter (fun X => ¬ P ⊆ X)).filter (· ⊂ P) = pProperSub F P := by
    ext X
    simp only [pProperSub, mem_filter]
    constructor
    · rintro ⟨⟨hXF, _⟩, hXP⟩; exact ⟨hXF, hXP⟩
    · rintro ⟨hXF, hXP⟩
      exact ⟨⟨hXF, fun hPX => hXP.ne (Finset.Subset.antisymm hXP.subset hPX)⟩, hXP⟩
  have hincomp : (F.filter (fun X => ¬ P ⊆ X)).filter (fun X => ¬ X ⊂ P) = pIncomp F P := by
    ext X
    simp only [pIncomp, mem_filter]
    tauto
  rw [hsub, hincomp] at h2
  omega

private theorem pointOccurs_split_outside {F : Finset (Finset α)} {P : Finset α} {y : α}
    (hyP : y ∉ P) :
    pointOccurs F y =
      ((pContainers F P).filter (y ∈ ·)).card + ((pIncomp F P).filter (y ∈ ·)).card := by
  have hdisj : Disjoint ((pContainers F P).filter (y ∈ ·)) ((pIncomp F P).filter (y ∈ ·)) := by
    rw [disjoint_left]
    intro X h1 h2
    exact (mem_filter.1 (mem_filter.1 h2).1).2.1 (mem_filter.1 (mem_filter.1 h1).1).2
  rw [← card_union_of_disjoint hdisj]
  unfold pointOccurs
  congr 1
  ext X
  simp only [mem_filter, mem_union, pContainers, pIncomp]
  constructor
  · intro ⟨hXF, hyX⟩
    by_cases hPX : P ⊆ X
    · exact Or.inl ⟨⟨hXF, hPX⟩, hyX⟩
    · refine Or.inr ⟨⟨hXF, hPX, ?_⟩, hyX⟩
      intro hXP
      exact hyP (hXP.subset hyX)
  · rintro (⟨⟨hXF, _⟩, hyX⟩ | ⟨⟨hXF, _⟩, hyX⟩) <;> exact ⟨hXF, hyX⟩

private theorem pContainers_rank_split {F : Finset (Finset α)} {U P : Finset α}
    {r : Finset α → ℕ} (hnorm : Normalized F U r) (hP : P ∈ F) (hrP : r P = 3) :
    (pContainers F P).card = 1 + (pF4 F P r).card + (pF5 F P r).card := by
  have hPmem : P ∈ pContainers F P := mem_filter.2 ⟨hP, Subset.rfl⟩
  have hCe : (pContainers F P).erase P = pF4 F P r ∪ pF5 F P r := by
    ext X
    simp only [mem_erase, mem_union, pF4, pF5, pContainers, mem_filter]
    constructor
    · rintro ⟨hne, hXF, hPX⟩
      have hss : P ⊂ X := Finset.ssubset_iff_subset_ne.2 ⟨hPX, Ne.symm hne⟩
      have hlt : 3 < r X := hrP ▸ hnorm.mono hP hXF hss
      have hle : r X ≤ 5 := hnorm.top X hXF
      have h45 : r X = 4 ∨ r X = 5 := by omega
      rcases h45 with h4 | h5
      · exact Or.inl ⟨⟨hXF, hPX⟩, h4⟩
      · exact Or.inr ⟨⟨hXF, hPX⟩, h5⟩
    · rintro (⟨⟨hXF, hPX⟩, h4⟩ | ⟨⟨hXF, hPX⟩, h5⟩)
      · exact ⟨fun h => by subst h; omega, hXF, hPX⟩
      · exact ⟨fun h => by subst h; omega, hXF, hPX⟩
  have hdisj : Disjoint (pF4 F P r) (pF5 F P r) := by
    rw [disjoint_left]
    intro X h1 h2
    have h4 := (mem_filter.1 h1).2
    have h5 := (mem_filter.1 h2).2
    omega
  have hc := card_erase_add_one hPmem
  rw [hCe, card_union_of_disjoint hdisj] at hc
  omega

private theorem rank4_blocks_disjoint {F : Finset (Finset α)} {U P : Finset α}
    {r : Finset α → ℕ} (hnorm : Normalized F U r) (hP : P ∈ F) (hrP : r P = 3)
    {X Y : Finset α} (hX : X ∈ pF4 F P r) (hY : Y ∈ pF4 F P r) (hne : X ≠ Y) :
    Disjoint (X \ P) (Y \ P) := by
  rcases mem_filter.1 hX with ⟨hXC, hrX⟩
  rcases mem_filter.1 hXC with ⟨hXF, hPX⟩
  rcases mem_filter.1 hY with ⟨hYC, hrY⟩
  rcases mem_filter.1 hYC with ⟨hYF, hPY⟩
  have hXY : X ∩ Y ∈ F := hnorm.closed hXF hYF
  have hPXY : P ⊆ X ∩ Y := subset_inter hPX hPY
  have hEq : X ∩ Y = P := by
    rcases rank_gap_forces_equal F r hnorm.mono hP hXY hXF hPXY inter_subset_left (by omega) with h | h
    · exact h
    · exfalso
      have hsub : X ⊆ Y := h ▸ inter_subset_right
      have hss : X ⊂ Y := Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩
      have hlt := hnorm.mono hXF hYF hss
      omega
  rw [disjoint_left]
  intro z hzX hzY
  exact (mem_sdiff.1 hzX).2 (hEq ▸ mem_inter.2 ⟨(mem_sdiff.1 hzX).1, (mem_sdiff.1 hzY).1⟩)

private theorem rank4_block_nonempty {F : Finset (Finset α)} {P : Finset α}
    {r : Finset α → ℕ} (hrP : r P = 3)
    {X : Finset α} (hX : X ∈ pF4 F P r) :
    (X \ P).Nonempty := by
  rcases mem_filter.1 hX with ⟨hXC, hrX⟩
  rcases mem_filter.1 hXC with ⟨_, hPX⟩
  have hne : P ≠ X := fun h => by subst h; omega
  exact Finset.sdiff_nonempty.2 (fun hsub => hne (Finset.Subset.antisymm hPX hsub))

private theorem rank5_meets_rank4_contains {F : Finset (Finset α)} {U P : Finset α}
    {r : Finset α → ℕ} (hnorm : Normalized F U r) (hP : P ∈ F) (hrP : r P = 3)
    {X Q : Finset α} (hX : X ∈ pF4 F P r) (hQ : Q ∈ pF5 F P r)
    {z : α} (hzQ : z ∈ Q) (hzX : z ∈ X \ P) :
    X ⊆ Q := by
  rcases mem_filter.1 hX with ⟨hXC, hrX⟩
  rcases mem_filter.1 hXC with ⟨hXF, hPX⟩
  rcases mem_filter.1 hQ with ⟨hQC, _⟩
  rcases mem_filter.1 hQC with ⟨hQF, hPQ⟩
  have hQX : Q ∩ X ∈ F := hnorm.closed hQF hXF
  have hPQX : P ⊆ Q ∩ X := subset_inter hPQ hPX
  rcases rank_gap_forces_equal F r hnorm.mono hP hQX hXF hPQX inter_subset_right (by omega) with h | h
  · exfalso
    exact (mem_sdiff.1 hzX).2 (h ▸ mem_inter.2 ⟨hzQ, (mem_sdiff.1 hzX).1⟩)
  · exact h ▸ inter_subset_left

private theorem e0_unique_container {F : Finset (Finset α)} {U P : Finset α}
    {r : Finset α → ℕ} (hnorm : Normalized F U r) (hP : P ∈ F) (hrP : r P = 3)
    {y : α} (hyE0 : y ∈ pE0 F U P r)
    {Q₁ Q₂ : Finset α} (hQ₁ : Q₁ ∈ pContainers F P) (hQ₂ : Q₂ ∈ pContainers F P)
    (hy₁ : y ∈ Q₁) (hy₂ : y ∈ Q₂) :
    Q₁ = Q₂ := by
  have hyP : y ∉ P := (mem_sdiff.1 (mem_sdiff.1 hyE0).1).2
  have hy4 : ∀ X ∈ pF4 F P r, y ∉ X \ P := fun X hX h =>
    (mem_sdiff.1 hyE0).2 (mem_biUnion.2 ⟨X, hX, h⟩)
  rcases mem_filter.1 hQ₁ with ⟨hQ₁F, hPQ₁⟩
  rcases mem_filter.1 hQ₂ with ⟨hQ₂F, hPQ₂⟩
  by_contra hne
  have hI : Q₁ ∩ Q₂ ∈ F := hnorm.closed hQ₁F hQ₂F
  have hPI : P ⊂ Q₁ ∩ Q₂ :=
    Finset.ssubset_iff_subset_ne.2 ⟨subset_inter hPQ₁ hPQ₂,
      fun h => hyP (h ▸ mem_inter.2 ⟨hy₁, hy₂⟩)⟩
  have hgt : 3 < r (Q₁ ∩ Q₂) := hrP ▸ hnorm.mono hP hI hPI
  have hlt : r (Q₁ ∩ Q₂) < 5 := by
    by_cases h1 : Q₁ ∩ Q₂ = Q₁
    · have hsub : Q₁ ⊆ Q₂ := h1 ▸ inter_subset_right
      have hss : Q₁ ⊂ Q₂ := Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩
      have h12 := hnorm.mono hQ₁F hQ₂F hss
      have htop2 := hnorm.top Q₂ hQ₂F
      rw [h1]; omega
    · have hss : Q₁ ∩ Q₂ ⊂ Q₁ := Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, h1⟩
      have h12 := hnorm.mono hI hQ₁F hss
      have htop1 := hnorm.top Q₁ hQ₁F
      omega
  have hr4 : r (Q₁ ∩ Q₂) = 4 := by omega
  have hmem4 : Q₁ ∩ Q₂ ∈ pF4 F P r :=
    mem_filter.2 ⟨mem_filter.2 ⟨hI, hPI.subset⟩, hr4⟩
  exact hy4 (Q₁ ∩ Q₂) hmem4 (mem_sdiff.2 ⟨mem_inter.2 ⟨hy₁, hy₂⟩, hyP⟩)

private theorem q1_edge_ge_two {F : Finset (Finset α)} {U P : Finset α}
    {r : Finset α → ℕ} (hnorm : Normalized F U r) (hP : P ∈ F) (hrP : r P = 3)
    {Q : Finset α} (hQ : Q ∈ pQ1 F U P r) :
    2 ≤ (pEdge F P r Q).card := by
  have hQ5 : Q ∈ pF5 F P r := (mem_filter.1 hQ).1
  have hno : ¬ (Q ∩ pE0 F U P r).Nonempty := (mem_filter.1 hQ).2
  rcases mem_filter.1 hQ5 with ⟨hQC, hrQ⟩
  rcases mem_filter.1 hQC with ⟨hQF, hPQ⟩
  have hnoE0 : ∀ z ∈ Q \ P, ∃ X ∈ pF4 F P r, z ∈ X \ P := by
    intro z hz
    by_contra hnot
    have hzE0 : z ∈ pE0 F U P r :=
      mem_sdiff.2 ⟨mem_sdiff.2 ⟨hnorm.subset Q hQF (mem_sdiff.1 hz).1, (mem_sdiff.1 hz).2⟩,
        fun hb => by rcases mem_biUnion.1 hb with ⟨X, hX, hzX⟩; exact hnot ⟨X, hX, hzX⟩⟩
    exact hno ⟨z, mem_inter.2 ⟨(mem_sdiff.1 hz).1, hzE0⟩⟩
  have hQdiff : (Q \ P).Nonempty := by
    have hne : P ≠ Q := fun h => by subst h; omega
    exact Finset.sdiff_nonempty.2 (fun hsub => hne (Finset.Subset.antisymm hPQ hsub))
  obtain ⟨z₁, hz₁⟩ := hQdiff
  obtain ⟨X₁, hX₁, hz₁X₁⟩ := hnoE0 z₁ hz₁
  have hX₁Q : X₁ ⊆ Q := rank5_meets_rank4_contains hnorm hP hrP hX₁ hQ5 (mem_sdiff.1 hz₁).1 hz₁X₁
  have hX₁IQ : X₁ ∈ pEdge F P r Q := mem_filter.2 ⟨hX₁, hX₁Q⟩
  have hrX₁ : r X₁ = 4 := (mem_filter.1 hX₁).2
  have hX₁neQ : X₁ ≠ Q := fun h => by subst h; omega
  obtain ⟨z₂, hz₂Q, hz₂X₁⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hX₁Q, hX₁neQ⟩)
  have hz₂P : z₂ ∉ P := fun h => hz₂X₁ ((mem_filter.1 (mem_filter.1 hX₁).1).2 h)
  obtain ⟨X₂, hX₂, hz₂X₂⟩ := hnoE0 z₂ (mem_sdiff.2 ⟨hz₂Q, hz₂P⟩)
  have hX₂Q : X₂ ⊆ Q := rank5_meets_rank4_contains hnorm hP hrP hX₂ hQ5 hz₂Q hz₂X₂
  have hX₂IQ : X₂ ∈ pEdge F P r Q := mem_filter.2 ⟨hX₂, hX₂Q⟩
  have hne12 : X₁ ≠ X₂ := fun h => hz₂X₁ (h ▸ (mem_sdiff.1 hz₂X₂).1)
  have hc := card_le_card (insert_subset_iff.2 ⟨hX₁IQ, singleton_subset_iff.2 hX₂IQ⟩)
  rwa [card_pair hne12] at hc

private theorem q1_linear {F : Finset (Finset α)} {U P : Finset α}
    {r : Finset α → ℕ} (hnorm : Normalized F U r)
    {Q₁ Q₂ : Finset α} (hQ₁ : Q₁ ∈ pF5 F P r) (hQ₂ : Q₂ ∈ pF5 F P r) (hne : Q₁ ≠ Q₂) :
    (pEdge F P r Q₁ ∩ pEdge F P r Q₂).card ≤ 1 := by
  by_contra hgt
  obtain ⟨X₁, hX₁, X₂, hX₂, hne12⟩ := one_lt_card.1 (by omega : 1 < (pEdge F P r Q₁ ∩ pEdge F P r Q₂).card)
  have hX₁_4 : X₁ ∈ pF4 F P r := (mem_filter.1 (mem_inter.1 hX₁).1).1
  have hX₂_4 : X₂ ∈ pF4 F P r := (mem_filter.1 (mem_inter.1 hX₂).1).1
  have hX₁Q₁ : X₁ ⊆ Q₁ := (mem_filter.1 (mem_inter.1 hX₁).1).2
  have hX₁Q₂ : X₁ ⊆ Q₂ := (mem_filter.1 (mem_inter.1 hX₁).2).2
  have hX₂Q₁ : X₂ ⊆ Q₁ := (mem_filter.1 (mem_inter.1 hX₂).1).2
  have hX₂Q₂ : X₂ ⊆ Q₂ := (mem_filter.1 (mem_inter.1 hX₂).2).2
  rcases mem_filter.1 hQ₁ with ⟨hQ₁C, hrQ₁⟩
  rcases mem_filter.1 hQ₁C with ⟨hQ₁F, _⟩
  rcases mem_filter.1 hQ₂ with ⟨hQ₂C, hrQ₂⟩
  rcases mem_filter.1 hQ₂C with ⟨hQ₂F, _⟩
  have hX₁F : X₁ ∈ F := (mem_filter.1 (mem_filter.1 hX₁_4).1).1
  have hrX₁ : r X₁ = 4 := (mem_filter.1 hX₁_4).2
  have hX₂F : X₂ ∈ F := (mem_filter.1 (mem_filter.1 hX₂_4).1).1
  have hrX₂ : r X₂ = 4 := (mem_filter.1 hX₂_4).2
  have hI : Q₁ ∩ Q₂ ∈ F := hnorm.closed hQ₁F hQ₂F
  have hX₁I : X₁ ⊆ Q₁ ∩ Q₂ := subset_inter hX₁Q₁ hX₁Q₂
  have hX₂I : X₂ ⊆ Q₁ ∩ Q₂ := subset_inter hX₂Q₁ hX₂Q₂
  have hss1 : X₁ ⊂ Q₁ ∩ Q₂ := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨hX₁I, fun h => ?_⟩
    have h21 : X₂ ⊆ X₁ := h ▸ hX₂I
    have hlt := hnorm.mono hX₂F hX₁F (Finset.ssubset_iff_subset_ne.2 ⟨h21, Ne.symm hne12⟩)
    omega
  have hlt1 : 4 < r (Q₁ ∩ Q₂) := hrX₁ ▸ hnorm.mono hX₁F hI hss1
  have hIQ₁ : Q₁ ∩ Q₂ ⊂ Q₁ := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, fun h => ?_⟩
    have h12 : Q₁ ⊆ Q₂ := h ▸ inter_subset_right
    have hlt := hnorm.mono hQ₁F hQ₂F (Finset.ssubset_iff_subset_ne.2 ⟨h12, hne⟩)
    omega
  have hlt2 : r (Q₁ ∩ Q₂) < 5 := hrQ₁ ▸ hnorm.mono hI hQ₁F hIQ₁
  omega

private theorem pEdge_injOn {F : Finset (Finset α)} {U P : Finset α}
    {r : Finset α → ℕ} (hnorm : Normalized F U r) (hP : P ∈ F) (hrP : r P = 3) :
    Set.InjOn (pEdge F P r) (pQ1 F U P r : Set (Finset α)) := by
  intro Q₁ hQ₁ Q₂ hQ₂ hEq
  by_contra hne
  have hlin := q1_linear hnorm (mem_filter.1 hQ₁).1 (mem_filter.1 hQ₂).1 hne
  have hge := q1_edge_ge_two hnorm hP hrP hQ₁
  rw [hEq, inter_self] at hlin
  rw [hEq] at hge
  omega

/-! ## Abstract linear hypergraph lemmas -/

private theorem linear_hypergraph_deg_le {β : Type*} [DecidableEq β]
    (V : Finset β) (E : Finset (Finset β))
    (hsub : ∀ e ∈ E, e ⊆ V) (hsize : ∀ e ∈ E, 2 ≤ e.card)
    (hlin : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1)
    {v : β} (hv : v ∈ V) :
    (E.filter (v ∈ ·)).card ≤ V.card - 1 := by
  classical
  let Ev := E.filter (v ∈ ·)
  have hex : ∀ e ∈ Ev, (e.erase v).Nonempty := by
    intro e he
    have hc := card_erase_add_one (mem_filter.1 he).2
    have hs := hsize e (mem_filter.1 he).1
    exact card_pos.1 (by omega)
  have hdisj : (Ev : Set (Finset β)).PairwiseDisjoint (fun e => e.erase v) := by
    intro e₁ he₁ e₂ he₂ hne
    change Disjoint (e₁.erase v) (e₂.erase v)
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    have h1 := mem_erase.1 hw₁
    have h2 := mem_erase.1 hw₂
    have hpair : ({v, w} : Finset β) ⊆ e₁ ∩ e₂ :=
      insert_subset_iff.2 ⟨mem_inter.2 ⟨(mem_filter.1 he₁).2, (mem_filter.1 he₂).2⟩,
        singleton_subset_iff.2 (mem_inter.2 ⟨h1.2, h2.2⟩)⟩
    have hc := card_le_card hpair
    rw [card_pair (Ne.symm h1.1)] at hc
    have hl := hlin e₁ (mem_filter.1 he₁).1 e₂ (mem_filter.1 he₂).1 hne
    omega
  have hbi : Ev.biUnion (fun e => e.erase v) ⊆ V.erase v :=
    biUnion_subset.2 fun e he => erase_subset_erase v (hsub e (mem_filter.1 he).1)
  have hcard : Ev.card ≤ (Ev.biUnion (fun e => e.erase v)).card := by
    rw [card_biUnion hdisj]
    calc Ev.card = ∑ _ ∈ Ev, 1 := by simp
      _ ≤ ∑ e ∈ Ev, (e.erase v).card :=
          sum_le_sum fun e he => Nat.succ_le_of_lt (card_pos.2 (hex e he))
  have hle := hcard.trans (card_le_card hbi)
  rwa [card_erase_of_mem hv] at hle

private theorem linear_hypergraph_min_deg_sq {β : Type*} [DecidableEq β]
    (V : Finset β) (E : Finset (Finset β)) (hVne : V.Nonempty)
    (hsub : ∀ e ∈ E, e ⊆ V) (hsize : ∀ e ∈ E, 2 ≤ e.card)
    (hlin : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1) :
    ∃ v ∈ V, ((E.filter (v ∈ ·)).card) ^ 2 ≤ 2 * E.card := by
  classical
  let deg (v : β) : ℕ := (E.filter (v ∈ ·)).card
  obtain ⟨v₀, hv₀V, hv₀min⟩ := exists_min_image V deg hVne
  refine ⟨v₀, hv₀V, ?_⟩
  have hsum_deg : V.card * deg v₀ ≤ ∑ e ∈ E, e.card := by
    calc V.card * deg v₀ = ∑ _ ∈ V, deg v₀ := by simp
      _ ≤ ∑ v ∈ V, deg v := sum_le_sum fun v hv => hv₀min v hv
      _ = ∑ v ∈ V, ∑ e ∈ E, (if v ∈ e then 1 else 0) := by
          refine sum_congr rfl fun v _ => by simp only [deg, Finset.card_filter]
      _ = ∑ e ∈ E, ∑ v ∈ V, (if v ∈ e then 1 else 0) := sum_comm
      _ = ∑ e ∈ E, e.card := by
          refine sum_congr rfl fun e he => ?_
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter, inter_eq_right.2 (hsub e he)]
  let opairs (s : Finset β) : Finset (β × β) := (s ×ˢ s).filter (fun p => p.1 ≠ p.2)
  have hopairs_card (s : Finset β) : (opairs s).card = s.card * (s.card - 1) := by
    have hdiag : (s ×ˢ s).filter (fun p => p.1 = p.2) = s.image (fun x => (x, x)) := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_product, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, _⟩, rfl⟩; exact ⟨x, hx, rfl, rfl⟩
      · rintro ⟨a, ha, rfl, rfl⟩; exact ⟨⟨ha, ha⟩, rfl⟩
    have hpart := Finset.card_filter_add_card_filter_not (s := s ×ˢ s) (fun p : β × β => p.1 = p.2)
    have hdiag_card : ((s ×ˢ s).filter (fun p => p.1 = p.2)).card = s.card := by
      rw [hdiag, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    have hprod_card : (s ×ˢ s).card = s.card * s.card := card_product s s
    have hop : (s ×ˢ s).filter (fun p => ¬ p.1 = p.2) = opairs s := rfl
    rw [hdiag_card, hop, hprod_card] at hpart
    cases hs : s.card with
    | zero =>
      rw [hs] at hpart
      simp only [Nat.zero_mul, Nat.zero_add, Nat.zero_sub] at hpart ⊢
      exact hpart
    | succ k =>
      rw [hs] at hpart
      have hk : (k + 1) * (k + 1) = (k + 1) + (k + 1) * k := by ring
      have hsub1 : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      rw [hsub1]
      omega
  have hdisj : (E : Set (Finset β)).PairwiseDisjoint opairs := by
    intro e₁ he₁ e₂ he₂ hne
    change Disjoint (opairs e₁) (opairs e₂)
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    rcases mem_filter.1 h1 with ⟨h1p, hxy⟩
    rcases mem_filter.1 h2 with ⟨h2p, _⟩
    have hpair : ({x, y} : Finset β) ⊆ e₁ ∩ e₂ :=
      insert_subset_iff.2 ⟨mem_inter.2 ⟨(mem_product.1 h1p).1, (mem_product.1 h2p).1⟩,
        singleton_subset_iff.2 (mem_inter.2 ⟨(mem_product.1 h1p).2, (mem_product.1 h2p).2⟩)⟩
    have hc := card_le_card hpair
    rw [card_pair hxy] at hc
    have hl := hlin e₁ he₁ e₂ he₂ hne
    omega
  have hpair_sum : ∑ e ∈ E, e.card * (e.card - 1) ≤ V.card * V.card := by
    have hbi : E.biUnion opairs ⊆ opairs V := by
      refine biUnion_subset.2 fun e he => ?_
      intro p hp
      rcases mem_filter.1 hp with ⟨hpp, hne⟩
      exact mem_filter.2 ⟨mem_product.2 ⟨hsub e he (mem_product.1 hpp).1,
        hsub e he (mem_product.1 hpp).2⟩, hne⟩
    calc ∑ e ∈ E, e.card * (e.card - 1)
        = ∑ e ∈ E, (opairs e).card := sum_congr rfl fun e _ => (hopairs_card e).symm
      _ = (E.biUnion opairs).card := (card_biUnion hdisj).symm
      _ ≤ (opairs V).card := card_le_card hbi
      _ = V.card * (V.card - 1) := hopairs_card V
      _ ≤ V.card * V.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hsq_sum : ∑ e ∈ E, e.card ^ 2 ≤ 2 * (V.card * V.card) := by
    calc ∑ e ∈ E, e.card ^ 2
        ≤ ∑ e ∈ E, 2 * (e.card * (e.card - 1)) := by
          refine sum_le_sum fun e he => ?_
          have h2 := hsize e he
          nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ e.card)]
      _ = 2 * ∑ e ∈ E, e.card * (e.card - 1) := (mul_sum _ _ _).symm
      _ ≤ 2 * (V.card * V.card) := Nat.mul_le_mul_left 2 hpair_sum
  have hcs_real : (∑ e ∈ E, (e.card : ℝ)) ^ 2 ≤ (E.card : ℝ) * ∑ e ∈ E, (e.card : ℝ) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq E (fun _ => (1 : ℝ)) (fun e => (e.card : ℝ))
    simpa using h
  have hsum_deg_r : (V.card : ℝ) * (deg v₀ : ℝ) ≤ ∑ e ∈ E, (e.card : ℝ) := by exact_mod_cast hsum_deg
  have hsq_sum_r : ∑ e ∈ E, (e.card : ℝ) ^ 2 ≤ 2 * ((V.card : ℝ) * (V.card : ℝ)) := by exact_mod_cast hsq_sum
  have hVpos : (0 : ℝ) < V.card := by exact_mod_cast card_pos.2 hVne
  have hfinal_r : ((deg v₀ : ℝ) ^ 2) ≤ 2 * (E.card : ℝ) := by
    have h1 : ((V.card : ℝ) * (deg v₀ : ℝ)) ^ 2 ≤ (∑ e ∈ E, (e.card : ℝ)) ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ (V.card : ℝ) * (deg v₀ : ℝ) by positivity]
    have h2 : (E.card : ℝ) * ∑ e ∈ E, (e.card : ℝ) ^ 2 ≤
        (E.card : ℝ) * (2 * ((V.card : ℝ) * (V.card : ℝ))) :=
      mul_le_mul_of_nonneg_left hsq_sum_r (by positivity)
    have h3 : (V.card : ℝ) ^ 2 * (deg v₀ : ℝ) ^ 2 ≤ (V.card : ℝ) ^ 2 * (2 * (E.card : ℝ)) := by nlinarith
    have hVsq : (0 : ℝ) < (V.card : ℝ) ^ 2 := by positivity
    nlinarith
  exact_mod_cast hfinal_r

private theorem linear_hypergraph_full_deg_pairs {β : Type*} [DecidableEq β]
    (V : Finset β) (E : Finset (Finset β))
    (hsub : ∀ e ∈ E, e ⊆ V) (hsize : ∀ e ∈ E, 2 ≤ e.card)
    (hlin : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1)
    {v : β} (hv : v ∈ V) (hfull : (E.filter (v ∈ ·)).card = V.card - 1) :
    ∀ w ∈ V, w ≠ v → ({v, w} : Finset β) ∈ E := by
  classical
  let Ev := E.filter (v ∈ ·)
  have hEv_card : Ev.card = V.card - 1 := hfull
  have hex : ∀ e ∈ Ev, 1 ≤ (e.erase v).card := by
    intro e he
    have hc := card_erase_add_one (mem_filter.1 he).2
    have hs := hsize e (mem_filter.1 he).1
    omega
  have hdisj : (Ev : Set (Finset β)).PairwiseDisjoint (fun e => e.erase v) := by
    intro e₁ he₁ e₂ he₂ hne
    change Disjoint (e₁.erase v) (e₂.erase v)
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    have h1 := mem_erase.1 hw₁
    have h2 := mem_erase.1 hw₂
    have hpair : ({v, w} : Finset β) ⊆ e₁ ∩ e₂ :=
      insert_subset_iff.2 ⟨mem_inter.2 ⟨(mem_filter.1 he₁).2, (mem_filter.1 he₂).2⟩,
        singleton_subset_iff.2 (mem_inter.2 ⟨h1.2, h2.2⟩)⟩
    have hc := card_le_card hpair
    rw [card_pair (Ne.symm h1.1)] at hc
    have hl := hlin e₁ (mem_filter.1 he₁).1 e₂ (mem_filter.1 he₂).1 hne
    omega
  have hbi : Ev.biUnion (fun e => e.erase v) ⊆ V.erase v :=
    biUnion_subset.2 fun e he => erase_subset_erase v (hsub e (mem_filter.1 he).1)
  have hsum_ge : Ev.card ≤ ∑ e ∈ Ev, (e.erase v).card := by
    calc Ev.card = ∑ _ ∈ Ev, 1 := by simp
      _ ≤ ∑ e ∈ Ev, (e.erase v).card := sum_le_sum fun e he => hex e he
  have hsum_le : ∑ e ∈ Ev, (e.erase v).card ≤ V.card - 1 := by
    rw [← card_biUnion hdisj]
    have hle := card_le_card hbi
    rwa [card_erase_of_mem hv] at hle
  have hsum_eq : ∑ e ∈ Ev, (e.erase v).card = ∑ _ ∈ Ev, 1 := by
    simp only [sum_const, smul_eq_mul, mul_one]
    omega
  have hall_one : ∀ e ∈ Ev, (e.erase v).card = 1 := by
    intro e he
    by_contra hne
    have hgt : 1 < (e.erase v).card := by have := hex e he; omega
    have hlt : ∑ _ ∈ Ev, 1 < ∑ x ∈ Ev, (x.erase v).card :=
      sum_lt_sum (fun x hx => hex x hx) ⟨e, he, hgt⟩
    omega
  have hbi_eq : Ev.biUnion (fun e => e.erase v) = V.erase v := by
    refine Finset.eq_of_subset_of_card_le hbi ?_
    rw [card_biUnion hdisj, card_erase_of_mem hv, hsum_eq]
    simp only [sum_const, smul_eq_mul, mul_one]
    omega
  intro w hwV hne
  have hw_bi : w ∈ Ev.biUnion (fun e => e.erase v) := hbi_eq ▸ mem_erase.2 ⟨hne, hwV⟩
  rcases mem_biUnion.1 hw_bi with ⟨e, heEv, hwe⟩
  have h1 := hall_one e heEv
  have her : e.erase v = {w} := by
    obtain ⟨u, hu⟩ := card_eq_one.1 h1
    have hwu : w = u := mem_singleton.1 (hu ▸ hwe)
    exact hwu ▸ hu
  have he_eq : e = {v, w} := by rw [← insert_erase (mem_filter.1 heEv).2, her]
  exact he_eq ▸ (mem_filter.1 heEv).1

/-! ## Step 1: `g(P) + ℓ(P) ≤ t` unconditionally -/

private theorem rank_three_u_le_t_e0_nonempty
    {F : Finset (Finset α)} {U P : Finset α} {r : Finset α → ℕ}
    (hnorm : Normalized F U r) {t : ℕ} (hFcard : F.card = 2 * t)
    (hP : P ∈ F) (hrP : r P = 3) (hℓ : 1 ≤ (pProperSub F P).card)
    (hE0 : (pE0 F U P r).Nonempty)
    (hu : t + 1 ≤ (pContainers F P).card + (pProperSub F P).card) : False := by
  have hfreq : ∀ y ∈ U, t ≤ pointOccurs F y := fun y hy => by have := hnorm.half y hy; omega
  have hpart : (pContainers F P).card + (pProperSub F P).card + (pIncomp F P).card = 2 * t := by
    have := pPartition_card F P; omega
  obtain ⟨y, hyE0⟩ := hE0
  have hyUP : y ∈ U \ P := (mem_sdiff.1 hyE0).1
  have hyU : y ∈ U := (mem_sdiff.1 hyUP).1
  have hyP : y ∉ P := (mem_sdiff.1 hyUP).2
  have hyC_le : ((pContainers F P).filter (y ∈ ·)).card ≤ 1 :=
    card_le_one.2 fun Q₁ h₁ Q₂ h₂ => e0_unique_container hnorm hP hrP hyE0
      (mem_filter.1 h₁).1 (mem_filter.1 h₂).1 (mem_filter.1 h₁).2 (mem_filter.1 h₂).2
  have hy_split := pointOccurs_split_outside (F := F) (P := P) hyP
  have hyR_le : ((pIncomp F P).filter (y ∈ ·)).card ≤ (pIncomp F P).card :=
    card_le_card (filter_subset _ _)
  have hyt := hfreq y hyU
  have hyC_eq : ((pContainers F P).filter (y ∈ ·)).card = 1 := by omega
  have hR_eq : (pIncomp F P).card = t - 1 := by omega
  have hyR_eq : ((pIncomp F P).filter (y ∈ ·)).card = (pIncomp F P).card := by omega
  have hyR_all : ∀ S ∈ pIncomp F P, y ∈ S := by
    have heq : (pIncomp F P).filter (y ∈ ·) = pIncomp F P :=
      Finset.eq_of_subset_of_card_le (filter_subset _ _) hyR_eq.ge
    intro S hS
    have hSf : S ∈ (pIncomp F P).filter (y ∈ ·) := heq.symm ▸ hS
    exact (mem_filter.1 hSf).2
  obtain ⟨Qy, hQy_eq⟩ := card_eq_one.1 hyC_eq
  have hQy_mem : Qy ∈ (pContainers F P).filter (y ∈ ·) := hQy_eq ▸ mem_singleton_self Qy
  have hQyC : Qy ∈ pContainers F P := (mem_filter.1 hQy_mem).1
  have hQyF : Qy ∈ F := (mem_filter.1 hQyC).1
  have hPQy : P ⊆ Qy := (mem_filter.1 hQyC).2
  have hyQy : y ∈ Qy := (mem_filter.1 hQy_mem).2
  have hQyneU : Qy ≠ U := fun h => hnorm.noTop (h ▸ hQyF)
  obtain ⟨z, hzU, hzQy⟩ :=
    Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hnorm.subset Qy hQyF, hQyneU⟩)
  have hzP : z ∉ P := fun h => hzQy (hPQy h)
  have hz_split := pointOccurs_split_outside (F := F) (P := P) hzP
  have hzt := hfreq z hzU
  have hzR_zero : ((pIncomp F P).filter (z ∈ ·)).card = 0 := by
    by_cases hzC : ((pContainers F P).filter (z ∈ ·)).Nonempty
    · obtain ⟨X, hX⟩ := hzC
      have hXC : X ∈ pContainers F P := (mem_filter.1 hX).1
      have hXF : X ∈ F := (mem_filter.1 hXC).1
      have hzX : z ∈ X := (mem_filter.1 hX).2
      refine card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun S hS => ?_)
      have hSR : S ∈ pIncomp F P := (mem_filter.1 hS).1
      have hSF : S ∈ F := (mem_filter.1 hSR).1
      have hzS : z ∈ S := (mem_filter.1 hS).2
      have hSX_inR : S ∩ X ∈ pIncomp F P :=
        mem_filter.2 ⟨hnorm.closed hSF hXF,
          fun hPsub => (mem_filter.1 hSR).2.1 (hPsub.trans inter_subset_left),
          fun hss => hzP (hss.subset (mem_inter.2 ⟨hzS, hzX⟩))⟩
      have hySX : y ∈ S ∩ X := hyR_all (S ∩ X) hSX_inR
      have hXeq : X = Qy := e0_unique_container hnorm hP hrP hyE0 hXC hQyC (mem_inter.1 hySX).2 hyQy
      exact hzQy (hXeq ▸ hzX)
    · exfalso
      have hzC0 : ((pContainers F P).filter (z ∈ ·)).card = 0 :=
        card_eq_zero.2 (not_nonempty_iff_eq_empty.1 hzC)
      have hzR_le : ((pIncomp F P).filter (z ∈ ·)).card ≤ (pIncomp F P).card :=
        card_le_card (filter_subset _ _)
      omega
  have hzC_sub : (pContainers F P).filter (z ∈ ·) ⊆ ((pContainers F P).erase P).erase Qy := by
    intro X hX
    refine mem_erase.2 ⟨fun h => hzQy (h ▸ (mem_filter.1 hX).2),
      mem_erase.2 ⟨fun h => hzP (h ▸ (mem_filter.1 hX).2), (mem_filter.1 hX).1⟩⟩
  have hPneQy : P ≠ Qy := fun h => hyP (h ▸ hyQy)
  have hPmemC : P ∈ pContainers F P := mem_filter.2 ⟨hP, Subset.rfl⟩
  have hQy_er : Qy ∈ (pContainers F P).erase P := mem_erase.2 ⟨Ne.symm hPneQy, hQyC⟩
  have h1 := card_erase_add_one hQy_er
  have h2 := card_erase_add_one hPmemC
  have hle := card_le_card hzC_sub
  omega

private theorem rank_three_u_le_t_e0_empty
    {F : Finset (Finset α)} {U P : Finset α} {r : Finset α → ℕ}
    (hnorm : Normalized F U r) {t : ℕ} (hFcard : F.card = 2 * t)
    (hP : P ∈ F) (hrP : r P = 3) (hℓ : 1 ≤ (pProperSub F P).card)
    (hE0_empty : pE0 F U P r = ∅)
    (hu : t + 1 ≤ (pContainers F P).card + (pProperSub F P).card) : False := by
  classical
  have hfreq : ∀ y ∈ U, t ≤ pointOccurs F y := fun y hy => by have := hnorm.half y hy; omega
  have hpart : (pContainers F P).card + (pProperSub F P).card + (pIncomp F P).card = 2 * t := by
    have := pPartition_card F P; omega
  have hsplit : (pContainers F P).card = 1 + (pF4 F P r).card + (pF5 F P r).card :=
    pContainers_rank_split hnorm hP hrP
  have hQ1_eq_F5 : pQ1 F U P r = pF5 F P r := by
    ext Q; simp [pQ1, hE0_empty]
  have hUP_cov : ∀ z ∈ U \ P, ∃ X ∈ pF4 F P r, z ∈ X \ P := by
    intro z hz
    by_contra hno
    have hzE0 : z ∈ pE0 F U P r := mem_sdiff.2 ⟨hz, fun hb => by
      rcases mem_biUnion.1 hb with ⟨X, hX, hzX⟩; exact hno ⟨X, hX, hzX⟩⟩
    rw [hE0_empty] at hzE0
    exact notMem_empty z hzE0
  have hUP_ne : (U \ P).Nonempty :=
    Finset.sdiff_nonempty.2 (fun hsub => hnorm.noTop
      ((Finset.Subset.antisymm (hnorm.subset P hP) hsub) ▸ hP))
  have hF4_ne : (pF4 F P r).Nonempty := by
    obtain ⟨z, hz⟩ := hUP_ne; obtain ⟨X, hX, _⟩ := hUP_cov z hz; exact ⟨X, hX⟩
  have hedge_inj : Set.InjOn (pEdge F P r) (pF5 F P r : Set (Finset α)) := by
    rw [← hQ1_eq_F5]; exact pEdge_injOn hnorm hP hrP
  let E := (pF5 F P r).image (pEdge F P r)
  have hE_card : E.card = (pF5 F P r).card := card_image_of_injOn hedge_inj
  have hE_sub : ∀ e ∈ E, e ⊆ pF4 F P r := by
    intro e he; rcases mem_image.1 he with ⟨Q, _, rfl⟩; exact filter_subset _ _
  have hE_ge2 : ∀ e ∈ E, 2 ≤ e.card := by
    intro e he; rcases mem_image.1 he with ⟨Q, hQ5, rfl⟩
    exact q1_edge_ge_two hnorm hP hrP (hQ1_eq_F5.symm ▸ hQ5)
  have hE_lin : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1 := by
    intro e₁ he₁ e₂ he₂ hne
    rcases mem_image.1 he₁ with ⟨Q₁, hQ₁, rfl⟩
    rcases mem_image.1 he₂ with ⟨Q₂, hQ₂, rfl⟩
    exact q1_linear hnorm hQ₁ hQ₂ (fun h => hne (by rw [h]))
  have hex_y : ∀ X, ∃ y : α, X ∈ pF4 F P r → y ∈ X \ P := by
    intro X
    by_cases hX : X ∈ pF4 F P r
    · obtain ⟨y, hy⟩ := rank4_block_nonempty hrP hX; exact ⟨y, fun _ => hy⟩
    · exact ⟨hUP_ne.choose, fun h => False.elim (hX h)⟩
  choose yX hyX using hex_y
  have hyX_cont_card : ∀ X ∈ pF4 F P r,
      ((pContainers F P).filter (yX X ∈ ·)).card = 1 + (E.filter (X ∈ ·)).card := by
    intro X hX
    have hyXP : yX X ∉ P := (mem_sdiff.1 (hyX X hX)).2
    have hfilt : (pContainers F P).filter (yX X ∈ ·) = insert X ((pF5 F P r).filter (fun Q => X ⊆ Q)) := by
      ext Q
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hQC, hyQ⟩
        have hQF := (mem_filter.1 hQC).1
        have hPQ := (mem_filter.1 hQC).2
        have hneP : Q ≠ P := fun h => hyXP (h ▸ hyQ)
        have hgt : 3 < r Q := hrP ▸ hnorm.mono hP hQF (Finset.ssubset_iff_subset_ne.2 ⟨hPQ, Ne.symm hneP⟩)
        have hle := hnorm.top Q hQF
        have h45 : r Q = 4 ∨ r Q = 5 := by omega
        rcases h45 with hr4 | hr5
        · left
          by_contra hneX
          exact disjoint_left.1 (rank4_blocks_disjoint hnorm hP hrP hX (mem_filter.2 ⟨hQC, hr4⟩) (Ne.symm hneX))
            (hyX X hX) (mem_sdiff.2 ⟨hyQ, hyXP⟩)
        · right
          have hQ5 : Q ∈ pF5 F P r := mem_filter.2 ⟨hQC, hr5⟩
          exact ⟨hQ5, rank5_meets_rank4_contains hnorm hP hrP hX hQ5 hyQ (hyX X hX)⟩
      · rintro (hQX | ⟨hQ5, hXQ⟩)
        · rw [hQX]; exact ⟨(mem_filter.1 hX).1, (mem_sdiff.1 (hyX X hX)).1⟩
        · exact ⟨(mem_filter.1 hQ5).1, hXQ (mem_sdiff.1 (hyX X hX)).1⟩
    have hXnot5 : X ∉ (pF5 F P r).filter (fun Q => X ⊆ Q) := fun hm => by
      have h4 := (mem_filter.1 hX).2
      have h5 := (mem_filter.1 (mem_filter.1 hm).1).2; omega
    rw [hfilt, card_insert_of_notMem hXnot5, add_comm]
    congr 1
    have himg : E.filter (X ∈ ·) = ((pF5 F P r).filter (fun Q => X ⊆ Q)).image (pEdge F P r) := by
      ext e
      simp only [mem_filter, mem_image, E, pEdge]
      constructor
      · rintro ⟨⟨Q, hQ5, rfl⟩, hXe⟩; exact ⟨Q, ⟨hQ5, (mem_filter.1 hXe).2⟩, rfl⟩
      · rintro ⟨Q, ⟨hQ5, hXQ⟩, rfl⟩; exact ⟨⟨Q, hQ5, rfl⟩, mem_filter.2 ⟨hX, hXQ⟩⟩
    rw [himg, card_image_of_injOn (fun Q₁ h₁ Q₂ h₂ => hedge_inj (mem_filter.1 h₁).1 (mem_filter.1 h₂).1)]
  by_cases hall_inR : ∀ X ∈ pF4 F P r, ((pIncomp F P).filter (yX X ∈ ·)).Nonempty
  · let W (X : Finset α) : Finset α :=
      if hX : X ∈ pF4 F P r then (hall_inR X hX).choose ∩ X else ∅
    have hW_mem : ∀ X (hX : X ∈ pF4 F P r), W X ∈ pIncomp F P ∧ yX X ∈ W X ∧ W X \ P ⊆ X \ P := by
      intro X hX
      simp only [W, hX, ↓reduceDIte]
      have hs := (hall_inR X hX).choose_spec
      have hSR := (mem_filter.1 hs).1
      have hSF := (mem_filter.1 hSR).1
      have hXF := (mem_filter.1 (mem_filter.1 hX).1).1
      have hyXP := (mem_sdiff.1 (hyX X hX)).2
      have hyI : yX X ∈ (hall_inR X hX).choose ∩ X :=
        mem_inter.2 ⟨(mem_filter.1 hs).2, (mem_sdiff.1 (hyX X hX)).1⟩
      exact ⟨mem_filter.2 ⟨hnorm.closed hSF hXF,
        fun hPsub => (mem_filter.1 hSR).2.1 (hPsub.trans inter_subset_left),
        fun hss => hyXP (hss.subset hyI)⟩, hyI,
        fun z hz => mem_sdiff.2 ⟨(mem_inter.1 (mem_sdiff.1 hz).1).2, (mem_sdiff.1 hz).2⟩⟩
    have hW_miss : ∀ X ∈ pF4 F P r, ∀ Y ∈ pF4 F P r, X ≠ Y → yX X ∉ W Y := by
      intro X hX Y hY hne hyW
      have hyY := (hW_mem Y hY).2.2 (mem_sdiff.2 ⟨hyW, (mem_sdiff.1 (hyX X hX)).2⟩)
      exact disjoint_left.1 (rank4_blocks_disjoint hnorm hP hrP hX hY hne) (hyX X hX) hyY
    have hW_inj : Set.InjOn W (pF4 F P r : Set (Finset α)) := by
      intro X hX Y hY hEq; by_contra hne; exact hW_miss X hX Y hY hne (hEq ▸ (hW_mem X hX).2.1)
    let Ws := (pF4 F P r).image W
    have hWs_sub : Ws ⊆ pIncomp F P := by
      intro Z hZ; rcases mem_image.1 hZ with ⟨X, hX, rfl⟩; exact (hW_mem X hX).1
    have hWs_card : Ws.card = (pF4 F P r).card := card_image_of_injOn hW_inj
    have hF4_le_R : (pF4 F P r).card ≤ (pIncomp F P).card := hWs_card ▸ card_le_card hWs_sub
    have hkey : ∀ X ∈ pF4 F P r,
        (pIncomp F P).card = t - 1 ∧
        (E.filter (X ∈ ·)).card = (pF4 F P r).card - 1 ∧
        ((pIncomp F P).filter (yX X ∈ ·)).card = (pIncomp F P).card - ((pF4 F P r).card - 1) := by
      intro X hX
      have hyU := hnorm.subset X (mem_filter.1 (mem_filter.1 hX).1).1 (mem_sdiff.1 (hyX X hX)).1
      have hyt := hfreq (yX X) hyU
      have hsp := pointOccurs_split_outside (F := F) (P := P) (mem_sdiff.1 (hyX X hX)).2
      have hc := hyX_cont_card X hX
      have hd := linear_hypergraph_deg_le (pF4 F P r) E hE_sub hE_ge2 hE_lin hX
      have hsub : (pIncomp F P).filter (yX X ∈ ·) ⊆ (pIncomp F P) \ (Ws.erase (W X)) := by
        intro S hS
        refine mem_sdiff.2 ⟨(mem_filter.1 hS).1, fun hm => ?_⟩
        rcases mem_erase.1 hm with ⟨hneW, hSWs⟩
        rcases mem_image.1 hSWs with ⟨Y, hY, rfl⟩
        exact hW_miss X hX Y hY (fun h => hneW (by rw [h])) (mem_filter.1 hS).2
      have her_sub : Ws.erase (W X) ⊆ pIncomp F P := (erase_subset _ _).trans hWs_sub
      have hr_occ := card_le_card hsub
      rw [card_sdiff_of_subset her_sub, card_erase_of_mem (mem_image.2 ⟨X, hX, rfl⟩), hWs_card] at hr_occ
      have hF4pos : 1 ≤ (pF4 F P r).card := card_pos.2 ⟨X, hX⟩
      omega
    have hy_all : ∀ X ∈ pF4 F P r, ∀ S ∈ pIncomp F P, S ∉ Ws.erase (W X) → yX X ∈ S := by
      intro X hX S hSR hSnot
      have hsub : (pIncomp F P).filter (yX X ∈ ·) ⊆ (pIncomp F P) \ (Ws.erase (W X)) := by
        intro Z hZ
        refine mem_sdiff.2 ⟨(mem_filter.1 hZ).1, fun hm => ?_⟩
        rcases mem_erase.1 hm with ⟨hneW, hZWs⟩
        rcases mem_image.1 hZWs with ⟨Y, hY, rfl⟩
        exact hW_miss X hX Y hY (fun h => hneW (by rw [h])) (mem_filter.1 hZ).2
      have her_sub : Ws.erase (W X) ⊆ pIncomp F P := (erase_subset _ _).trans hWs_sub
      have hcard_eq : ((pIncomp F P).filter (yX X ∈ ·)).card = ((pIncomp F P) \ (Ws.erase (W X))).card := by
        rw [card_sdiff_of_subset her_sub, card_erase_of_mem (mem_image.2 ⟨X, hX, rfl⟩), hWs_card]
        exact (hkey X hX).2.2
      have hfilt_eq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
      have hSm : S ∈ (pIncomp F P).filter (yX X ∈ ·) := hfilt_eq.symm ▸ mem_sdiff.2 ⟨hSR, hSnot⟩
      exact (mem_filter.1 hSm).2
    have hF4_pos : 1 ≤ (pF4 F P r).card := card_pos.2 hF4_ne
    by_cases ha1 : (pF4 F P r).card = 1
    · obtain ⟨X1, hX1_eq⟩ := card_eq_one.1 ha1
      have hX1 : X1 ∈ pF4 F P r := hX1_eq ▸ mem_singleton_self X1
      have hX1F : X1 ∈ F := (mem_filter.1 (mem_filter.1 hX1).1).1
      have hX1U : X1 = U := Finset.Subset.antisymm (hnorm.subset X1 hX1F) fun z hzU => by
        by_cases hzP : z ∈ P
        · exact (mem_filter.1 (mem_filter.1 hX1).1).2 hzP
        · obtain ⟨Y, hY, hzY⟩ := hUP_cov z (mem_sdiff.2 ⟨hzU, hzP⟩)
          have hYX : Y = X1 := mem_singleton.1 (hX1_eq ▸ hY)
          exact (mem_sdiff.1 (hYX ▸ hzY)).1
      exact hnorm.noTop (hX1U ▸ hX1F)
    · by_cases ha2 : (pF4 F P r).card = 2
      · obtain ⟨X1, X2, hne12, hF4_eq⟩ := card_eq_two.1 ha2
        have hX1 : X1 ∈ pF4 F P r := hF4_eq ▸ mem_insert_self X1 {X2}
        have hX2 : X2 ∈ pF4 F P r := hF4_eq ▸ mem_insert_of_mem (mem_singleton_self X2)
        have hpair := linear_hypergraph_full_deg_pairs (pF4 F P r) E hE_sub hE_ge2 hE_lin
          hX1 (hkey X1 hX1).2.1 X2 hX2 (Ne.symm hne12)
        rcases mem_image.1 hpair with ⟨Q, hQ5, hQedge⟩
        have hQF := (mem_filter.1 (mem_filter.1 hQ5).1).1
        have hX1m : X1 ∈ pEdge F P r Q := hQedge.symm ▸ mem_insert_self X1 {X2}
        have hX2m : X2 ∈ pEdge F P r Q := hQedge.symm ▸ mem_insert_of_mem (mem_singleton_self X2)
        have hX1Q : X1 ⊆ Q := (mem_filter.1 hX1m).2
        have hX2Q : X2 ⊆ Q := (mem_filter.1 hX2m).2
        have hQU : Q = U := Finset.Subset.antisymm (hnorm.subset Q hQF) fun z hzU => by
          by_cases hzP : z ∈ P
          · exact (mem_filter.1 (mem_filter.1 hQ5).1).2 hzP
          · obtain ⟨Y, hY, hzY⟩ := hUP_cov z (mem_sdiff.2 ⟨hzU, hzP⟩)
            rw [hF4_eq, mem_insert, mem_singleton] at hY
            rcases hY with rfl | rfl
            · exact hX1Q (mem_sdiff.1 hzY).1
            · exact hX2Q (mem_sdiff.1 hzY).1
        exact hnorm.noTop (hQU ▸ hQF)
      · have ha3 : 3 ≤ (pF4 F P r).card := by omega
        by_cases hR_eq_Ws : pIncomp F P = Ws
        · have hsub_p : (pF4 F P r).powersetCard 2 ⊆ E := by
            intro e he
            rcases mem_powersetCard.1 he with ⟨heF4, he2⟩
            obtain ⟨X1, X2, hne12, rfl⟩ := card_eq_two.1 he2
            have hX1 := heF4 (mem_insert_self X1 {X2})
            have hX2 := heF4 (mem_insert_of_mem (mem_singleton_self X2))
            exact linear_hypergraph_full_deg_pairs (pF4 F P r) E hE_sub hE_ge2 hE_lin
              hX1 (hkey X1 hX1).2.1 X2 hX2 (Ne.symm hne12)
          have hE_ge : (pF4 F P r).card.choose 2 ≤ E.card := by
            have := card_le_card hsub_p; rwa [card_powersetCard] at this
          have hch3 : 3 ≤ (pF4 F P r).card.choose 2 :=
            (by decide : 3 ≤ Nat.choose 3 2).trans (Nat.choose_le_choose 2 ha3)
          have hRa : (pIncomp F P).card = (pF4 F P r).card := by rw [hR_eq_Ws, hWs_card]
          obtain ⟨X0, hX0⟩ := hF4_ne
          have hRt := (hkey X0 hX0).1
          omega
        · obtain ⟨S, hSdiff⟩ := Finset.sdiff_nonempty.2 (fun hsub =>
            hR_eq_Ws (Finset.Subset.antisymm hsub hWs_sub))
          have hSR : S ∈ pIncomp F P := (mem_sdiff.1 hSdiff).1
          have hSnWs : S ∉ Ws := (mem_sdiff.1 hSdiff).2
          have hSF : S ∈ F := (mem_filter.1 hSR).1
          obtain ⟨X1, hX1⟩ := hF4_ne
          obtain ⟨X2, hX2e⟩ := card_pos.1 (show 0 < ((pF4 F P r).erase X1).card by
            rw [card_erase_of_mem hX1]; omega)
          have hX2 := (mem_erase.1 hX2e).2
          have hne21 := (mem_erase.1 hX2e).1
          obtain ⟨X3, hX3e⟩ := card_pos.1 (show 0 < (((pF4 F P r).erase X1).erase X2).card by
            rw [card_erase_of_mem hX2e, card_erase_of_mem hX1]; omega)
          have hne32 := (mem_erase.1 hX3e).1
          have hX3e1 := (mem_erase.1 hX3e).2
          have hne31 := (mem_erase.1 hX3e1).1
          have hX3 := (mem_erase.1 hX3e1).2
          have hpair12 := linear_hypergraph_full_deg_pairs (pF4 F P r) E hE_sub hE_ge2 hE_lin
            hX1 (hkey X1 hX1).2.1 X2 hX2 hne21
          rcases mem_image.1 hpair12 with ⟨Q12, hQ12_5, hQ12_edge⟩
          have hQ12F := (mem_filter.1 (mem_filter.1 hQ12_5).1).1
          have hX1m : X1 ∈ pEdge F P r Q12 := hQ12_edge.symm ▸ mem_insert_self X1 {X2}
          have hX2m : X2 ∈ pEdge F P r Q12 := hQ12_edge.symm ▸ mem_insert_of_mem (mem_singleton_self X2)
          have hX1Q12 : X1 ⊆ Q12 := (mem_filter.1 hX1m).2
          have hX2Q12 : X2 ⊆ Q12 := (mem_filter.1 hX2m).2
          have hy1S := hy_all X1 hX1 S hSR (fun h => hSnWs (erase_subset _ _ h))
          have hy2S := hy_all X2 hX2 S hSR (fun h => hSnWs (erase_subset _ _ h))
          let T := S ∩ Q12
          have hy1T : yX X1 ∈ T := mem_inter.2 ⟨hy1S, hX1Q12 (mem_sdiff.1 (hyX X1 hX1)).1⟩
          have hy2T : yX X2 ∈ T := mem_inter.2 ⟨hy2S, hX2Q12 (mem_sdiff.1 (hyX X2 hX2)).1⟩
          have hTR : T ∈ pIncomp F P :=
            mem_filter.2 ⟨hnorm.closed hSF hQ12F,
              fun hPsub => (mem_filter.1 hSR).2.1 (hPsub.trans inter_subset_left),
              fun hss => (mem_sdiff.1 (hyX X1 hX1)).2 (hss.subset hy1T)⟩
          have hTnWs : T ∉ Ws := by
            intro hTWs
            rcases mem_image.1 hTWs with ⟨Y, hY, hWT⟩
            by_cases hY1 : X1 = Y
            · exact hW_miss X2 hX2 Y hY (hY1 ▸ hne21) (hWT ▸ hy2T)
            · exact hW_miss X1 hX1 Y hY hY1 (hWT ▸ hy1T)
          have hy3T := hy_all X3 hX3 T hTR (fun h => hTnWs (erase_subset _ _ h))
          have hX3Q12 := rank5_meets_rank4_contains hnorm hP hrP hX3 hQ12_5
            (mem_inter.1 hy3T).2 (hyX X3 hX3)
          have hX3_in : X3 ∈ ({X1, X2} : Finset (Finset α)) :=
            hQ12_edge ▸ mem_filter.2 ⟨hX3, hX3Q12⟩
          simp only [mem_insert, mem_singleton] at hX3_in
          rcases hX3_in with rfl | rfl
          · exact hne31 rfl
          · exact hne32 rfl
  · push Not at hall_inR
    obtain ⟨X, hX, hXR_empty⟩ := hall_inR
    have hyU := hnorm.subset X (mem_filter.1 (mem_filter.1 hX).1).1 (mem_sdiff.1 (hyX X hX)).1
    have hyt := hfreq (yX X) hyU
    have hsp := pointOccurs_split_outside (F := F) (P := P) (mem_sdiff.1 (hyX X hX)).2
    have hR0 : ((pIncomp F P).filter (yX X ∈ ·)).card = 0 := by rw [hXR_empty]; rfl
    have hc := hyX_cont_card X hX
    have hd_le_a := linear_hypergraph_deg_le (pF4 F P r) E hE_sub hE_ge2 hE_lin hX
    have hd_le_E : (E.filter (X ∈ ·)).card ≤ E.card := card_le_card (filter_subset _ _)
    have hF4pos : 1 ≤ (pF4 F P r).card := card_pos.2 ⟨X, hX⟩
    omega

/-- Step 1 of `frankl-plane-cap-64m.md`: for every rank-3 member `P ∈ F` with at least one
proper closed subset in a normalized rank-at-most-5 intersection-closed family of size `2t`,
we have `g(P) + ℓ(P) ≤ t`. -/
theorem rank_three_u_le_t
    {F : Finset (Finset α)} {U P : Finset α} {r : Finset α → ℕ}
    (hnorm : Normalized F U r) {t : ℕ} (hFcard : F.card = 2 * t)
    (hP : P ∈ F) (hrP : r P = 3) (hℓ : 1 ≤ (F.filter (· ⊂ P)).card) :
    occurs F P + (F.filter (· ⊂ P)).card ≤ t := by
  by_contra hgt
  have hu : t + 1 ≤ (pContainers F P).card + (pProperSub F P).card := by
    rw [pContainers_card_eq_occurs, pProperSub_card_eq]; omega
  by_cases hE0 : (pE0 F U P r).Nonempty
  · exact rank_three_u_le_t_e0_nonempty hnorm hFcard hP hrP (pProperSub_card_eq F P ▸ hℓ) hE0 hu
  · exact rank_three_u_le_t_e0_empty hnorm hFcard hP hrP (pProperSub_card_eq F P ▸ hℓ)
      (not_nonempty_iff_eq_empty.1 hE0) hu

/-! ## Step 2: Exact double count with slack `ε = 2 + 2√(2g)` -/

private def pBlockHits (F : Finset (Finset α)) (P : Finset α) (r : Finset α → ℕ)
    (S : Finset α) : Finset (Finset α) :=
  (pF4 F P r).filter (fun X => (S ∩ (X \ P)).Nonempty)

private def pQhit (F : Finset (Finset α)) (U P : Finset α) (r : Finset α → ℕ)
    (S : Finset α) : Finset (Finset α) :=
  (pQ1 F U P r).filter (fun Q => 2 ≤ (pEdge F P r Q ∩ pBlockHits F P r S).card)

private theorem pSQ_props {F : Finset (Finset α)} {U P : Finset α} {r : Finset α → ℕ}
    (hnorm : Normalized F U r) (hP : P ∈ F) (hrP : r P = 3)
    {S Q : Finset α} (hSR : S ∈ pIncomp F P) (hQh : Q ∈ pQhit F U P r S) :
    S ∩ Q ∈ pIncomp F P ∧
    pBlockHits F P r (S ∩ Q) = pEdge F P r Q ∩ pBlockHits F P r S ∧
    Disjoint (S ∩ Q) (pE0 F U P r) := by
  have hQ1 := (mem_filter.1 hQh).1
  have hQ5 := (mem_filter.1 hQ1).1
  have hQF := (mem_filter.1 (mem_filter.1 hQ5).1).1
  have hSF := (mem_filter.1 hSR).1
  have h2 := (mem_filter.1 hQh).2
  have hKeq : pBlockHits F P r (S ∩ Q) = pEdge F P r Q ∩ pBlockHits F P r S := by
    ext X
    simp only [pBlockHits, pEdge, mem_filter, mem_inter]
    constructor
    · rintro ⟨hX4, ⟨z, hz⟩⟩
      have hzS := (mem_inter.1 (mem_inter.1 hz).1).1
      have hzQ := (mem_inter.1 (mem_inter.1 hz).1).2
      have hzXP := (mem_inter.1 hz).2
      exact ⟨⟨hX4, rank5_meets_rank4_contains hnorm hP hrP hX4 hQ5 hzQ hzXP⟩,
        ⟨hX4, ⟨z, mem_inter.2 ⟨hzS, hzXP⟩⟩⟩⟩
    · rintro ⟨⟨hX4, hXQ⟩, ⟨_, ⟨z, hz⟩⟩⟩
      have hzS := (mem_inter.1 hz).1
      have hzXP := (mem_inter.1 hz).2
      exact ⟨hX4, ⟨z, mem_inter.2 ⟨mem_inter.2 ⟨hzS, hXQ (mem_sdiff.1 hzXP).1⟩, hzXP⟩⟩⟩
  obtain ⟨X0, hX0⟩ := card_pos.1 (by rw [hKeq]; omega : 0 < (pBlockHits F P r (S ∩ Q)).card)
  obtain ⟨z0, hz0⟩ := (mem_filter.1 hX0).2
  refine ⟨mem_filter.2 ⟨hnorm.closed hSF hQF,
    fun hPsub => (mem_filter.1 hSR).2.1 (hPsub.trans inter_subset_left),
    fun hss => (mem_sdiff.1 (mem_inter.1 hz0).2).2 (hss.subset (mem_inter.1 hz0).1)⟩, hKeq, ?_⟩
  rw [disjoint_left]
  intro z hzSQ hzE0
  exact (mem_filter.1 hQ1).2 ⟨z, mem_inter.2 ⟨(mem_inter.1 hzSQ).2, hzE0⟩⟩

private theorem pSQ_injOn {F : Finset (Finset α)} {U P : Finset α} {r : Finset α → ℕ}
    (hnorm : Normalized F U r) (hP : P ∈ F) (hrP : r P = 3)
    {S : Finset α} (hSR : S ∈ pIncomp F P) :
    Set.InjOn (fun Q => S ∩ Q) (pQhit F U P r S : Set (Finset α)) := by
  intro Q₁ h₁ Q₂ h₂ hEq
  by_contra hne
  have hK1 := (pSQ_props hnorm hP hrP hSR h₁).2.1
  have hK2 := (pSQ_props hnorm hP hrP hSR h₂).2.1
  have hsub : pEdge F P r Q₁ ∩ pBlockHits F P r S ⊆ pEdge F P r Q₁ ∩ pEdge F P r Q₂ := by
    intro X hX
    have hKeq12 : pBlockHits F P r (S ∩ Q₁) = pBlockHits F P r (S ∩ Q₂) :=
      congrArg (pBlockHits F P r) hEq
    rw [hK1, hK2] at hKeq12
    have hX2 : X ∈ pEdge F P r Q₂ ∩ pBlockHits F P r S := hKeq12 ▸ hX
    exact mem_inter.2 ⟨(mem_inter.1 hX).1, (mem_inter.1 hX2).1⟩
  have hlin := q1_linear hnorm (mem_filter.1 (mem_filter.1 h₁).1).1 (mem_filter.1 (mem_filter.1 h₂).1).1 hne
  have h2 := (mem_filter.1 h₁).2
  have hc := card_le_card hsub
  omega

private theorem pSQ_m_eq_one {F : Finset (Finset α)} {U P : Finset α} {r : Finset α → ℕ}
    (hnorm : Normalized F U r) (hP : P ∈ F) (hrP : r P = 3)
    {S Q : Finset α} (hSR : S ∈ pIncomp F P) (hQh : Q ∈ pQhit F U P r S) :
    (pQhit F U P r (S ∩ Q)).card = 1 := by
  have hQ1 := (mem_filter.1 hQh).1
  have hKeq := (pSQ_props hnorm hP hrP hSR hQh).2.1
  have hQh_eq : pQhit F U P r (S ∩ Q) = {Q} := by
    ext Q'
    simp only [pQhit, mem_filter, mem_singleton]
    constructor
    · rintro ⟨hQ'1, h2⟩
      by_contra hne
      have hsub : pEdge F P r Q' ∩ pBlockHits F P r (S ∩ Q) ⊆ pEdge F P r Q' ∩ pEdge F P r Q := by
        rw [hKeq]
        intro X hX
        exact mem_inter.2 ⟨(mem_inter.1 hX).1, (mem_inter.1 (mem_inter.1 hX).2).1⟩
      have hlin := q1_linear hnorm (mem_filter.1 hQ'1).1 (mem_filter.1 hQ1).1 hne
      have hc := card_le_card hsub
      omega
    · intro hEq
      rw [hEq]
      refine ⟨hQ1, ?_⟩
      rw [hKeq]
      have heq : pEdge F P r Q ∩ (pEdge F P r Q ∩ pBlockHits F P r S) =
          pEdge F P r Q ∩ pBlockHits F P r S := by ext X; simp
      rw [heq]
      exact (mem_filter.1 hQh).2
  simp [hQh_eq]

/-- Step 2a: Upper bound on `∑_{S ∈ R} m(S)` from the maximizer `S*`. -/
private theorem p_sum_m_le {F : Finset (Finset α)} {U P : Finset α} {r : Finset α → ℕ}
    (hnorm : Normalized F U r) (hP : P ∈ F) (hrP : r P = 3)
    {Sstar : Finset α} (hSstarR : Sstar ∈ pIncomp F P)
    (hmax : ∀ S ∈ pIncomp F P, (pQhit F U P r S).card ≤ (pQhit F U P r Sstar).card) :
    let M := (pQhit F U P r Sstar).card
    M ≤ (pIncomp F P).card ∧
    ∑ S ∈ pIncomp F P, (pQhit F U P r S).card ≤ M * ((pIncomp F P).card + 1 - M) := by
  dsimp only
  let M := (pQhit F U P r Sstar).card
  let imgs := (pQhit F U P r Sstar).image (fun Q => Sstar ∩ Q)
  have himgs_sub : imgs ⊆ pIncomp F P := by
    intro Z hZ; rcases mem_image.1 hZ with ⟨Q, hQ, rfl⟩
    exact (pSQ_props hnorm hP hrP hSstarR hQ).1
  have himgs_card : imgs.card = M := card_image_of_injOn (pSQ_injOn hnorm hP hrP hSstarR)
  have hM_le_R : M ≤ (pIncomp F P).card := himgs_card ▸ card_le_card himgs_sub
  refine ⟨hM_le_R, ?_⟩
  have hsplit_sum : ∑ S ∈ pIncomp F P, (pQhit F U P r S).card =
      (∑ S ∈ imgs, (pQhit F U P r S).card) + ∑ S ∈ pIncomp F P \ imgs, (pQhit F U P r S).card := by
    rw [add_comm, Finset.sum_sdiff himgs_sub]
  have h1 : ∑ S ∈ imgs, (pQhit F U P r S).card = M := by
    calc ∑ S ∈ imgs, (pQhit F U P r S).card = ∑ _ ∈ imgs, 1 := by
          refine sum_congr rfl fun Z hZ => ?_
          rcases mem_image.1 hZ with ⟨Q, hQ, rfl⟩
          exact pSQ_m_eq_one hnorm hP hrP hSstarR hQ
      _ = imgs.card := by simp
      _ = M := himgs_card
  have h2 : ∑ S ∈ pIncomp F P \ imgs, (pQhit F U P r S).card ≤ ((pIncomp F P).card - M) * M := by
    calc ∑ S ∈ pIncomp F P \ imgs, (pQhit F U P r S).card
        ≤ ∑ _ ∈ pIncomp F P \ imgs, M := sum_le_sum fun S hS => hmax S (mem_sdiff.1 hS).1
      _ = (pIncomp F P \ imgs).card * M := by simp
      _ = ((pIncomp F P).card - M) * M := by rw [card_sdiff_of_subset himgs_sub, himgs_card]
  have hM_arith : M + ((pIncomp F P).card - M) * M = M * ((pIncomp F P).card + 1 - M) := by
    have : (pIncomp F P).card + 1 - M = ((pIncomp F P).card - M) + 1 := by omega
    rw [this]; ring
  calc ∑ S ∈ pIncomp F P, (pQhit F U P r S).card
      = (∑ S ∈ imgs, (pQhit F U P r S).card) + ∑ S ∈ pIncomp F P \ imgs, (pQhit F U P r S).card := hsplit_sum
    _ ≤ M + ((pIncomp F P).card - M) * M := Nat.add_le_add h1.le h2
    _ = M * ((pIncomp F P).card + 1 - M) := hM_arith

/-- Step 2b: Lower bound on `∑_{S ∈ R} m(S)` by pair occurrence inside `R`. -/
private theorem p_sum_m_ge {F : Finset (Finset α)} {U P : Finset α} {r : Finset α → ℕ}
    (hnorm : Normalized F U r) {t : ℕ} (hFcard : F.card = 2 * t)
    (hP : P ∈ F) (hrP : r P = 3) :
    ((pQ1 F U P r).card : ℤ) *
      (((pContainers F P).card : ℤ) + ((pProperSub F P).card : ℤ) -
        2 * (((pF4 F P r).card : ℤ) + ((pQ0 F U P r).card : ℤ))) ≤
      (∑ S ∈ pIncomp F P, (pQhit F U P r S).card : ℤ) := by
  classical
  have hfreq : ∀ y ∈ U, t ≤ pointOccurs F y := fun y hy => by have := hnorm.half y hy; omega
  have hpart : (pContainers F P).card + (pProperSub F P).card + (pIncomp F P).card = 2 * t := by
    have := pPartition_card F P; omega
  let E := (pQ1 F U P r).image (pEdge F P r)
  have hE_sub : ∀ e ∈ E, e ⊆ pF4 F P r := by
    intro e he; rcases mem_image.1 he with ⟨Q, _, rfl⟩; exact filter_subset _ _
  have hE_ge2 : ∀ e ∈ E, 2 ≤ e.card := by
    intro e he; rcases mem_image.1 he with ⟨Q, hQ1, rfl⟩; exact q1_edge_ge_two hnorm hP hrP hQ1
  have hE_lin : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1 := by
    intro e₁ he₁ e₂ he₂ hne
    rcases mem_image.1 he₁ with ⟨Q₁, hQ₁, rfl⟩
    rcases mem_image.1 he₂ with ⟨Q₂, hQ₂, rfl⟩
    exact q1_linear hnorm (mem_filter.1 hQ₁).1 (mem_filter.1 hQ₂).1 (fun h => hne (by rw [h]))
  have hy_R_ge : ∀ X ∈ pF4 F P r, ∀ y ∈ X \ P,
      (t : ℤ) - (((pF4 F P r).card : ℤ) + ((pQ0 F U P r).card : ℤ)) ≤
      (((pIncomp F P).filter (y ∈ ·)).card : ℤ) := by
    intro X hX y hy
    have hyU := hnorm.subset X (mem_filter.1 (mem_filter.1 hX).1).1 (mem_sdiff.1 hy).1
    have hyt := hfreq y hyU
    have hsp := pointOccurs_split_outside (F := F) (P := P) (mem_sdiff.1 hy).2
    have hsubC : (pContainers F P).filter (y ∈ ·) ⊆
        insert X (pQ0 F U P r ∪ (pQ1 F U P r).filter (fun Q => X ⊆ Q)) := by
      intro Q hQ
      have hQC := (mem_filter.1 hQ).1
      have hyQ := (mem_filter.1 hQ).2
      have hQF := (mem_filter.1 hQC).1
      have hPQ := (mem_filter.1 hQC).2
      have hyP := (mem_sdiff.1 hy).2
      have hneP : Q ≠ P := fun h => hyP (h ▸ hyQ)
      have hgt : 3 < r Q := hrP ▸ hnorm.mono hP hQF (Finset.ssubset_iff_subset_ne.2 ⟨hPQ, Ne.symm hneP⟩)
      have hle := hnorm.top Q hQF
      have h45 : r Q = 4 ∨ r Q = 5 := by omega
      rcases h45 with hr4 | hr5
      · apply mem_insert.2; left
        by_contra hneX
        exact disjoint_left.1 (rank4_blocks_disjoint hnorm hP hrP hX (mem_filter.2 ⟨hQC, hr4⟩) (Ne.symm hneX))
          hy (mem_sdiff.2 ⟨hyQ, hyP⟩)
      · apply mem_insert.2; right
        have hQ5 : Q ∈ pF5 F P r := mem_filter.2 ⟨hQC, hr5⟩
        by_cases hE0Q : (Q ∩ pE0 F U P r).Nonempty
        · exact mem_union_left _ (mem_filter.2 ⟨hQ5, hE0Q⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨mem_filter.2 ⟨hQ5, hE0Q⟩,
            rank5_meets_rank4_contains hnorm hP hrP hX hQ5 hyQ hy⟩)
    have hdeg_eq : ((pQ1 F U P r).filter (fun Q => X ⊆ Q)).card = (E.filter (X ∈ ·)).card := by
      have himg : E.filter (X ∈ ·) = ((pQ1 F U P r).filter (fun Q => X ⊆ Q)).image (pEdge F P r) := by
        ext e
        simp only [mem_filter, mem_image, E, pEdge]
        constructor
        · rintro ⟨⟨Q, hQ1, rfl⟩, hXe⟩; exact ⟨Q, ⟨hQ1, (mem_filter.1 hXe).2⟩, rfl⟩
        · rintro ⟨Q, ⟨hQ1, hXQ⟩, rfl⟩; exact ⟨⟨Q, hQ1, rfl⟩, mem_filter.2 ⟨hX, hXQ⟩⟩
      rw [himg, card_image_of_injOn (fun Q₁ h₁ Q₂ h₂ =>
        pEdge_injOn hnorm hP hrP (mem_filter.1 h₁).1 (mem_filter.1 h₂).1)]
    have hdeg_le : ((pQ1 F U P r).filter (fun Q => X ⊆ Q)).card ≤ (pF4 F P r).card - 1 :=
      hdeg_eq ▸ linear_hypergraph_deg_le (pF4 F P r) E hE_sub hE_ge2 hE_lin hX
    have hc1 := card_le_card hsubC
    have hc2 : (insert X (pQ0 F U P r ∪ (pQ1 F U P r).filter (fun Q => X ⊆ Q))).card ≤
        (pQ0 F U P r).card + ((pQ1 F U P r).filter (fun Q => X ⊆ Q)).card + 1 :=
      (card_insert_le X _).trans (Nat.add_le_add_right (card_union_le _ _) 1)
    have hF4pos : 1 ≤ (pF4 F P r).card := card_pos.2 ⟨X, hX⟩
    omega
  have hsum_eq : ∑ S ∈ pIncomp F P, (pQhit F U P r S).card =
      ∑ Q ∈ pQ1 F U P r, ((pIncomp F P).filter (fun S => 2 ≤ (pEdge F P r Q ∩ pBlockHits F P r S).card)).card := by
    calc ∑ S ∈ pIncomp F P, (pQhit F U P r S).card
        = ∑ S ∈ pIncomp F P, ∑ Q ∈ pQ1 F U P r, (if 2 ≤ (pEdge F P r Q ∩ pBlockHits F P r S).card then 1 else 0) := by
            refine sum_congr rfl fun S _ => by simp only [pQhit, Finset.card_filter]
      _ = ∑ Q ∈ pQ1 F U P r, ∑ S ∈ pIncomp F P, (if 2 ≤ (pEdge F P r Q ∩ pBlockHits F P r S).card then 1 else 0) := sum_comm
      _ = _ := by refine sum_congr rfl fun Q _ => by simp only [Finset.card_filter]
  rw [← Nat.cast_sum, hsum_eq, Nat.cast_sum]
  have hconst : ((pQ1 F U P r).card : ℤ) *
      (((pContainers F P).card : ℤ) + ((pProperSub F P).card : ℤ) -
        2 * (((pF4 F P r).card : ℤ) + ((pQ0 F U P r).card : ℤ))) =
      ∑ _ ∈ pQ1 F U P r, (((pContainers F P).card : ℤ) + ((pProperSub F P).card : ℤ) -
        2 * (((pF4 F P r).card : ℤ) + ((pQ0 F U P r).card : ℤ))) := by
    simp only [Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  refine sum_le_sum fun Q hQ1 => ?_
  obtain ⟨X₁, hX₁, X₂, hX₂, hne12⟩ := one_lt_card.1
    (show 1 < (pEdge F P r Q).card by have := q1_edge_ge_two hnorm hP hrP hQ1; omega)
  have hX₁4 := (mem_filter.1 hX₁).1
  have hX₂4 := (mem_filter.1 hX₂).1
  obtain ⟨y₁, hy₁⟩ := rank4_block_nonempty hrP hX₁4
  obtain ⟨y₂, hy₂⟩ := rank4_block_nonempty hrP hX₂4
  have h1 := hy_R_ge X₁ hX₁4 y₁ hy₁
  have h2 := hy_R_ge X₂ hX₂4 y₂ hy₂
  have hinter_sub : ((pIncomp F P).filter (y₁ ∈ ·)) ∩ ((pIncomp F P).filter (y₂ ∈ ·)) ⊆
      (pIncomp F P).filter (fun S => 2 ≤ (pEdge F P r Q ∩ pBlockHits F P r S).card) := by
    intro S hS
    rcases mem_inter.1 hS with ⟨hS1, hS2⟩
    refine mem_filter.2 ⟨(mem_filter.1 hS1).1, ?_⟩
    have hX₁K : X₁ ∈ pBlockHits F P r S := mem_filter.2 ⟨hX₁4, ⟨y₁, mem_inter.2 ⟨(mem_filter.1 hS1).2, hy₁⟩⟩⟩
    have hX₂K : X₂ ∈ pBlockHits F P r S := mem_filter.2 ⟨hX₂4, ⟨y₂, mem_inter.2 ⟨(mem_filter.1 hS2).2, hy₂⟩⟩⟩
    have hc := card_le_card (insert_subset_iff.2 ⟨mem_inter.2 ⟨hX₁, hX₁K⟩,
      singleton_subset_iff.2 (mem_inter.2 ⟨hX₂, hX₂K⟩)⟩)
    rwa [card_pair hne12] at hc
  have hunion_le := card_le_card (union_subset (filter_subset (y₁ ∈ ·) (pIncomp F P)) (filter_subset (y₂ ∈ ·) (pIncomp F P)))
  have hinc := card_union_add_card_inter ((pIncomp F P).filter (y₁ ∈ ·)) ((pIncomp F P).filter (y₂ ∈ ·))
  have hle := card_le_card hinter_sub
  omega

/-- Step 2c: Upper bound on `M = (pQhit F U P r Sstar).card` with slack `2 + 2d` (`d^2 ≤ 2g`). -/
private theorem p_M_upper_bound {F : Finset (Finset α)} {U P : Finset α} {r : Finset α → ℕ}
    (hnorm : Normalized F U r) {t : ℕ} (hFcard : F.card = 2 * t)
    (hP : P ∈ F) (hrP : r P = 3) (hℓ : 3 ≤ (pProperSub F P).card)
    {Sstar : Finset α} (hSstarR : Sstar ∈ pIncomp F P) :
    ∃ d : ℤ, 0 ≤ d ∧ d ^ 2 ≤ 2 * ((pContainers F P).card : ℤ) ∧
      ((pQhit F U P r Sstar).card : ℤ) ≤
        (t : ℤ) - (((pContainers F P).card : ℤ) + ((pProperSub F P).card : ℤ)) -
          (((pF4 F P r).card : ℤ) + ((pQ0 F U P r).card : ℤ)) + 2 + 2 * d := by
  classical
  have hfreq : ∀ y ∈ U, t ≤ pointOccurs F y := fun y hy => by have := hnorm.half y hy; omega
  have hu_le : (pContainers F P).card + (pProperSub F P).card ≤ t := by
    simpa [pContainers_card_eq_occurs, pProperSub_card_eq] using
      rank_three_u_le_t hnorm hFcard hP hrP (pProperSub_card_eq F P ▸ by omega)
  have hpart : (pContainers F P).card + (pProperSub F P).card + (pIncomp F P).card = 2 * t := by
    have := pPartition_card F P; omega
  have hsplit : (pContainers F P).card = 1 + (pF4 F P r).card + (pF5 F P r).card :=
    pContainers_rank_split hnorm hP hrP
  have hF5_split : (pQ0 F U P r).card + (pQ1 F U P r).card = (pF5 F P r).card :=
    filter_partition (pF5 F P r) (fun Q => (Q ∩ pE0 F U P r).Nonempty)
  -- Build witnesses `W4` (for `X ∈ pF4`) and `W0` (for `Q ∈ pQ0`) in `pIncomp F P`.
  have hU_ne : U.Nonempty := by
    obtain ⟨z, hz⟩ := Finset.sdiff_nonempty.2 (fun hsub =>
      hnorm.noTop ((Finset.Subset.antisymm (hnorm.subset P hP) hsub) ▸ hP))
    exact ⟨z, (mem_sdiff.1 hz).1⟩
  have hex_y : ∀ X, ∃ y : α, X ∈ pF4 F P r → y ∈ X \ P := fun X => by
    by_cases hX : X ∈ pF4 F P r
    · obtain ⟨y, hy⟩ := rank4_block_nonempty hrP hX; exact ⟨y, fun _ => hy⟩
    · exact ⟨hU_ne.choose, fun h => False.elim (hX h)⟩
  choose yX hyX using hex_y
  have hyX_inR : ∀ X ∈ pF4 F P r, ((pIncomp F P).filter (yX X ∈ ·)).Nonempty := by
    intro X hX
    have hyU := hnorm.subset X (mem_filter.1 (mem_filter.1 hX).1).1 (mem_sdiff.1 (hyX X hX)).1
    have hsp := pointOccurs_split_outside (F := F) (P := P) (mem_sdiff.1 (hyX X hX)).2
    have hC_le := card_le_card (filter_subset (yX X ∈ ·) (pContainers F P))
    have hyt := hfreq (yX X) hyU
    exact card_pos.1 (by omega)
  let W4 (X : Finset α) : Finset α :=
    if hX : X ∈ pF4 F P r then (hyX_inR X hX).choose ∩ X else ∅
  have hW4 : ∀ X (hX : X ∈ pF4 F P r), W4 X ∈ pIncomp F P ∧ yX X ∈ W4 X ∧ W4 X \ P ⊆ X \ P := by
    intro X hX
    simp only [W4, hX, ↓reduceDIte]
    have hs := (hyX_inR X hX).choose_spec
    have hSR := (mem_filter.1 hs).1
    have hSF := (mem_filter.1 hSR).1
    have hXF := (mem_filter.1 (mem_filter.1 hX).1).1
    have hyI : yX X ∈ (hyX_inR X hX).choose ∩ X :=
      mem_inter.2 ⟨(mem_filter.1 hs).2, (mem_sdiff.1 (hyX X hX)).1⟩
    exact ⟨mem_filter.2 ⟨hnorm.closed hSF hXF,
      fun hPsub => (mem_filter.1 hSR).2.1 (hPsub.trans inter_subset_left),
      fun hss => (mem_sdiff.1 (hyX X hX)).2 (hss.subset hyI)⟩, hyI,
      fun z hz => mem_sdiff.2 ⟨(mem_inter.1 (mem_sdiff.1 hz).1).2, (mem_sdiff.1 hz).2⟩⟩
  have hW4_miss : ∀ X ∈ pF4 F P r, ∀ Y ∈ pF4 F P r, X ≠ Y → yX X ∉ W4 Y := by
    intro X hX Y hY hne hyW
    have hyY := (hW4 Y hY).2.2 (mem_sdiff.2 ⟨hyW, (mem_sdiff.1 (hyX X hX)).2⟩)
    exact disjoint_left.1 (rank4_blocks_disjoint hnorm hP hrP hX hY hne) (hyX X hX) hyY
  have hW4_inj : Set.InjOn W4 (pF4 F P r : Set (Finset α)) := by
    intro X hX Y hY hEq; by_contra hne; exact hW4_miss X hX Y hY hne (hEq ▸ (hW4 X hX).2.1)
  have hW4_disj_E0 : ∀ X ∈ pF4 F P r, Disjoint (W4 X) (pE0 F U P r) := by
    intro X hX; rw [disjoint_left]; intro z hzW hzE0
    have hzP := (mem_sdiff.1 (mem_sdiff.1 hzE0).1).2
    exact (mem_sdiff.1 hzE0).2 (mem_biUnion.2 ⟨X, hX, (hW4 X hX).2.2 (mem_sdiff.2 ⟨hzW, hzP⟩)⟩)
  have hW4_K_one : ∀ X ∈ pF4 F P r, (pBlockHits F P r (W4 X)).card = 1 := by
    intro X hX
    have hKeq : pBlockHits F P r (W4 X) = {X} := by
      ext Y; simp only [pBlockHits, mem_filter, mem_singleton]
      constructor
      · rintro ⟨hY4, ⟨z, hz⟩⟩
        have hzXP := (hW4 X hX).2.2 (mem_sdiff.2 ⟨(mem_inter.1 hz).1, (mem_sdiff.1 (mem_inter.1 hz).2).2⟩)
        by_contra hne
        exact disjoint_left.1 (rank4_blocks_disjoint hnorm hP hrP hY4 hX hne) (mem_inter.1 hz).2 hzXP
      · intro hYX; rw [hYX]; exact ⟨hX, ⟨yX X, mem_inter.2 ⟨(hW4 X hX).2.1, hyX X hX⟩⟩⟩
    simp [hKeq]
  let W4s := (pF4 F P r).image W4
  let Imgs := (pQhit F U P r Sstar).image (fun Q => Sstar ∩ Q)
  have hW4s_card : W4s.card = (pF4 F P r).card := card_image_of_injOn hW4_inj
  have hW4s_sub : W4s ⊆ pIncomp F P := by
    intro Z hZ; rcases mem_image.1 hZ with ⟨X, hX, rfl⟩; exact (hW4 X hX).1
  have hImgs_card : Imgs.card = (pQhit F U P r Sstar).card :=
    card_image_of_injOn (pSQ_injOn hnorm hP hrP hSstarR)
  have hImgs_sub : Imgs ⊆ pIncomp F P := by
    intro Z hZ; rcases mem_image.1 hZ with ⟨Q, hQ, rfl⟩; exact (pSQ_props hnorm hP hrP hSstarR hQ).1
  have hDisj_4_I : Disjoint W4s Imgs := by
    rw [disjoint_left]; intro Z h4 hI
    rcases mem_image.1 h4 with ⟨X, hX, rfl⟩
    rcases mem_image.1 hI with ⟨Q, hQ, hEq⟩
    have hK1 := hW4_K_one X hX
    have hK2 := (pSQ_props hnorm hP hrP hSstarR hQ).2.1
    have h2 := (mem_filter.1 hQ).2
    rw [← hEq, hK2] at hK1; omega
  -- Case A: `pQ0` nonempty (`d = 0`).
  by_cases hQ0ne : (pQ0 F U P r).Nonempty
  · have hex_eQ : ∀ Q, ∃ e : α, Q ∈ pQ0 F U P r → e ∈ Q ∩ pE0 F U P r := fun Q => by
      by_cases hQ : Q ∈ pQ0 F U P r
      · obtain ⟨e, he⟩ := (mem_filter.1 hQ).2; exact ⟨e, fun _ => he⟩
      · exact ⟨hU_ne.choose, fun h => False.elim (hQ h)⟩
    choose eQ heQ using hex_eQ
    have heQ_inR : ∀ Q ∈ pQ0 F U P r, ((pIncomp F P).filter (eQ Q ∈ ·)).Nonempty := by
      intro Q hQ
      have heE0 := (mem_inter.1 (heQ Q hQ)).2
      have heUP := (mem_sdiff.1 heE0).1
      have hsp := pointOccurs_split_outside (F := F) (P := P) (mem_sdiff.1 heUP).2
      have hC_le := card_le_card (filter_subset (eQ Q ∈ ·) (pContainers F P))
      have het := hfreq (eQ Q) (mem_sdiff.1 heUP).1
      exact card_pos.1 (by omega)
    let W0 (Q : Finset α) : Finset α :=
      if hQ : Q ∈ pQ0 F U P r then (heQ_inR Q hQ).choose ∩ Q else ∅
    have hW0 : ∀ Q (hQ : Q ∈ pQ0 F U P r), W0 Q ∈ pIncomp F P ∧ eQ Q ∈ W0 Q ∧ W0 Q ⊆ Q := by
      intro Q hQ
      simp only [W0, hQ, ↓reduceDIte]
      have hs := (heQ_inR Q hQ).choose_spec
      have hSR := (mem_filter.1 hs).1
      have hSF := (mem_filter.1 hSR).1
      have hQF := (mem_filter.1 (mem_filter.1 (mem_filter.1 hQ).1).1).1
      have heE0 := (mem_inter.1 (heQ Q hQ)).2
      have heP := (mem_sdiff.1 (mem_sdiff.1 heE0).1).2
      have heI : eQ Q ∈ (heQ_inR Q hQ).choose ∩ Q :=
        mem_inter.2 ⟨(mem_filter.1 hs).2, (mem_inter.1 (heQ Q hQ)).1⟩
      exact ⟨mem_filter.2 ⟨hnorm.closed hSF hQF,
        fun hPsub => (mem_filter.1 hSR).2.1 (hPsub.trans inter_subset_left),
        fun hss => heP (hss.subset heI)⟩, heI, inter_subset_right⟩
    have hW0_miss : ∀ Q₁ ∈ pQ0 F U P r, ∀ Q₂ ∈ pQ0 F U P r, Q₁ ≠ Q₂ → eQ Q₁ ∉ W0 Q₂ := by
      intro Q₁ h₁ Q₂ h₂ hne heW
      have hQ₁C := (mem_filter.1 (mem_filter.1 h₁).1).1
      have hQ₂C := (mem_filter.1 (mem_filter.1 h₂).1).1
      exact hne (e0_unique_container hnorm hP hrP (mem_inter.1 (heQ Q₁ h₁)).2 hQ₁C hQ₂C
        (mem_inter.1 (heQ Q₁ h₁)).1 ((hW0 Q₂ h₂).2.2 heW))
    have hW0_inj : Set.InjOn W0 (pQ0 F U P r : Set (Finset α)) := by
      intro Q₁ h₁ Q₂ h₂ hEq; by_contra hne; exact hW0_miss Q₁ h₁ Q₂ h₂ hne (hEq ▸ (hW0 Q₁ h₁).2.1)
    let W0s := (pQ0 F U P r).image W0
    have hW0s_card : W0s.card = (pQ0 F U P r).card := card_image_of_injOn hW0_inj
    have hW0s_sub : W0s ⊆ pIncomp F P := by
      intro Z hZ; rcases mem_image.1 hZ with ⟨Q, hQ, rfl⟩; exact (hW0 Q hQ).1
    have hDisj_4_0 : Disjoint W4s W0s := by
      rw [disjoint_left]; intro Z h4 h0
      rcases mem_image.1 h4 with ⟨X, hX, rfl⟩
      rcases mem_image.1 h0 with ⟨Q, hQ, hEq⟩
      exact disjoint_left.1 (hW4_disj_E0 X hX) (hEq ▸ (hW0 Q hQ).2.1) (mem_inter.1 (heQ Q hQ)).2
    have hDisj_0_I : Disjoint W0s Imgs := by
      rw [disjoint_left]; intro Z h0 hI
      rcases mem_image.1 h0 with ⟨Q, hQ, rfl⟩
      rcases mem_image.1 hI with ⟨Q', hQ', hEq⟩
      exact disjoint_left.1 (pSQ_props hnorm hP hrP hSstarR hQ').2.2
        (hEq ▸ (hW0 Q hQ).2.1) (mem_inter.1 (heQ Q hQ)).2
    obtain ⟨Qstar, hQstar⟩ := hQ0ne
    refine ⟨0, le_refl 0, by positivity, ?_⟩
    have heE0 := (mem_inter.1 (heQ Qstar hQstar)).2
    have heUP := (mem_sdiff.1 heE0).1
    have heC_le : ((pContainers F P).filter (eQ Qstar ∈ ·)).card ≤ 1 :=
      card_le_one.2 fun Q₁ h₁ Q₂ h₂ => e0_unique_container hnorm hP hrP heE0
        (mem_filter.1 h₁).1 (mem_filter.1 h₂).1 (mem_filter.1 h₁).2 (mem_filter.1 h₂).2
    have hsp := pointOccurs_split_outside (F := F) (P := P) (mem_sdiff.1 heUP).2
    have het := hfreq (eQ Qstar) (mem_sdiff.1 heUP).1
    let Avoid := W4s ∪ (W0s.erase (W0 Qstar)) ∪ Imgs
    have hAvoid_sub : Avoid ⊆ pIncomp F P :=
      union_subset (union_subset hW4s_sub ((erase_subset _ _).trans hW0s_sub)) hImgs_sub
    have hDisj_e : Disjoint ((pIncomp F P).filter (eQ Qstar ∈ ·)) Avoid := by
      rw [disjoint_left]; intro Z hZe hZA
      have heZ := (mem_filter.1 hZe).2
      rcases mem_union.1 hZA with h40 | hI
      · rcases mem_union.1 h40 with h4 | h0
        · rcases mem_image.1 h4 with ⟨X, hX, rfl⟩
          exact disjoint_left.1 (hW4_disj_E0 X hX) heZ heE0
        · rcases mem_erase.1 h0 with ⟨hneW, h0m⟩
          rcases mem_image.1 h0m with ⟨Q, hQ, rfl⟩
          exact hW0_miss Qstar hQstar Q hQ (fun h => hneW (by rw [h])) heZ
      · rcases mem_image.1 hI with ⟨Q', hQ', rfl⟩
        exact disjoint_left.1 (pSQ_props hnorm hP hrP hSstarR hQ').2.2 heZ heE0
    have hAvoid_card : Avoid.card = (pF4 F P r).card + ((pQ0 F U P r).card - 1) + (pQhit F U P r Sstar).card := by
      have hd1 := hDisj_4_0.mono_right (erase_subset (W0 Qstar) W0s)
      have hd2 := disjoint_union_left.2 ⟨hDisj_4_I, hDisj_0_I.mono_left (erase_subset (W0 Qstar) W0s)⟩
      rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, hW4s_card,
        card_erase_of_mem (mem_image.2 ⟨Qstar, hQstar, rfl⟩), hW0s_card, hImgs_card]
    have htot : ((pIncomp F P).filter (eQ Qstar ∈ ·)).card + Avoid.card ≤ (pIncomp F P).card := by
      rw [← card_union_of_disjoint hDisj_e]
      exact card_le_card (union_subset (filter_subset _ _) hAvoid_sub)
    have hQ0pos : 1 ≤ (pQ0 F U P r).card := card_pos.2 ⟨Qstar, hQstar⟩
    omega
  -- Case B: `pQ0` is empty.
  · have hQ0_empty : pQ0 F U P r = ∅ := not_nonempty_iff_eq_empty.1 hQ0ne
    have hQ0_card : (pQ0 F U P r).card = 0 := by simp [hQ0_empty]
    by_cases hF4ne : (pF4 F P r).Nonempty
    · let E := (pQ1 F U P r).image (pEdge F P r)
      have hE_card : E.card = (pQ1 F U P r).card := card_image_of_injOn (pEdge_injOn hnorm hP hrP)
      have hE_sub : ∀ e ∈ E, e ⊆ pF4 F P r := by
        intro e he; rcases mem_image.1 he with ⟨Q, _, rfl⟩; exact filter_subset _ _
      have hE_ge2 : ∀ e ∈ E, 2 ≤ e.card := by
        intro e he; rcases mem_image.1 he with ⟨Q, hQ1, rfl⟩; exact q1_edge_ge_two hnorm hP hrP hQ1
      have hE_lin : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1 := by
        intro e₁ he₁ e₂ he₂ hne
        rcases mem_image.1 he₁ with ⟨Q₁, hQ₁, rfl⟩
        rcases mem_image.1 he₂ with ⟨Q₂, hQ₂, rfl⟩
        exact q1_linear hnorm (mem_filter.1 hQ₁).1 (mem_filter.1 hQ₂).1 (fun h => hne (by rw [h]))
      obtain ⟨X0, hX0, hd_sq⟩ := linear_hypergraph_min_deg_sq (pF4 F P r) E hF4ne hE_sub hE_ge2 hE_lin
      let d : ℕ := (E.filter (X0 ∈ ·)).card
      refine ⟨(d : ℤ), Nat.cast_nonneg d, ?_, ?_⟩
      · have hE_le_C : E.card ≤ (pContainers F P).card := by omega
        exact_mod_cast (hd_sq.trans (Nat.mul_le_mul_left 2 hE_le_C))
      · have hyU := hnorm.subset X0 (mem_filter.1 (mem_filter.1 hX0).1).1 (mem_sdiff.1 (hyX X0 hX0)).1
        have hsp := pointOccurs_split_outside (F := F) (P := P) (mem_sdiff.1 (hyX X0 hX0)).2
        have hyt := hfreq (yX X0) hyU
        have hsubC : (pContainers F P).filter (yX X0 ∈ ·) ⊆ insert X0 ((pQ1 F U P r).filter (fun Q => X0 ⊆ Q)) := by
          intro Q hQ
          have hQC := (mem_filter.1 hQ).1
          have hyQ := (mem_filter.1 hQ).2
          have hQF := (mem_filter.1 hQC).1
          have hPQ := (mem_filter.1 hQC).2
          have hyP := (mem_sdiff.1 (hyX X0 hX0)).2
          have hneP : Q ≠ P := fun h => hyP (h ▸ hyQ)
          have hgt : 3 < r Q := hrP ▸ hnorm.mono hP hQF (Finset.ssubset_iff_subset_ne.2 ⟨hPQ, Ne.symm hneP⟩)
          have hle := hnorm.top Q hQF
          have h45 : r Q = 4 ∨ r Q = 5 := by omega
          rcases h45 with hr4 | hr5
          · apply mem_insert.2; left
            by_contra hneX
            exact disjoint_left.1 (rank4_blocks_disjoint hnorm hP hrP hX0 (mem_filter.2 ⟨hQC, hr4⟩) (Ne.symm hneX))
              (hyX X0 hX0) (mem_sdiff.2 ⟨hyQ, hyP⟩)
          · apply mem_insert.2; right
            have hQ5 : Q ∈ pF5 F P r := mem_filter.2 ⟨hQC, hr5⟩
            have hQ1 : Q ∈ pQ1 F U P r := mem_filter.2 ⟨hQ5, fun hneE0 => by
              have hm : Q ∈ pQ0 F U P r := mem_filter.2 ⟨hQ5, hneE0⟩
              rw [hQ0_empty] at hm; exact notMem_empty Q hm⟩
            exact mem_filter.2 ⟨hQ1, rank5_meets_rank4_contains hnorm hP hrP hX0 hQ5 hyQ (hyX X0 hX0)⟩
        have hdeg_eq : ((pQ1 F U P r).filter (fun Q => X0 ⊆ Q)).card = d := by
          have himg : E.filter (X0 ∈ ·) = ((pQ1 F U P r).filter (fun Q => X0 ⊆ Q)).image (pEdge F P r) := by
            ext e
            simp only [mem_filter, mem_image, E, pEdge]
            constructor
            · rintro ⟨⟨Q, hQ1, rfl⟩, hXe⟩; exact ⟨Q, ⟨hQ1, (mem_filter.1 hXe).2⟩, rfl⟩
            · rintro ⟨Q, ⟨hQ1, hXQ⟩, rfl⟩; exact ⟨⟨Q, hQ1, rfl⟩, mem_filter.2 ⟨hX0, hXQ⟩⟩
          change ((pQ1 F U P r).filter (fun Q => X0 ⊆ Q)).card = (E.filter (X0 ∈ ·)).card
          rw [himg, card_image_of_injOn (fun Q₁ h₁ Q₂ h₂ =>
            pEdge_injOn hnorm hP hrP (mem_filter.1 h₁).1 (mem_filter.1 h₂).1)]
        have hC_occ_le : ((pContainers F P).filter (yX X0 ∈ ·)).card ≤ 1 + d := by
          have hc1 := card_le_card hsubC
          have hc2 := card_insert_le X0 ((pQ1 F U P r).filter (fun Q => X0 ⊆ Q))
          omega
        let QhitNo := (pQhit F U P r Sstar).filter (fun Q => ¬ X0 ⊆ Q)
        let ImgsNo := QhitNo.image (fun Q => Sstar ∩ Q)
        have hImgsNo_sub : ImgsNo ⊆ Imgs := image_subset_image (filter_subset _ _)
        have hImgsNo_card : ImgsNo.card = QhitNo.card :=
          card_image_of_injOn ((pSQ_injOn hnorm hP hrP hSstarR).mono (filter_subset _ _))
        have hQhitNo_ge : (pQhit F U P r Sstar).card - d ≤ QhitNo.card := by
          have hpartQ := filter_partition (pQhit F U P r Sstar) (fun Q => X0 ⊆ Q)
          have hhit_le : ((pQhit F U P r Sstar).filter (fun Q => X0 ⊆ Q)).card ≤ d := by
            rw [← hdeg_eq]
            exact card_le_card (filter_subset_filter _ (filter_subset _ _))
          dsimp only [QhitNo]
          omega
        let Avoid := (W4s.erase (W4 X0)) ∪ ImgsNo
        have hAvoid_sub : Avoid ⊆ pIncomp F P :=
          union_subset ((erase_subset _ _).trans hW4s_sub) (hImgsNo_sub.trans hImgs_sub)
        have hDisj_y : Disjoint ((pIncomp F P).filter (yX X0 ∈ ·)) Avoid := by
          rw [disjoint_left]; intro Z hZy hZA
          have hyZ := (mem_filter.1 hZy).2
          rcases mem_union.1 hZA with h4 | hI
          · rcases mem_erase.1 h4 with ⟨hneW, h4m⟩
            rcases mem_image.1 h4m with ⟨Y, hY, rfl⟩
            exact hW4_miss X0 hX0 Y hY (fun h => hneW (by rw [h])) hyZ
          · rcases mem_image.1 hI with ⟨Q, hQno, rfl⟩
            have hQ1 := (mem_filter.1 (mem_filter.1 hQno).1).1
            exact (mem_filter.1 hQno).2
              (rank5_meets_rank4_contains hnorm hP hrP hX0 (mem_filter.1 hQ1).1 (mem_inter.1 hyZ).2 (hyX X0 hX0))
        have hAvoid_card : Avoid.card = ((pF4 F P r).card - 1) + ImgsNo.card := by
          have hd := (hDisj_4_I.mono_left (erase_subset (W4 X0) W4s)).mono_right hImgsNo_sub
          rw [card_union_of_disjoint hd, card_erase_of_mem (mem_image.2 ⟨X0, hX0, rfl⟩), hW4s_card]
        have htot : ((pIncomp F P).filter (yX X0 ∈ ·)).card + Avoid.card ≤ (pIncomp F P).card := by
          rw [← card_union_of_disjoint hDisj_y]
          exact card_le_card (union_subset (filter_subset _ _) hAvoid_sub)
        have hF4pos : 1 ≤ (pF4 F P r).card := card_pos.2 hF4ne
        omega
    · have hF4_empty : pF4 F P r = ∅ := not_nonempty_iff_eq_empty.1 hF4ne
      have hF4_card : (pF4 F P r).card = 0 := by simp [hF4_empty]
      have hQ1_empty : pQ1 F U P r = ∅ := by
        refine eq_empty_iff_forall_notMem.2 fun Q hQ1 => ?_
        have hge := q1_edge_ge_two hnorm hP hrP hQ1
        have hsub : pEdge F P r Q ⊆ ∅ := hF4_empty ▸ filter_subset _ _
        have h0 : (pEdge F P r Q).card = 0 := card_eq_zero.2 (subset_empty.1 hsub)
        omega
      have hM0 : (pQhit F U P r Sstar).card = 0 := by
        have : pQhit F U P r Sstar = ∅ := by
          refine eq_empty_iff_forall_notMem.2 fun Q hQ => ?_
          have h1 := (mem_filter.1 hQ).1
          rw [hQ1_empty] at h1
          exact notMem_empty Q h1
        simp [this]
      refine ⟨0, le_refl 0, by positivity, ?_⟩
      omega

/-- Step 2 of `frankl-plane-cap-64m.md`: for every rank-3 plane `P ∈ F` with
`ℓ = (F.filter (· ⊂ P)).card ≥ 3`, there exist integers `x, M, d` satisfying the
exact block-hypergraph double-count inequalities. -/
theorem rank_three_double_count
    {F : Finset (Finset α)} {U P : Finset α} {r : Finset α → ℕ}
    (hnorm : Normalized F U r) {t : ℕ} (hFcard : F.card = 2 * t)
    (hP : P ∈ F) (hrP : r P = 3) (hℓ : 3 ≤ (F.filter (· ⊂ P)).card) :
    let g : ℤ := occurs F P
    let ℓ : ℤ := (F.filter (· ⊂ P)).card
    let u : ℤ := g + ℓ
    let r₀ : ℤ := 2 * (t : ℤ) - u
    ∃ x M d : ℤ,
      0 ≤ x ∧ x + 1 ≤ g ∧ 0 ≤ M ∧ 0 ≤ d ∧ d ^ 2 ≤ 2 * g ∧
      M ≤ (t : ℤ) - u - x + 2 + 2 * d ∧
      (g - 1 - x) * (u - 2 * x) ≤ M * (r₀ + 1 - M) := by
  dsimp only
  have hu_le : (pContainers F P).card + (pProperSub F P).card ≤ t := by
    simpa [pContainers_card_eq_occurs, pProperSub_card_eq] using
      rank_three_u_le_t hnorm hFcard hP hrP (by omega)
  have hpart : (pContainers F P).card + (pProperSub F P).card + (pIncomp F P).card = 2 * t := by
    have := pPartition_card F P; omega
  have hsplit : (pContainers F P).card = 1 + (pF4 F P r).card + (pF5 F P r).card :=
    pContainers_rank_split hnorm hP hrP
  have hF5_split : (pQ0 F U P r).card + (pQ1 F U P r).card = (pF5 F P r).card :=
    filter_partition (pF5 F P r) (fun Q => (Q ∩ pE0 F U P r).Nonempty)
  have hR_ne : (pIncomp F P).Nonempty := card_pos.1 (by
    have hℓ' : 3 ≤ (pProperSub F P).card := hℓ
    omega)
  obtain ⟨Sstar, hSstarR, hSstar_max⟩ := exists_max_image (pIncomp F P) (fun S => (pQhit F U P r S).card) hR_ne
  obtain ⟨hM_le_R, hsum_le⟩ := p_sum_m_le hnorm hP hrP hSstarR hSstar_max
  have hsum_ge := p_sum_m_ge hnorm hFcard hP hrP
  obtain ⟨d, hd0, hd_sq, hM_le⟩ := p_M_upper_bound hnorm hFcard hP hrP hℓ hSstarR
  refine ⟨((pF4 F P r).card : ℤ) + ((pQ0 F U P r).card : ℤ), ((pQhit F U P r Sstar).card : ℤ), d,
    by positivity, by rw [← pContainers_card_eq_occurs]; omega, by positivity, hd0,
    by rw [← pContainers_card_eq_occurs]; exact hd_sq,
    by rw [← pContainers_card_eq_occurs, ← pProperSub_card_eq]; exact hM_le, ?_⟩
  rw [← pContainers_card_eq_occurs, ← pProperSub_card_eq]
  have hQ1_eq : ((pQ1 F U P r).card : ℤ) =
      ((pContainers F P).card : ℤ) - 1 - (((pF4 F P r).card : ℤ) + ((pQ0 F U P r).card : ℤ)) := by omega
  have hsum_le_z : (∑ S ∈ pIncomp F P, (pQhit F U P r S).card : ℤ) ≤
      ((pQhit F U P r Sstar).card : ℤ) *
        (2 * (t : ℤ) - (((pContainers F P).card : ℤ) + ((pProperSub F P).card : ℤ)) + 1 -
          ((pQhit F U P r Sstar).card : ℤ)) := by
    have hcast : (∑ S ∈ pIncomp F P, (pQhit F U P r S).card : ℤ) ≤
        ((pQhit F U P r Sstar).card : ℤ) * (((pIncomp F P).card + 1 - (pQhit F U P r Sstar).card : ℕ) : ℤ) := by
      exact_mod_cast hsum_le
    have hsub_cast : (((pIncomp F P).card + 1 - (pQhit F U P r Sstar).card : ℕ) : ℤ) =
        2 * (t : ℤ) - (((pContainers F P).card : ℤ) + ((pProperSub F P).card : ℤ)) + 1 -
          ((pQhit F U P r Sstar).card : ℤ) := by omega
    rwa [hsub_cast] at hcast
  rw [hQ1_eq] at hsum_ge
  exact hsum_ge.trans hsum_le_z

/-! ## Step 3: Scalar deduction of strong plane occupancy caps (`0.70t`, `0.691t`, `0.69t`) -/

/-- Pure real-algebraic deduction for Step 3 of `frankl-plane-cap-64m.md`. -/
private theorem plane_cap_scalar_core
    {g ℓ tr xr Mr dr γ ε : ℝ}
    (ht_pos : 0 < tr) (hℓ3 : 3 ≤ ℓ) (hu_le : g + ℓ ≤ tr)
    (hx0 : 0 ≤ xr) (hM0 : 0 ≤ Mr) (hd0 : 0 ≤ dr) (hd_sq : dr ^ 2 ≤ 2 * g)
    (hM_le : Mr ≤ tr - (g + ℓ) - xr + 2 + 2 * dr)
    (hdc : (g - 1 - xr) * (g + ℓ - 2 * xr) ≤ Mr * (2 * tr - (g + ℓ) + 1 - Mr))
    (hε : 2 + 2 * Real.sqrt (2 * tr) ≤ ε)
    (hγ_pos : 0 < γ) (hε_small : 2 * ε < γ * tr)
    (hbr1 : 1 + ε / tr < (3 / 2 : ℝ) * γ)
    (hbr2 : 1 + (3 / 2 : ℝ) * (ε / tr) + 1 / tr < γ + (2 / 3 : ℝ) * γ ^ 2) :
    g < γ * tr := by
  have hg_le_t : g ≤ tr := by linarith
  have hdr_le : dr ≤ Real.sqrt (2 * tr) := by
    have hsq : dr ^ 2 ≤ (Real.sqrt (2 * tr)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; linarith
    nlinarith only [hd0, Real.sqrt_nonneg (2 * tr), hsq]
  have hM_le_M0 : Mr ≤ tr - (g + ℓ) - xr + ε := by linarith
  by_contra hge
  push Not at hge
  by_cases h2x : g + ℓ ≤ 2 * xr
  · have h1 : (3 / 2 : ℝ) * (g + ℓ) ≤ tr + ε := by linarith
    have h2 : (3 / 2 : ℝ) * (γ * tr) ≤ (3 / 2 : ℝ) * (g + ℓ) := by linarith
    have h3 : tr + ε < (3 / 2 : ℝ) * (γ * tr) := by
      have hmul := mul_lt_mul_of_pos_right hbr1 ht_pos
      have hdiv : ε / tr * tr = ε := div_mul_cancel₀ ε (ne_of_gt ht_pos)
      linarith
    linarith
  · push Not at h2x
    set M0 : ℝ := tr - (g + ℓ) - xr + ε
    have hM0_nn : 0 ≤ M0 := le_trans hM0 hM_le_M0
    have hM0_lt_half : 2 * M0 < 2 * tr - (g + ℓ) + 1 := by
      dsimp [M0]; linarith
    have hquad_mono : Mr * (2 * tr - (g + ℓ) + 1 - Mr) ≤ M0 * (2 * tr - (g + ℓ) + 1 - M0) := by
      have hdiff : M0 * (2 * tr - (g + ℓ) + 1 - M0) - Mr * (2 * tr - (g + ℓ) + 1 - Mr) =
          (M0 - Mr) * (2 * tr - (g + ℓ) + 1 - M0 - Mr) := by ring
      have hpos2 : 0 ≤ 2 * tr - (g + ℓ) + 1 - M0 - Mr := by linarith
      nlinarith only [hdiff, hM_le_M0, hpos2]
    have h1_le_eps : (1 : ℝ) ≤ ε := by linarith [Real.sqrt_nonneg (2 * tr)]
    have hstep1 : (g - 1 - xr) * (g + ℓ - 2 * xr) ≤ M0 * (tr + xr) := by
      have heq : 2 * tr - (g + ℓ) + 1 - M0 = tr + xr + 1 - ε := by dsimp [M0]; ring
      have hle2 : M0 * (tr + xr + 1 - ε) ≤ M0 * (tr + xr) := by
        nlinarith only [hM0_nn, h1_le_eps]
      exact (hdc.trans hquad_mono).trans (heq ▸ hle2)
    have hquad_x : 2 * g * xr - 3 * xr ^ 2 ≤ g ^ 2 / 3 := by
      have hsq : 0 ≤ (g - 3 * xr) ^ 2 := sq_nonneg _
      linarith
    have hε_nn : 0 ≤ ε := by linarith
    have hxr_half : ε * xr ≤ (1 / 2 : ℝ) * ε * tr := by nlinarith only [hε_nn, h2x, hu_le]
    have hident :
        (2 / 3 : ℝ) * g ^ 2 + (tr + ℓ) * g - (tr * (tr - ℓ) + ((3 / 2 : ℝ) * ε + 1) * tr) =
        ((g - 1 - xr) * (g + ℓ - 2 * xr) - M0 * (tr + xr))
        + ((2 * g * xr - 3 * xr ^ 2) - g ^ 2 / 3)
        + (ε * xr - (1 / 2 : ℝ) * ε * tr)
        + ((g + ℓ) - tr) - 2 * xr := by
      dsimp [M0]; ring
    have hstep2 : (2 / 3 : ℝ) * g ^ 2 + (tr + ℓ) * g ≤ tr * (tr - ℓ) + ((3 / 2 : ℝ) * ε + 1) * tr := by
      linarith only [hident, hstep1, hquad_x, hxr_half, hu_le, hx0]
    have hdrop_ell : (2 / 3 : ℝ) * g ^ 2 + tr * g ≤ tr ^ 2 + ((3 / 2 : ℝ) * ε + 1) * tr := by
      have hg_nn : 0 ≤ g := by nlinarith only [hge, hγ_pos, ht_pos]
      have hgl : 0 ≤ ℓ * g := by nlinarith only [hℓ3, hg_nn]
      have htl : 0 ≤ ℓ * tr := by nlinarith only [hℓ3, ht_pos]
      linarith only [hstep2, hgl, htl]
    have hge_lhs : (γ + (2 / 3 : ℝ) * γ ^ 2) * tr ^ 2 ≤ (2 / 3 : ℝ) * g ^ 2 + tr * g := by
      have hg_pos : 0 ≤ g + γ * tr := by nlinarith only [hge, hγ_pos, ht_pos]
      nlinarith only [hge, ht_pos, hg_pos]
    have hbr2_scaled : tr ^ 2 + ((3 / 2 : ℝ) * ε + 1) * tr < (γ + (2 / 3 : ℝ) * γ ^ 2) * tr ^ 2 := by
      have hmul := mul_lt_mul_of_pos_right hbr2 (show (0 : ℝ) < tr ^ 2 by positivity)
      have ht_ne : tr ≠ 0 := ne_of_gt ht_pos
      have he1 : (ε / tr) * tr ^ 2 = ε * tr := by field_simp
      have he2 : (1 / tr) * tr ^ 2 = tr := by field_simp
      linarith only [hmul, he1, he2]
    linarith only [hdrop_ell, hge_lhs, hbr2_scaled]

/-- General scalar deduction of Step 3 of `frankl-plane-cap-64m.md`: given any slack upper
bound `ε` with `2 + 2 * √(2t) ≤ ε` and ratio `γ` satisfying the two threshold inequalities,
every rank-3 plane `P` with `ℓ ≥ 3` satisfies `occurs F P < γ * t`. -/
theorem rank_three_occupancy_cap_of_thresholds
    {F : Finset (Finset α)} {U P : Finset α} {r : Finset α → ℕ}
    (hnorm : Normalized F U r) {t : ℕ} (hFcard : F.card = 2 * t)
    (hP : P ∈ F) (hrP : r P = 3) (hℓ : 3 ≤ (F.filter (· ⊂ P)).card)
    {γ ε : ℝ} (ht_pos : (0 : ℝ) < t)
    (hε : 2 + 2 * Real.sqrt (2 * (t : ℝ)) ≤ ε)
    (hγ_pos : 0 < γ) (hε_small : 2 * ε < γ * (t : ℝ))
    (hbr1 : 1 + ε / (t : ℝ) < (3 / 2 : ℝ) * γ)
    (hbr2 : 1 + (3 / 2 : ℝ) * (ε / (t : ℝ)) + 1 / (t : ℝ) < γ + (2 / 3 : ℝ) * γ ^ 2) :
    (occurs F P : ℝ) < γ * (t : ℝ) := by
  have hu_le_nat : occurs F P + (F.filter (· ⊂ P)).card ≤ t :=
    rank_three_u_le_t hnorm hFcard hP hrP (by omega)
  obtain ⟨x, M, d, hx0, _, hM0, hd0, hd_sq, hM_le, hdc⟩ :=
    rank_three_double_count hnorm hFcard hP hrP hℓ
  have hℓ_r : (3 : ℝ) ≤ ((F.filter (· ⊂ P)).card : ℝ) := by exact_mod_cast hℓ
  have hu_r : (occurs F P : ℝ) + ((F.filter (· ⊂ P)).card : ℝ) ≤ (t : ℝ) := by
    exact_mod_cast hu_le_nat
  have hx0_r : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx0
  have hM0_r : (0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM0
  have hd0_r : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd0
  have hd_sq_r : (d : ℝ) ^ 2 ≤ 2 * (occurs F P : ℝ) := by exact_mod_cast hd_sq
  have hM_le_r : (M : ℝ) ≤ (t : ℝ) - ((occurs F P : ℝ) + ((F.filter (· ⊂ P)).card : ℝ)) -
      (x : ℝ) + 2 + 2 * (d : ℝ) := by exact_mod_cast hM_le
  have hdc_r : ((occurs F P : ℝ) - 1 - (x : ℝ)) *
      ((occurs F P : ℝ) + ((F.filter (· ⊂ P)).card : ℝ) - 2 * (x : ℝ)) ≤
      (M : ℝ) * (2 * (t : ℝ) - ((occurs F P : ℝ) + ((F.filter (· ⊂ P)).card : ℝ)) + 1 - (M : ℝ)) := by
    exact_mod_cast hdc
  exact plane_cap_scalar_core ht_pos hℓ_r hu_r hx0_r hM0_r hd0_r hd_sq_r hM_le_r hdc_r
    hε hγ_pos hε_small hbr1 hbr2

/-- Helper: `2 + 2 * √(2t) ≤ c * t` holds for all `t ≥ t₀` once `2 * t₀ ≤ s^2` and
`2 + 2 * s ≤ c * t₀`. -/
private theorem sqrt_slack_bound {t t₀ : ℕ} {s c : ℝ}
    (ht : t₀ ≤ t) (ht₀ : (0 : ℝ) < t₀) (hs : 0 ≤ s)
    (hsq : 2 * (t₀ : ℝ) ≤ s ^ 2) (hlin : 2 + 2 * s ≤ c * (t₀ : ℝ)) :
    2 + 2 * Real.sqrt (2 * (t : ℝ)) ≤ c * (t : ℝ) := by
  have ht_r : (t₀ : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le ht₀ ht_r
  have h1 : 2 / (t : ℝ) ≤ 2 / (t₀ : ℝ) := div_le_div_of_nonneg_left (by norm_num) ht₀ ht_r
  have h2 : Real.sqrt (2 * (t : ℝ)) / (t : ℝ) ≤ s / (t₀ : ℝ) := by
    rw [div_le_div_iff₀ ht_pos ht₀]
    have hlhs_nn : 0 ≤ Real.sqrt (2 * (t : ℝ)) * (t₀ : ℝ) := by positivity
    have hrhs_nn : 0 ≤ s * (t : ℝ) := by positivity
    have hsq_ineq : (Real.sqrt (2 * (t : ℝ)) * (t₀ : ℝ)) ^ 2 ≤ (s * (t : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hm1 : 2 * (t : ℝ) * (t₀ : ℝ) ^ 2 ≤ 2 * (t₀ : ℝ) * (t : ℝ) ^ 2 := by
        have hprod : 0 ≤ 2 * (t : ℝ) * (t₀ : ℝ) := by positivity
        have hdiff : 2 * (t₀ : ℝ) * (t : ℝ) ^ 2 - 2 * (t : ℝ) * (t₀ : ℝ) ^ 2 =
            (2 * (t : ℝ) * (t₀ : ℝ)) * ((t : ℝ) - (t₀ : ℝ)) := by ring
        nlinarith only [hdiff, hprod, ht_r]
      have hm2 : 2 * (t₀ : ℝ) * (t : ℝ) ^ 2 ≤ s ^ 2 * (t : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      linarith only [hm1, hm2]
    nlinarith only [hlhs_nn, hrhs_nn, hsq_ineq]
  have hsum : 2 / (t : ℝ) + 2 * (Real.sqrt (2 * (t : ℝ)) / (t : ℝ)) ≤ c := by
    have hlin_div : (2 + 2 * s) / (t₀ : ℝ) ≤ c := (div_le_iff₀ ht₀).2 hlin
    linarith [show (2 + 2 * s) / (t₀ : ℝ) = 2 / (t₀ : ℝ) + 2 * (s / (t₀ : ℝ)) by ring]
  have hmul := mul_le_mul_of_nonneg_right hsum (le_of_lt ht_pos)
  have ht_ne : (t : ℝ) ≠ 0 := ne_of_gt ht_pos
  have hsimp : (2 / (t : ℝ) + 2 * (Real.sqrt (2 * (t : ℝ)) / (t : ℝ))) * (t : ℝ) =
      2 + 2 * Real.sqrt (2 * (t : ℝ)) := by field_simp
  linarith

/-- Rank-three plane occupancy cap `< 0.70 t` for all `t ≥ 45,999` (`n ≥ 23,000`, `t ≥ 2n - 1`). -/
theorem rank_three_occupancy_cap_70
    {F : Finset (Finset α)} {U P : Finset α} {r : Finset α → ℕ}
    (hnorm : Normalized F U r) {t : ℕ} (hFcard : F.card = 2 * t) (ht : 45999 ≤ t)
    (hP : P ∈ F) (hrP : r P = 3) (hℓ : 3 ≤ (F.filter (· ⊂ P)).card) :
    (occurs F P : ℝ) < (70 / 100 : ℝ) * (t : ℝ) := by
  have ht_r : (45999 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  have hε := sqrt_slack_bound ht (by norm_num : (0 : ℝ) < (45999 : ℕ))
    (by norm_num : (0 : ℝ) ≤ 304) (by norm_num)
    (by norm_num : 2 + 2 * (304 : ℝ) ≤ (133 / 10000) * (45999 : ℕ))
  refine rank_three_occupancy_cap_of_thresholds hnorm hFcard hP hrP hℓ ht_pos hε (by norm_num)
    (by nlinarith) ?_ ?_
  · have hdiv : ((133 / 10000 : ℝ) * (t : ℝ)) / (t : ℝ) = 133 / 10000 :=
      mul_div_cancel_right₀ _ (ne_of_gt ht_pos)
    rw [hdiv]; norm_num
  · have hdiv : ((133 / 10000 : ℝ) * (t : ℝ)) / (t : ℝ) = 133 / 10000 :=
      mul_div_cancel_right₀ _ (ne_of_gt ht_pos)
    have hinv : (1 : ℝ) / (t : ℝ) ≤ 1 / 45999 :=
      one_div_le_one_div_of_le (by norm_num) ht_r
    rw [hdiv]; linarith

/-- Rank-three plane occupancy cap `< 0.691 t` for all `t ≥ 276,000` (`n ≥ 23,000`, `t ≥ 12n`). -/
theorem rank_three_occupancy_cap_691
    {F : Finset (Finset α)} {U P : Finset α} {r : Finset α → ℕ}
    (hnorm : Normalized F U r) {t : ℕ} (hFcard : F.card = 2 * t) (ht : 276000 ≤ t)
    (hP : P ∈ F) (hrP : r P = 3) (hℓ : 3 ≤ (F.filter (· ⊂ P)).card) :
    (occurs F P : ℝ) < (691 / 1000 : ℝ) * (t : ℝ) := by
  have ht_r : (276000 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  have hε := sqrt_slack_bound ht (by norm_num : (0 : ℝ) < (276000 : ℕ))
    (by norm_num : (0 : ℝ) ≤ 743) (by norm_num)
    (by norm_num : 2 + 2 * (743 : ℝ) ≤ (54 / 10000) * (276000 : ℕ))
  refine rank_three_occupancy_cap_of_thresholds hnorm hFcard hP hrP hℓ ht_pos hε (by norm_num)
    (by nlinarith) ?_ ?_
  · have hdiv : ((54 / 10000 : ℝ) * (t : ℝ)) / (t : ℝ) = 54 / 10000 :=
      mul_div_cancel_right₀ _ (ne_of_gt ht_pos)
    rw [hdiv]; norm_num
  · have hdiv : ((54 / 10000 : ℝ) * (t : ℝ)) / (t : ℝ) = 54 / 10000 :=
      mul_div_cancel_right₀ _ (ne_of_gt ht_pos)
    have hinv : (1 : ℝ) / (t : ℝ) ≤ 1 / 276000 :=
      one_div_le_one_div_of_le (by norm_num) ht_r
    rw [hdiv]; linarith

/-- Rank-three plane occupancy cap `< 0.69 t` for all `t ≥ 365,700` (`n ≥ 23,000`, `t ≥ 15.9n`). -/
theorem rank_three_occupancy_cap_69
    {F : Finset (Finset α)} {U P : Finset α} {r : Finset α → ℕ}
    (hnorm : Normalized F U r) {t : ℕ} (hFcard : F.card = 2 * t) (ht : 365700 ≤ t)
    (hP : P ∈ F) (hrP : r P = 3) (hℓ : 3 ≤ (F.filter (· ⊂ P)).card) :
    (occurs F P : ℝ) < (69 / 100 : ℝ) * (t : ℝ) := by
  have ht_r : (365700 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  have hε := sqrt_slack_bound ht (by norm_num : (0 : ℝ) < (365700 : ℕ))
    (by norm_num : (0 : ℝ) ≤ 856) (by norm_num)
    (by norm_num : 2 + 2 * (856 : ℝ) ≤ (47 / 10000) * (365700 : ℕ))
  refine rank_three_occupancy_cap_of_thresholds hnorm hFcard hP hrP hℓ ht_pos hε (by norm_num)
    (by nlinarith) ?_ ?_
  · have hdiv : ((47 / 10000 : ℝ) * (t : ℝ)) / (t : ℝ) = 47 / 10000 :=
      mul_div_cancel_right₀ _ (ne_of_gt ht_pos)
    rw [hdiv]; norm_num
  · have hdiv : ((47 / 10000 : ℝ) * (t : ℝ)) / (t : ℝ) = 47 / 10000 :=
      mul_div_cancel_right₀ _ (ne_of_gt ht_pos)
    have hinv : (1 : ℝ) / (t : ℝ) ≤ 1 / 365700 :=
      one_div_le_one_div_of_le (by norm_num) ht_r
    rw [hdiv]; linarith

/-- Direct `FranklHeightSix.IsMinimum 6 F` corollary (discharging `3 ≤ ℓ(P)` automatically
via `chainRank_le_properSubsets_card` and `45999 ≤ t` via PR #138's `2n + 5 ≤ t` whenever
`22997 ≤ n`, hence in particular for `23000 ≤ n`). -/
theorem isMinimum_rank_three_occupancy_cap_70
    {F : Finset (Finset ℕ)} (hF : FranklHeightSix.IsMinimum 6 F)
    (hn : 22997 ≤ (FranklHeightSix.ground F).card)
    {P : Finset ℕ} (hP : P ∈ complementFamily F)
    (hrP : chainRank (complementFamily F) P = 3) :
    (occurs (complementFamily F) P : ℝ) < (70 / 100 : ℝ) * ((F.card / 2 : ℕ) : ℝ) := by
  obtain ⟨hnorm, hGcard, ht_ge, _, _⟩ := isMinimum_complement_params hF
  have hℓ : 3 ≤ ((complementFamily F).filter (· ⊂ P)).card := by
    have := chainRank_le_properSubsets_card (F := complementFamily F) (A := P)
    omega
  exact rank_three_occupancy_cap_70 hnorm hGcard (by omega) hP hrP hℓ

/-- Direct `FranklHeightSix.IsMinimum 6 F` corollary at `t ≥ 276,000`: `< 0.691 t`. -/
theorem isMinimum_rank_three_occupancy_cap_691
    {F : Finset (Finset ℕ)} (hF : FranklHeightSix.IsMinimum 6 F)
    (ht : 276000 ≤ F.card / 2)
    {P : Finset ℕ} (hP : P ∈ complementFamily F)
    (hrP : chainRank (complementFamily F) P = 3) :
    (occurs (complementFamily F) P : ℝ) < (691 / 1000 : ℝ) * ((F.card / 2 : ℕ) : ℝ) := by
  obtain ⟨hnorm, hGcard, _, _, _⟩ := isMinimum_complement_params hF
  have hℓ : 3 ≤ ((complementFamily F).filter (· ⊂ P)).card := by
    have := chainRank_le_properSubsets_card (F := complementFamily F) (A := P)
    omega
  exact rank_three_occupancy_cap_691 hnorm hGcard ht hP hrP hℓ

/-- Direct `FranklHeightSix.IsMinimum 6 F` corollary at `t ≥ 365,700`: `< 0.69 t`. -/
theorem isMinimum_rank_three_occupancy_cap_69
    {F : Finset (Finset ℕ)} (hF : FranklHeightSix.IsMinimum 6 F)
    (ht : 365700 ≤ F.card / 2)
    {P : Finset ℕ} (hP : P ∈ complementFamily F)
    (hrP : chainRank (complementFamily F) P = 3) :
    (occurs (complementFamily F) P : ℝ) < (69 / 100 : ℝ) * ((F.card / 2 : ℕ) : ℝ) := by
  obtain ⟨hnorm, hGcard, _, _, _⟩ := isMinimum_complement_params hF
  have hℓ : 3 ≤ ((complementFamily F).filter (· ⊂ P)).card := by
    have := chainRank_le_properSubsets_card (F := complementFamily F) (A := P)
    omega
  exact rank_three_occupancy_cap_69 hnorm hGcard ht hP hrP hℓ

end PlaneOccupancyCap

end FranklHeightSixRestrictions
