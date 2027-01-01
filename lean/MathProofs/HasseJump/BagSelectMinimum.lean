import MathProofs.HasseJump.BagSelectExchange

/-! # A minimum separation at a bag failing the open-side test

Keep the old separator names in the bag as compulsory deletions. Use
all remaining bag names as terminals, divided by the offending cut.
Minimizing over both the cut and its guard can only reduce the number
of deletions beyond the compulsory ones. Terminals may be deleted.
-/

namespace HasseJump.Frontier.Detour.Select.Fatness
open Finset

variable {n : ℕ} {G : Fin n → Fin n → Bool} {W A B C D X : Area n}

/-- The competitor family allows every side and contains the initial guard. -/
theorem exists_forced_minimum (must : C ⊆ X) (seed : Separates G A B D X) :
    ∃ D' X', Minimum G A B C D' X' := by
  classical
  let pool := (univ : Area n).powerset.filter fun Z =>
    C ⊆ Z ∧ ∃ E, Separates G A B E Z
  have candidate (E Z : Area n) (sub : C ⊆ Z) (sep : Separates G A B E Z) : Z ∈ pool :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), sub, E, sep⟩
  obtain ⟨Z, hz, least⟩ := exists_min_image pool Finset.card ⟨X, candidate D X must seed⟩
  obtain ⟨_, sub, E, sep⟩ := mem_filter.mp hz
  exact ⟨E, Z, sub, sep, fun E' Z' sub' sep' => least Z' (candidate E' Z' sub' sep')⟩

/-- The two strict terminal inequalities and the profile gap hold together
for a single minimum separation, even for unequal terminal counts. -/
theorem minimum_of_not_openLinked (bad : ¬ OpenLinked G W) :
    ∃ C A B D X : Area n, Minimum G A B C D X ∧ C ⊆ W ∧
      A ⊆ W \ C ∧ B ⊆ W \ C ∧ Disjoint A B ∧
      (X \ C).card < A.card ∧ (X \ C).card < B.card ∧ C.card + 2*(X \ C).card < W.card := by
  unfold OpenLinked at bad
  push Not at bad
  obtain ⟨D₀, X₀, cover, left, right⟩ := bad
  let C := W ∩ X₀
  let A := (W ∩ D₀) \ X₀
  let B := (W \ D₀) \ X₀
  have common : C ⊆ W := inter_subset_left
  have must : C ⊆ X₀ := inter_subset_right
  have a : A ⊆ W \ C := by
    intro v hv
    obtain ⟨m, off⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨(mem_inter.mp m).1, fun h => off (must h)⟩
  have b : B ⊆ W \ C := by
    intro v hv
    obtain ⟨m, off⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp m).1, fun h => off (must h)⟩
  have apart : Disjoint A B := disjoint_left.mpr fun _ h k =>
    (mem_sdiff.mp (mem_sdiff.mp k).1).2 (mem_inter.mp (mem_sdiff.mp h).1).2
  have seed : Separates G A B D₀ X₀ := by
    refine ⟨cover, fun _ h => mem_union_left _ (mem_inter.mp (mem_sdiff.mp h).1).2, ?_⟩
    exact fun _ h => mem_union_left _ (mem_compl.mpr (mem_sdiff.mp (mem_sdiff.mp h).1).2)
  obtain ⟨D, X, best⟩ := exists_forced_minimum must seed
  have low := best.2.2 D₀ X₀ must seed
  have debit := card_sdiff_add_card_inter X₀ W
  rw [inter_comm X₀ W] at debit
  change (X₀ \ W).card + C.card = X₀.card at debit
  have extra : (X \ C).card ≤ (X₀ \ W).card := by
    rw [card_sdiff_of_subset best.1]
    omega
  have first : (X \ C).card < A.card := extra.trans_lt left
  have second : (X \ C).card < B.card := extra.trans_lt right
  refine ⟨C, A, B, D, X, best, common, a, b, apart, first, second, ?_⟩
  have total := card_le_card (union_subset a b)
  rw [card_union_of_disjoint apart, card_sdiff_of_subset common] at total
  omega

end HasseJump.Frontier.Detour.Select.Fatness
