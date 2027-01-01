import MathProofs.HasseJump.BagSelectLists

/-! # Certify just the selected cuts by a weighted sum

Use a Boolean test for the selected family. The fast implementation
of the sum is separate. Here the reference still uses the wide search.
-/

namespace HasseJump.Frontier.Detour.Select
open Finset Patch

variable {n k b : ℕ} {G : Fin n → Fin n → Bool} {L : Finset (Area n)}
  {U S : Area n} {F : Source n} {f : Area n → Bool}

def nearBit (L : Finset (Area n)) (b : ℕ) (S : Area n) :=
  decide (S.card ≤ 3*b ∨ ∃ C ∈ L, (S \ C).card ≤ b)

theorem near_iff : nearBit L b S = true ↔ Near L b S := by
  simp only [nearBit,Near,decide_eq_true_eq]

def retained (G : Fin n → Fin n → Bool) (k : ℕ) (f : Area n → Bool) (U : Area n) :=
  (cuts G U k (n+1)).filter fun S => f S = true

def Counted (G : Fin n → Fin n → Bool) (k : ℕ) (F : Source n)
    (f : Area n → Bool) (U : Area n) :=
  (∀ S ∈ F U, Minimal G U S ∧ S.card ≤ k ∧ f S = true) ∧
  total G U (F U) = total G U (retained G k f U)

theorem Counted.supplies (check : Counted G k F f U) (sym : ∀ x y, G x y = G y x)
    {Q : Area n → Prop} (good : ∀ S, Q S → f S = true) : Supplies G k F Q U := by
  intro S m sz chosen
  by_contra missing
  have sub : insert S (F U) ⊆ retained G k f U := by
    refine insert_subset (mem_filter.mpr ⟨mem_cuts_wide sym m sz (by omega),good S chosen⟩) ?_
    intro T mt
    obtain ⟨t,small,keep⟩ := check.1 T mt
    exact mem_filter.mpr ⟨mem_cuts_wide sym t small (by omega),keep⟩
  have le : total G U (insert S (F U)) ≤ total G U (retained G k f U) :=
    sum_le_sum_of_subset sub
  rw [← check.2] at le
  unfold total at le
  rw [sum_insert missing] at le
  have pos := (weight_bounds m).1
  omega

theorem counted_iff (sym : ∀ x y, G x y = G y x) :
    Counted G k F f U ↔ F U = retained G k f U := by
  constructor
  · intro check
    apply Subset.antisymm
    · intro T mt
      obtain ⟨m,small,keep⟩ := check.1 T mt
      exact mem_filter.mpr ⟨mem_cuts_wide sym m small (by omega),keep⟩
    intro S ms
    obtain ⟨hit,keep⟩ := mem_filter.mp ms
    obtain ⟨m,sz⟩ := minimal_of_mem_cuts sym hit
    exact check.supplies sym (Q := fun T => f T = true) (fun _ h => h) S m sz keep
  intro eq
  refine ⟨?_,congrArg (total G U) eq⟩
  intro T mt
  rw [eq] at mt
  obtain ⟨hit,keep⟩ := mem_filter.mp mt
  obtain ⟨m,sz⟩ := minimal_of_mem_cuts sym hit
  exact ⟨m,sz,keep⟩

theorem Layout.counted (tree : Layout G b L univ) (sym : ∀ x y, G x y = G y x)
    (check : Counted G k F (nearBit L b) U) : Supplies G k F (Linked G) U :=
  check.supplies sym (fun _ good => near_iff.mpr (tree.near good))

end HasseJump.Frontier.Detour.Select
