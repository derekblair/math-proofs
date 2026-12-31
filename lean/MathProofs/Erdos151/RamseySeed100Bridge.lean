import MathProofs.Erdos151.RamseySeed100
import MathProofs.Erdos151.RamseyPackFifteen
import MathProofs.Erdos151.RamseyRank99

/-! Fix all nine input families of the 19/40 stage. The new slope-two
cover supplies the 14/23 family directly. No assumption on its original
slope-eight search is needed. -/
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Last.Seed100
open Slots99

def inputs : ℕ × ℕ → Family
  | (3,25) => [tight15]
  | (3,26) => group15_26
  | (3,27) => family15_27
  | (4,20) => [tight14]
  | (4,21) => family14_21
  | (4,22) => family14_22
  | (4,23) => family14_23
  | (5,15) => family13_15
  | (5,16) => family13_16
  | _ => []

variable {V : Type} [Fintype V]

theorem known_inputs {z : ℕ × ℕ} (m : z ∈ Window94.middle) :
    Known V 5 (19-(z.1+1)) z.2 (inputs z) := by
  simp only [Window94.middle,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact known15
  · exact known15_26
  · exact covered15_27
  · exact known14
  · exact covered14_21
  · exact covered14_22
  · exact covered14_23
  · exact covered13_15
  exact covered13_16

def Images (gs : Family) : Prop :=
  ∀ z ∈ Window94.middle, ∀ g ∈ inputs z, ∀ xs ∈ completions g 5 z.1 (40-(z.2+z.1)),
    (∀ i ∈ slots g xs, Rank99.rank 5 40 z.1 z.2 (degree g xs i) (total g xs i)) →
      Image (· ∈ gs) g 19 xs

theorem of_images {gs : Family} (cert : Images gs) : Known V 6 19 40 gs := by
  apply Rank99.middle_known
  intro z m
  exact ⟨inputs z,known_inputs m,cert z m⟩

end Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Last.Seed100
