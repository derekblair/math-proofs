import MathProofs.DyadicRank.MomentJoint
import MathProofs.DyadicRank.MomentDensityHub

/-! Look for an outgoing row containing every other vertex.
Counting distinct targets makes the test insensitive to repetitions. -/
noncomputable section
namespace DyadicRank.MomentJoint
open Finset
open MomentDensity (degree)
open Route (Input)
variable {n : ℕ} {N : Input n} {u : Fin n}

def Universal (N : Input n) (u : Fin n) := ∀ x, x ≠ u → x ∈ N u

def findHub (N : Input n) :=
  (List.finRange n).find? fun x => decide (degree N x = n-1)

theorem full_iff (hn : ∀ x, x ∉ N x) (u : Fin n) : degree N u = n-1 ↔ Universal N u := by
  have hs : (N u).toFinset ⊆ univ.erase u := by
    intro x hx
    have he : x ≠ u := by
      intro h
      subst x
      exact hn u (List.mem_toFinset.mp hx)
    exact mem_erase.mpr ⟨he,mem_univ _⟩
  have ht : (univ.erase u).card = n-1 := by
    rw [card_erase_of_mem (mem_univ u),card_univ,Fintype.card_fin]
  constructor
  · intro h x hx
    have he := eq_of_subset_of_card_le hs (ht.trans h.symm).le
    rw [← List.mem_toFinset,he]
    exact mem_erase.mpr ⟨hx,mem_univ _⟩
  · intro h
    have hh : univ.erase u ⊆ (N u).toFinset :=
      fun x hx => List.mem_toFinset.mpr (h x (mem_erase.mp hx).1)
    rw [degree,Subset.antisymm hs hh,ht]

theorem found (hn : ∀ x, x ∉ N x) (h : findHub N = some u) : Universal N u := by
  unfold findHub at h
  have hs := List.find?_some h
  exact (full_iff hn u).mp (of_decide_eq_true hs)

theorem missing (hn : ∀ x, x ∉ N x) : findHub N = none ↔ ∀ u, ¬ Universal N u := by
  rw [findHub,List.find?_eq_none]
  simp only [List.mem_finRange,true_implies,decide_eq_true_eq,full_iff hn]

theorem unique_hub (hn : ∀ x, x ∉ N x) (hu : Universal N u)
    (he : ∀ x, Universal N x → x = u) : findHub N = some u := by
  cases h : findHub N with
  | none => exact ((missing hn).mp h u hu).elim
  | some x => exact congrArg some (he x (found hn h))

theorem joined (hn : ∀ x, x ∉ N x) (h : findHub N = some u) : MomentDensity.Joined N :=
  MomentDensity.hub u (fun x hx => Or.inl (found hn h x hx))

end DyadicRank.MomentJoint
