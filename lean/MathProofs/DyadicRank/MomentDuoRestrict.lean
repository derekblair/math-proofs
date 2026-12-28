import MathProofs.DyadicRank.MomentDuoRun
import MathProofs.DyadicRank.MomentTwinMinimum

/-! On a separated support, deleting rows of the other colour
also acts as a column restriction. Every old row and column
representative remains valid, even for an empty row or column. -/
noncomputable section
namespace DyadicRank.MomentDuo
open Finset
open MomentIsland (part Closed mem_part)
open MomentTwin (Maps canonical canonical_valid canonical_min)
open Route (Input)
open Sieve.Pinned (sources walks)
variable {n : ℕ} {N : Input n} {f : Fin n → Bool}

theorem target (hc : Closed N f) (b : Bool) (x y : Fin n) :
    y ∈ part N f b x ↔ y ∈ N x ∧ f y = b := by
  rw [mem_part]
  exact and_congr_right fun h => by rw [hc x y h]

theorem restrict_valid (hc : Closed N f) (b : Bool) {C : Maps n} (h : C.Valid N) :
    C.Valid (part N f b) := by
  constructor
  · intro x
    ext y
    simp only [List.mem_toFinset,target hc]
    rw [← List.mem_toFinset,h.1 x,List.mem_toFinset]
  · intro y
    ext x
    have he : y ∈ N x ↔ C.right y ∈ N x := by
      have hv (z : Fin n) : z ∈ N x ↔ x ∈ sources N z := by simp [sources]
      rw [hv y,h.2 y,← hv (C.right y)]
    simp only [sources,mem_filter,mem_part,he]

theorem rectangle (hc : Closed N f) (b : Bool) :
    (canonical (part N f b)).volume ≤ (canonical N).volume :=
  canonical_min (restrict_valid hc b (canonical_valid N))

theorem sources_le (N : Input n) (f : Fin n → Bool) (b : Bool) (a : Fin n) :
    sources (part N f b) a ⊆ sources N a := by
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,((mem_part N f b x a).mp (mem_filter.mp hx).2).1⟩

theorem targets_le (N : Input n) (f : Fin n → Bool) (b : Bool) (a : Fin n) :
    (part N f b a).toFinset ⊆ (N a).toFinset := by
  intro y hy
  exact List.mem_toFinset.mpr ((mem_part N f b a y).mp (List.mem_toFinset.mp hy)).1

theorem walks_le (N : Input n) (f : Fin n → Bool) (b : Bool) :
    walks (part N f b) ≤ walks N := by
  unfold walks
  exact sum_le_sum fun a _ => Nat.mul_le_mul (card_le_card (sources_le N f b a))
    (card_le_card (targets_le N f b a))

end DyadicRank.MomentDuo
