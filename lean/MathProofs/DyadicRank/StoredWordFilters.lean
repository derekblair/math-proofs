import MathProofs.DyadicRank.StoredWordInspection
import MathProofs.DyadicRank.StoredBuildVisitRounds
import Mathlib.Algebra.BigOperators.Ring.List

/-! Specialize the full-list inspection price at the routed host's
height, once per prime, irrespective of the number of collision leaves. -/
noncomputable section
namespace DyadicRank.StoredStream
open Radix
open StoredBuild (prepare inspections)
open Route (Input route)
variable {n : ℕ}

def filters (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n)) (N : Input n) (p : ℕ) :=
  let T := (route (clean N) (depth o) o.vertices).1
  (σ.run 2 (requests B)).1.attach.map fun a : {x // x ∈ (σ.run 2 (requests B)).1} =>
    letI : Fact a.val.Prime := ⟨certified σ 2 B StoredFast.odd_pos a.val a.property⟩
    inspection a.val N (prepare N).1 p (depth o) o.vertices T 0

theorem filters_eq (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n)) (N : Input n)
    (p : ℕ) :
    (filters σ B o N p).sum = (inspections σ B o N p).sum * (width n+1) := by
  unfold filters inspections
  rw [← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  let : Fact a.val.Prime := ⟨certified σ 2 B StoredFast.odd_pos a.val a.property⟩
  exact inspection_eq (q := a.val) N (prepare N).1 p (depth o) o.vertices
    (route (clean N) (depth o) o.vertices).1 0

end DyadicRank.StoredStream
