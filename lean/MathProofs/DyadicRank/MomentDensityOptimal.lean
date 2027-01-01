import MathProofs.DyadicRank.MomentDensityBound

/-! At a fixed threshold the computed first side is largest.
This optimality is for the residual, not for the sum of the bids. -/
noncomputable section
namespace DyadicRank.MomentDensity
open Finset
open MomentIsland (part Closed)
open MomentLink (name)
open Route (Input)
open Sieve.Pinned (Rows)
open Sparse (host)
variable {n p d : ℕ} {N : Input n}

theorem representative (N : Input n) (x : Fin n) : name N (name N x) = name N x := by
  let u := fun y => decide (name N y = name N x)
  have hc : Closed N u := by
    intro a b h
    unfold u
    rw [MomentLink.edge N a b h]
  have ht := MomentLink.respects hc x
  have hx : u x = true := decide_eq_true (show name N x = name N x from rfl)
  exact of_decide_eq_true (ht.trans hx)

theorem eligible (N : Input n) (d : ℕ) : Eligible N d (side N d) := by
  refine ⟨closed N d,fun i hi => ?_⟩
  by_cases he : ∃ x, name N x = i
  · obtain ⟨x,rfl⟩ := he
    unfold side at hi
    rw [representative] at hi
    exact le_of_not_gt (fun h => Bool.false_ne_true (hi.symm.trans (decide_eq_true h)))
  · have hz : (univ.filter fun x => name N x = i) = ∅ := by
      ext x
      exact iff_of_false (fun h => he ⟨x,(mem_filter.mp h).2⟩) (notMem_empty x)
    simp only [tickets,MomentScatter.total,hz,sum_empty,Nat.zero_le]

theorem optimal_rank (o : Order (Fin n)) (N : Input n) (d l : ℕ) :
    bounded (host (part N (side N d) true)) l (depth o) o.vertices ↔
      ∃ g, Eligible N d g ∧ bounded (host (part N g true)) l (depth o) o.vertices :=
  ⟨fun h => ⟨side N d,eligible N d,h⟩,fun ⟨_,hg,h⟩ => MomentPeel.residual_rank (contains hg) h⟩

theorem optimal_score (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (d l : ℕ) :
    MomentScout.score o (part N (side N d) true) M w ≤ l ↔
      ∃ g, Eligible N d g ∧ MomentScout.score o (part N g true) M w ≤ l :=
  ⟨fun h => ⟨side N d,eligible N d,h⟩,fun ⟨_,hg,h⟩ => (residual_score o M w hg).trans h⟩

theorem residual_mono (o : Order (Fin n)) (M : ℕ) (w : Rows n p) {c : ℕ} (h : c ≤ d) :
    MomentFive.units o (part N (side N d) true) M w ≤
      MomentFive.units o (part N (side N c) true) M w :=
  MomentPeel.residual_units o M w (closed N d) (decreasing h)

end DyadicRank.MomentDensity
