import JumpStarFormula
import MathProofs.HasseJump.PairProjectionCost

/-! # Nonadaptive queries to the ordinary extension counter

The caller keeps the tagged lift locally. The ordinary query deletes
one owner per anchor. Neither generating this batch nor reading back
the binary answers assumes an efficient counting algorithm.
-/

namespace JumpStar.Matrix
open HasseTreedepth Param HasseJump.PairProjection
open HasseJump.AnchorOrder (Batch fours)
open HasseJump.WeightedCNF (Problem SharpW1 JumpReduction cliques_hard source_width)

theorem jobs_half (x : Input) (q : Batch.Tagged) (m : q ∈ jobs x) :
    2 * stars.param (send q).2 = fours.param q.2 := by
  by_cases h : x.1 < 2
  · simp [jobs,h] at m
  · rw [jobs,if_neg h] at m
    exact request_half m

theorem sharp_stars (M : CostModel) (P : Problem) (hP : SharpW1 M P) :
    ∃ r : JumpReduction M P, r.StarCost ∧
      ∀ x, (r.envelopes x).length ≤ r.bound (P.base.param x) ∧
        ∀ e ∈ r.envelopes x, stars.param e.2 ≤ (r.bound (P.base.param x))^2+1 ∧
          stars.size e.2 = fours.size e.1.2 / 2 := by
  obtain ⟨f⟩ := cliques_hard hP
  let g := f.trans (flipInput M)
  let r := (oracle M).precompose g
  have paired : r.Doubled := fun x q m => jobs_half (g.reduction.map x) q m
  exact ⟨r,r.star_cost (r.word_cost (source_width hP)),r.star_parameters paired⟩

end JumpStar.Matrix

namespace JumpStar.Formula
open HasseJump.PairProjection
open HasseJump.WeightedCNF (Input)

theorem star_parameters {w : ℕ} (x : Input w) :
    let r := x.val.1 + 1 + (2*x.val.1+1)^w
    ((ask x).map send).length = r ∧ ∀ e ∈ (ask x).map send, stars.param e.2 = r^2+1 := by
  obtain ⟨len,param⟩ := parameters x
  refine ⟨by rw [List.length_map,len],?_⟩
  intro e m
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
  have eq := (Matrix.jobs_half (source x) q hq).trans (param q hq)
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) eq

end JumpStar.Formula
