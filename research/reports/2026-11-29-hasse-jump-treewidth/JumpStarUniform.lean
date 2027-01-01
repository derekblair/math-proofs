import JumpStarFormula
import MathProofs.HasseJump.PairProjectionPlain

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
  · rw [jobs,ite_eq_right h] at m
    exact request_half m

theorem sharp_stars (M : CostModel) (P : Problem) (hP : SharpW1 M P) :
    ∃ r : JumpReduction M P, r.Doubled ∧ r.StarCost ∧
      ∀ x, (r.envelopes x).length ≤ r.bound (P.base.param x) ∧
        ∀ e ∈ r.envelopes x, stars.param e.2 ≤ (r.bound (P.base.param x))^2+1 ∧
          stars.size e.2 = fours.size e.1.2 / 2 := by
  obtain ⟨f⟩ := cliques_hard hP
  let g := f.trans (flipInput M)
  let r := (oracle M).precompose g
  have paired : r.Doubled := fun x q m => jobs_half (g.reduction.map x) q m
  exact ⟨r,paired,r.star_cost (r.word_cost (source_width hP)),r.star_parameters paired⟩

/-- Both lists crossing the oracle boundary are untagged. -/
theorem sharp_plain (M : CostModel) (P : Problem) (hP : SharpW1 M P) :
    ∃ (b : ℕ → ℕ) (ask : P.base.I → List Uniform) (read : P.base.I × Words → List ℕ)
      (t : P.base.I → ℕ) (u : P.base.I × Words → ℕ),
      (∀ x, (ask x).length ≤ b (P.base.param x) ∧
        ∀ q ∈ ask x, stars.param q ≤ (b (P.base.param x))^2+1) ∧
      (∀ x, read (x,replies (ask x)) = HasseJump.CountingEncode.word (P.value x)) ∧
      M.Runs ask t ∧ M.Runs read u ∧
      FPTBound P.base fun x => t x + u (x,replies (ask x)) +
        csize (ask x) + csize (replies (ask x)) + csize (HasseJump.CountingEncode.word (P.value x)) := by
  obtain ⟨r,doubled,cost,_⟩ := sharp_stars M P hP
  obtain ⟨read,t,u,correct,make,decode,lim⟩ := r.plain_cost cost
  exact ⟨r.bound,r.ordinary,read,t,u,r.ordinary_parameters doubled,correct,make,decode,lim⟩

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

theorem ordinary_parameters {w : ℕ} (x : Input w) :
    let r := x.val.1 + 1 + (2*x.val.1+1)^w
    (questions ((ask x).map send)).length = r ∧
      ∀ q ∈ questions ((ask x).map send), stars.param q = r^2+1 := by
  obtain ⟨len,params⟩ := star_parameters x
  refine ⟨?_,fun q m => ?_⟩
  · rw [questions,List.length_map]
    exact len
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp m
    exact params e he

end JumpStar.Formula
