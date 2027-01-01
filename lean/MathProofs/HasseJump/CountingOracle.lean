import MathProofs.HasseJump.CountingClass
import MathProofs.HasseJump.AnchorTranscript

/-! # Nonadaptive reductions to the diameter-four counter

The oracle supplies only the counts. Each tag and its whole question
are retained by the caller. The time bound includes both runs and the
total size of the questions, evaluated on genuine answers.
-/

namespace HasseJump.WeightedCNF
open HasseTreedepth Param
open HasseJump.AnchorOrder (Batch fours)

structure JumpReduction (M : CostModel) (P : Problem) where
  ask : P.base.I → List Batch.Tagged
  read : P.base.I × Batch.Transcript → ℕ
  correct : ∀ x, read (x,(ask x).map Batch.answered) = P.value x
  bound : ℕ → ℕ
  calls : ∀ x, (ask x).length ≤ bound (P.base.param x)
  deletions : ∀ x, ∀ q ∈ ask x, fours.param q.2 ≤ 2*((bound (P.base.param x))^2+1)
  cost : ∃ t u, M.Runs ask t ∧ M.Runs read u ∧
    FPTBound P.base fun x => t x + u (x,(ask x).map Batch.answered) + csize (ask x)

variable {P Q : Problem} {M : CostModel}

/-- Recompute the image for recovery. Neither reading an arbitrary
source code for free nor caching the result between runs is needed. -/
def JumpReduction.precompose (g : JumpReduction M Q) (r : Parsimonious M P Q) :
    JumpReduction M P where
  ask x := g.ask (r.reduction.map x)
  read z := g.read (r.reduction.map z.1,z.2)
  correct x := (g.correct _).trans (r.exactCount x).symm
  bound k := Param.sup g.bound (r.reduction.paramBound k)
  calls x := (g.calls _).trans (le_sup _ (r.reduction.param_le x))
  deletions x q h := (g.deletions _ q h).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.pow_le_pow_left (le_sup _ (r.reduction.param_le x)) 2) _))
  cost := by
    obtain ⟨t,u,ask,read,tu⟩ := g.cost
    obtain ⟨s,make,hs⟩ := r.reduction.computable
    obtain ⟨a,first⟩ := M.fst (α := P.base.I) (β := Batch.Transcript)
    obtain ⟨b,last⟩ := M.snd (α := P.base.I) (β := Batch.Transcript)
    have copy : FPTBound P.base (fun _ => a+b) :=
      ⟨fun _ => a+b,0,fun _ => by simp⟩
    have total := sum_time (sum_time (sum_time hs hs) copy) (pull_time r tu)
    refine ⟨_,_,M.comp make ask,M.comp (M.pair (M.comp first make) last) read,?_⟩
    obtain ⟨f,e,h⟩ := total
    refine ⟨f,e,fun x => ?_⟩
    apply le_trans _ (h x)
    apply le_of_eq
    let y := r.reduction.map x
    change s x + t y + (a+s x+b+u (y,(g.ask y).map Batch.answered)) + csize (g.ask y) = _
    ac_rfl

end HasseJump.WeightedCNF
