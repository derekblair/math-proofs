import MathProofs.HasseJump.CountingClass
import MathProofs.HasseJump.AnchorDivisibility

/-! # Nonadaptive counting reductions using one residue per prime

The retained transcript includes every question. Each reply is smaller
than its unary input prime, so even the ordinary code size is bounded.
-/

namespace HasseJump.AnchorOrder
open HasseTreedepth Param

noncomputable def residue (q : PrimeQuery) := countFour q.val.2 % q.val.1

noncomputable def returned (q : PrimeQuery) := (q,residue q)

abbrev Replies := List (PrimeQuery × ℕ)

theorem residue_lt (q : PrimeQuery) : residue q < q.val.1 :=
  Nat.mod_lt _ q.property.pos

theorem residue_zero (q : PrimeQuery) : residue q = 0 ↔ divFour.Yes q :=
  Nat.dvd_iff_mod_eq_zero.symm

theorem replies_size (qs : List PrimeQuery) :
    csize (qs.map returned) ≤ 2 * csize qs := by
  induction qs with
  | nil => exact Nat.le_succ _
  | cons q qs ih =>
    have lt := residue_lt q
    have size : csize q = q.val.1 + 1 + csize q.val.2 + 1 := rfl
    rw [List.map_cons,csize_cons,csize_cons,returned,csize_prod,csize_nat]
    omega

end HasseJump.AnchorOrder

namespace HasseJump.WeightedCNF
open HasseTreedepth Param AnchorOrder

structure ResiduePlan (M : CostModel) (P : Problem) where
  ask : P.base.I → List PrimeQuery
  read : P.base.I × Replies → ℕ
  correct : ∀ x, read (x,(ask x).map returned) = P.value x
  bound : ℕ → ℕ
  calls : ∀ x, (ask x).length ≤ bound (P.base.param x)
  deletions : ∀ x, ∀ q ∈ ask x, divFour.param q ≤ 2*((bound (P.base.param x))^2+1)
  cost : ∃ t u, M.Runs ask t ∧ M.Runs read u ∧
    FPTBound P.base fun x => t x + u (x,(ask x).map returned) + csize (ask x)

variable {P Q : Problem} {M : CostModel}

def ResiduePlan.precompose (g : ResiduePlan M Q) (r : Parsimonious M P Q) :
    ResiduePlan M P where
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
    obtain ⟨a,first⟩ := M.fst (α := P.base.I) (β := Replies)
    obtain ⟨b,last⟩ := M.snd (α := P.base.I) (β := Replies)
    have copy : FPTBound P.base (fun _ => a+b) :=
      ⟨fun _ => a+b,0,fun _ => by simp⟩
    have total := sum_time (sum_time (sum_time hs hs) copy) (pull_time r tu)
    obtain ⟨f,e,h⟩ := total
    refine ⟨_,_,M.comp make ask,M.comp (M.pair (M.comp first make) last) read,f,e,fun x => ?_⟩
    apply le_trans _ (h x)
    apply le_of_eq
    let y := r.reduction.map x
    change s x + t y + (a+s x+b+u (y,(g.ask y).map returned)) + csize (g.ask y) = _
    ac_rfl

theorem ResiduePlan.transcript_size (r : ResiduePlan M P) :
    FPTBound P.base fun x => csize ((r.ask x).map returned) := by
  obtain ⟨_,_,_,_,f,e,h⟩ := r.cost
  refine ⟨fun k => 2*f k,e,fun x => ?_⟩
  rw [Nat.mul_assoc]
  exact (replies_size _).trans (Nat.mul_le_mul_left _ ((Nat.le_add_left _ _).trans (h x)))

end HasseJump.WeightedCNF
