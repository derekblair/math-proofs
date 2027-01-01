import MathProofs.HasseJump.ExpressionSaturateTime
import MathProofs.HasseJump.ExpressionForestExact

/-! # Skipping certified components before saturated search

Replace the expensive input by the empty order on a certificate hit.
Otherwise use the quotient and restore every original leaf.
-/

namespace HasseJump.Clique.Search.Saturated.Local
open HasseTreedepth Param
open Slots.Syntax (Within source)
open Profiles (quotient width target)

variable (d : Bool) (p : Poset)

def request : Poset :=
  bif Woods.ready d p then ⟨PosetCode.empty,PosetCode.isPoset_empty⟩ else quotient p

def solve :=
  bif Woods.ready d p then Woods.choose d p else Profiles.inflate p (synthesize d (request d p))

theorem solve_spec :
    ∃ t : Term (Fin p.code.N) (Fin (width d p)), t.Presents d (target d p) ∧
      solve d p = source t := by
  cases h : Woods.ready d p with
  | true =>
    rw [solve,h,Bool.cond_true]
    exact Woods.minimum d p h
  | false =>
    have a := Saturated.spec d (quotient p)
    rw [Profiles.width_eq] at a
    obtain ⟨t,ok,e,_⟩ := a
    have lifted := (Profiles.clone_spec (Profiles.project p) d (Profiles.onto p) ok.1).1
    refine ⟨_,lifted.presents ok (Profiles.target_eq d p),?_⟩
    simp only [solve,h,Bool.cond_false,request,e,Profiles.inflate_eq]

def work := volume (request d p).code.N (width d (request d p))

theorem work_eq :
    work d p = bif Woods.ready d p then 1 else (width d p+1)^(quotient p).code.N := by
  cases h : Woods.ready d p with
  | true => simp only [work,request,h,Bool.cond_true,volume,PosetCode.empty,pow_zero]
  | false => simp only [work,request,h,Bool.cond_false,volume,Profiles.width_eq]

theorem work_le : work d p ≤ (width d p+1)^(quotient p).code.N := by
  rw [work_eq]
  cases Woods.ready d p with
  | true => exact Nat.pow_pos (Nat.succ_pos _)
  | false => exact le_rfl

theorem request_size : (request d p).code.N ≤ p.code.N := by
  rw [request]
  cases Woods.ready d p with
  | true => exact Nat.zero_le _
  | false => exact Profiles.size_le p

theorem pts_request {M : CostModel} : PTS M (request d) :=
  PTS.cond' (Woods.pts_ready d) (PTS.const (⟨PosetCode.empty,PosetCode.isPoset_empty⟩ : Poset))
    Profiles.pts_quotient

def cost := work d p + p.code.N

theorem solve_time (M : CostModel) : Within M (cost d) (solve d) := by
  have start : Within M (cost d) (fun x => x) :=
    Saturated.input_time M fun _ => Nat.le_add_left _ _
  have charge : PolyIn (fun q => Saturated.effort d (request d q)) (cost d) :=
    PolyIn.self.mono fun q => Nat.add_le_add_left (request_size d q) (work d q)
  have call := (start.post (pts_request d)).comp (Saturated.time M d) charge
  have combine : PTS M fun q : Poset × Slots.Syntax.Source =>
      bif Woods.ready d q.1 then Woods.choose d q.1 else Profiles.inflate q.1 q.2 :=
    PTS.cond' (PTS.fst.comp (Woods.pts_ready d)) (PTS.fst.comp (Woods.pts_choose d))
      Profiles.pts_inflate
  exact (start.pair call).post combine

end HasseJump.Clique.Search.Saturated.Local
