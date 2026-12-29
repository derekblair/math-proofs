import MathProofs.HasseJump.ExpressionExteriorTails
import MathProofs.HasseJump.ExpressionExteriorAll

/-! # Certifying a component before listing its subsets

A failed two-colour screen gives a lower bound of three. A single
interval trial can then certify the unrestricted minimum. Its failure
is never used as evidence against the unrestricted palette.
-/

namespace HasseJump.Clique.Search.LocalSupports
open HasseTreedepth Param Slots.Syntax
open Profiles (width target quotient)
open Exterior (natural wins trial)

variable (d : Bool) (p : Poset)

def ready := Woods.ready d p || wins d p (natural p) 3

def quick : Source :=
  bif Woods.ready d p then Woods.choose d p
  else (3,p.code.N,(trial d p (natural p) 3).getD 0 [])

def PresentsAt (s : Source) (k : ℕ) :=
  ∃ t : Term (Fin p.code.N) (Fin k), t.Presents d (target d p) ∧ s = source t

theorem quick_spec (ok : ready d p = true) : PresentsAt d p (quick d p) (width d p) := by
  cases h : Woods.ready d p with
  | true =>
    rw [quick,h,Bool.cond_true]
    exact Woods.minimum d p h
  | false =>
    have failed : Two.test 4 0 p = false := by
      rw [Saturated.Local.ready_eq] at h
      cases e : Two.test 4 0 p
      · rfl
      · rw [e,Bool.true_or] at h
        contradiction
    rw [ready,h,Bool.false_or,Exterior.wins_iff] at ok
    have eq := Nat.le_antisymm ok.lower (Two.lower 4 0 d p le_rfl failed)
    obtain ⟨t,pres,_,e,_⟩ := Exterior.shortest d p ok
    rw [quick,h,Bool.cond_false,eq,e]
    exact ⟨t,pres,rfl⟩

theorem tail_ready (j : ℕ) : ready d (Saturated.Pentagon.tail j) = true :=
  Bool.or_eq_true_iff.mpr (.inr ((Exterior.wins_iff _ _ _ _).mpr (Exterior.tails d j)))

def empty : Poset := ⟨PosetCode.empty,PosetCode.isPoset_empty⟩

def request := bif ready d p then empty else quotient p

theorem request_size : (request d p).code.N ≤ (Saturated.Local.request d p).code.N := by
  rw [request,ready,Saturated.Local.request]
  cases Woods.ready d p
  · cases wins d p (natural p) 3
    · exact le_rfl
    · exact Nat.zero_le _
  · exact le_rfl

theorem request_width : width d (request d p) ≤ width d p := by
  rw [request]
  cases ready d p
  · exact (Profiles.width_eq d p).le
  · exact (Profiles.original_spec d empty).1.trans (Parts.width_pos p d)

variable {M : CostModel}

theorem pts_three : PTS M fun q : Poset => trial d q (natural q) 3 :=
  Exterior.pts_trial d PTS.ident Exterior.pts_natural (PTS.const 3) (PolyIn.const (Exterior.volume 3))

theorem pts_ready : PTS M (ready d) :=
  (Woods.pts_ready d).or' (PTS.lt' (PTS.const 0) (PTS.length' (pts_three d)))

theorem pts_quick : PTS M (quick d) :=
  PTS.cond' (Woods.pts_ready d) (Woods.pts_choose d)
    ((PTS.const 3).pair ((pts_posetCode.comp pts_N).pair
      (PTS.getD' (pts_three d) (PTS.const 0) [])))

theorem pts_request : PTS M (request d) :=
  PTS.cond' (pts_ready d) (PTS.const empty) Profiles.pts_quotient

end HasseJump.Clique.Search.LocalSupports
