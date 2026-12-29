import MathProofs.DyadicRank.StoredPadHost
import MathProofs.DyadicRank.StoredBuildReduction

/-! Surviving roles use the old half. All vacant roles use the same
unit vector at the anchor. -/
noncomputable section
namespace DyadicRank.StoredPad
open Tape (Formula)
open Tape.Formula (value)
open StoredJet (Site restrictRow)
open Sieve.Pinned (allowed mem_allowed)
variable {n p : ℕ} {I R : Type} [CommRing R]

def extend (z : Fin n → Formula I) (x : Fin (n+n)) : Formula I :=
  Sum.elim z (fun _ => .lit 0) ((sides n).symm x)

def marker (a : Fin n) (x : Fin (n+n)) : Formula I :=
  if x = extra a then .lit 1 else .lit 0

def middle (a : Fin n) : (j : ℕ) → List (Fin n → Formula I) → Fin j → Fin (n+n) → Formula I
  | 0, _ => Fin.elim0
  | _+1, [] => fun _ => marker a
  | j+1, z::zs => Fin.cons (extend z) (middle a j zs)

def inputs (a : Fin n) (zs : List (Fin n → Formula (Site n p))) :
    Site (n+n) p → Formula (Site n p)
  | (.inl b,x) => extend (fun y => .leaf (.inl b,y)) x
  | (.inr i,x) => middle a p zs i x

theorem extend_old (z : Fin n → Formula I) (x : Fin n) : extend z (old x) = z x := by
  simp only [extend,old,Equiv.symm_apply_apply,Sum.elim_inl]

theorem extend_extra (z : Fin n → Formula I) (x : Fin n) : extend z (extra x) = .lit 0 := by
  simp only [extend,extra,Equiv.symm_apply_apply,Sum.elim_inr]

def weight (v : I → R) (s : Finset (Fin (n+n))) (z : Fin (n+n) → Formula I) :=
  ∑ t, restrictRow s (fun x => value v (z x)) t

theorem extend_sum (N : Route.Input n) (a x y : Fin n) (v : I → R) (z : Fin n → Formula I) :
    weight v (allowed (hostList N a) (old x) (old y)) (extend z) =
      ∑ t, restrictRow (allowed N x y) (fun u => value v (z u)) t := by
  rw [weight,sum_sides]
  simp only [restrictRow,extend_old,extend_extra,value,Int.cast_zero,ite_self,Finset.sum_const_zero,
    add_zero,mem_allowed,ne_eq,old_injective.eq_iff,old_old]

theorem marker_sum (N : Route.Input n) (a x y : Fin n) (v : I → R) :
    weight v (allowed (hostList N a) (old x) (old y)) (marker a) = 1 := by
  have ha : extra a ∈ allowed (hostList N a) (old x) (old y) :=
    (mem_allowed _ _ _ _).mpr ⟨(old_ne_extra x a).symm,(old_ne_extra y a).symm,
      (old_extra N a x a).mpr rfl,(extra_old N a a y).mpr rfl⟩
  unfold weight
  rw [Finset.sum_eq_single_of_mem (extra a) (Finset.mem_univ _)]
  · simp [restrictRow,ha,marker,value]
  · intro t _ ht
    simp [restrictRow,marker,ht,value]

end DyadicRank.StoredPad
