import MathProofs.HasseJump.ExpressionCutMinimum
import MathProofs.HasseJump.ExpressionParts

/-! # Bracketing the ordinary minimum from the two subset searches -/

namespace HasseJump.Clique.Search.Cuts
open HasseTreedepth Param Finset
open Profiles (target width original_spec)
open Slots.Syntax (named encode_length)

variable (d : Bool) (p : Poset)

instance targetDecidable : DecidableRel (target d p) := by
  intro x y
  unfold target
  cases d
  · exact inferInstanceAs (Decidable (Covers p.code.rel x y ∨ Covers p.code.rel y x))
  · exact inferInstanceAs (Decidable (Covers p.code.rel x y))

theorem no_loop (x) : ¬ target d p x x := by
  have : IsStrictOrder _ p.code.rel := p.isPoset
  have no : ¬ Covers p.code.rel x x := fun e => irrefl_of p.code.rel x e.1
  cases d
  · exact fun e => e.elim no no
  · exact no

theorem reverse (h : d = false) (x y) : target d p x y → target d p y x := by
  subst d
  exact Or.symm

def lower := max 1 (single (target d p))
def upper := paired (target d p)

theorem separated_iff (j : ℕ) :
    upper d p ≤ j ↔ Admissible d (target d p) j :=
  minimum_iff (no_loop d p) (reverse d p) j

theorem optimal :
    ∃ t : Term (Fin p.code.N) (Fin (upper d p)),
      t.Presents d (target d p) ∧ Separated t ∧
      (named t).length ≤ cost (upper d p) p.code.N := by
  obtain ⟨t,h,s,len⟩ := witness (no_loop d p) (reverse d p)
  rw [Fintype.card_fin] at len
  exact ⟨t,h,s,(encode_length Fin.val Fin.val t).le.trans len⟩

theorem interval :
    lower d p ≤ width d p ∧ width d p ≤ upper d p ∧ upper d p ≤ 2 * lower d p := by
  obtain ⟨t,h,_⟩ := (original_spec d p).2.2
  obtain ⟨u,pres,_⟩ := optimal d p
  refine ⟨max_le (positive t) ((single_spec _ _).mpr (necessary h)),
    ((original_spec d p).2.1 _).mp ⟨u,pres⟩,(paired_le _).trans ?_⟩
  unfold lower
  omega

/-- Rejecting the lower budget certifies failure. Passing the upper
budget certifies success. Only intermediate palettes require the
unrestricted recognition algorithm. -/
def accepts (j : ℕ) :=
  bif decide (j < lower d p) then false else
  bif decide (upper d p ≤ j) then true else (search d (target d p) j).isSome

theorem accepts_iff (j : ℕ) : accepts d p j = true ↔ Admits d (target d p) j := by
  obtain ⟨lo,hi,_⟩ := interval d p
  by_cases a : j < lower d p
  · rw [accepts,decide_eq_true a,Bool.cond_true,(original_spec d p).2.1]
    exact iff_of_false (by decide) (by omega)
  rw [accepts,decide_eq_false a,Bool.cond_false]
  by_cases z : upper d p ≤ j
  · rw [decide_eq_true z,Bool.cond_true,(original_spec d p).2.1]
    exact iff_of_true rfl (hi.trans z)
  rw [decide_eq_false z,Bool.cond_false]
  cases e : search d (target d p) j with
  | none => exact iff_of_false (by simp) (search_none.mp e)
  | some t => exact iff_of_true rfl ⟨t,(found e).1⟩

end HasseJump.Clique.Search.Cuts
