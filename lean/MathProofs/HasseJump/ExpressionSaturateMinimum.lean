import MathProofs.HasseJump.ExpressionSaturateTrial
import MathProofs.HasseJump.ExpressionCutBounds

/-! # Finding the minimum palette from the order

Run the same trial for each guess until the first success. A final
pass supplies an expression, with a factor bound on its length.
-/

namespace HasseJump.Clique.Search.Saturated
open HasseTreedepth Param Slots.Syntax
open Frontier.Transfer.Traversal (seek seek_spec)
open Profiles (target width original_spec)

variable (d : Bool) (p : Poset)

def wins (k : ℕ) := decide (0 < (Numeric.trial d p.code k).length)

def winner := seek (wins d p) (p.code.N+1) 0

def synthesize : Source :=
  let k := winner d p
  (k,p.code.N,(Numeric.trial d p.code k).getD 0 [])

theorem reflects : Coded.Reflects d p.code (target d p) := by
  cases d with
  | true => exact Coded.reflects_true p.code
  | false => exact Coded.reflects_false p.code

theorem wins_iff (k : ℕ) : wins d p k = true ↔ width d p ≤ k := by
  rw [← (original_spec d p).2.1 k,
    ← exact_iff (Cuts.no_loop d p) (Cuts.reverse d p),wins,Numeric.trial_eq (reflects d p)]
  cases find d (target d p) k <;> rfl

theorem winner_eq : winner d p = width d p := by
  have top := (original_spec d p).1
  obtain ⟨le,ok⟩ := seek_spec (wins d p) (p.code.N+1) 0 (width d p) (Nat.zero_le _)
    (by rwa [zero_add]) ((wins_iff d p _).mpr le_rfl)
  exact Nat.le_antisymm le ((wins_iff d p _).mp ok)

theorem spec :
    ∃ t : Term (Fin p.code.N) (Fin (width d p)), t.Presents d (target d p) ∧
      synthesize d p = source t ∧ (named t).length ≤ limit p.code.N (width d p) ∧
      ∀ u : Term (Fin p.code.N) (Fin (width d p)), u.Presents d (target d p) →
        t.nodes ≤ u.nodes * Saturated.charge (width d p) := by
  obtain ⟨v,hv,_⟩ := (original_spec d p).2.2
  obtain ⟨t,e,_⟩ := attain (Cuts.no_loop d p) (Cuts.reverse d p) hv
  obtain ⟨h,len⟩ := found e
  refine ⟨t,h,?_,len,?_⟩
  · simp only [synthesize,winner_eq,Numeric.trial_eq (reflects d p),e] <;> rfl
  · intro u hu
    obtain ⟨a,eq,le⟩ := attain (Cuts.no_loop d p) (Cuts.reverse d p) hu
    exact Option.some.inj (eq.symm.trans e) ▸ le

end HasseJump.Clique.Search.Saturated
