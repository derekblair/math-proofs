import MathProofs.HasseJump.ExpressionCoreGridBase
import MathProofs.HasseJump.ExpressionBandTape
import Mathlib.Data.Nat.ModEq
import Mathlib.Logic.Equiv.Fin.Basic

/-! # A linear palette bound for the grid with an attached path

Start at the free end of the path, reach the corner and then read the
square row by row. All cover edges have span at most the side length
(or one for the path alone). The interval sweep therefore needs only
one more live colour and a colour for retired vertices.
-/

namespace HasseJump.Clique.Search.Cores.Traces.Grid
open HasseTreedepth Param Slots.Syntax
open Profiles (target width)

variable {m n : ℕ} {p : Poset}

/-- The numbering used by a sweep need not be the numbering of the input. -/
theorem width_of_positions {b : ℕ} (r : Fin p.code.N → ℕ) (inj : Function.Injective r)
    (span : ∀ x y, target false p x y → r x ≤ r y + b) (d : Bool) :
    width d p ≤ b + 2 := by
  let A : Intervals (Fin p.code.N) (Fin (b+1)) := {
    lo := r
    hi := fun x => r x + b
    key := fun x => ⟨r x % (b+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
    nonempty := fun _ => Nat.le_add_right _ _
    separate := by
      intro x y xy yx eq
      have h : r x ≡ r y [MOD b+1] := congrArg Fin.val eq
      exact inj (h.eq_of_abs_lt (by rw [abs_lt]; omega)) }
  have meet : A.Supports (Covers p.code.rel) := by
    intro x y h
    exact ⟨span x y (.inl h),span y x (.inr h)⟩
  obtain ⟨_,_,pres,_⟩ := Sweep.emit_spec A (Covers p.code.rel) meet (Cuts.no_loop true p)
    (List.finRange p.code.N) (List.nodup_finRange _) (by simp)
  have dir := Compiler.number_presents (Band.ink_injective b) pres
  apply ((Profiles.original_spec d p).2.1 _).mp
  cases d
  · exact ⟨_,Flat.forget dir⟩
  · exact ⟨_,dir⟩

def position : ((Fin m × Fin m) ⊕ Fin n) → ℕ
  | .inl x => n + (finProdFinEquiv x).val
  | .inr i => n - (i.val+1)

theorem position_injective : Function.Injective (position (m := m) (n := n)) := by
  rintro (x | i) (y | j) eq <;> simp only [position] at eq
  · exact congrArg Sum.inl (finProdFinEquiv.injective (Fin.ext (Nat.add_left_cancel eq)))
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

theorem position_span (x y : (Fin m × Fin m) ⊕ Fin n) (h : Tail x y) :
    position x ≤ position y + max 1 m := by
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      change n + (a.2.val + m*a.1.val) ≤ n + (b.2.val + m*b.1.val) + max 1 m
      rcases h with ⟨e,step⟩ | ⟨e,step⟩
      · rw [e]
        omega
      · rw [e]
        rcases step with l | r
        · rw [← l,Nat.mul_succ]
          omega
        · rw [← r,Nat.mul_succ]
          omega
    | inr j =>
      obtain ⟨u,v,w⟩ := h
      change n + (a.2.val + m*a.1.val) ≤ n - (j.val+1) + max 1 m
      rw [u,v,w,Nat.mul_zero]
      omega
  | inr i =>
    cases y with
    | inl b =>
      simp only [position]
      omega
    | inr j =>
      simp only [position]
      change i.val + 1 = j.val ∨ j.val + 1 = i.val at h
      omega

theorem linear_palette (f : ((Fin m × Fin m) ⊕ Fin n) ≃ Fin p.code.N)
    (adj : ∀ x y, target false p (f x) (f y) ↔ Tail x y) (d : Bool) :
    width d p ≤ max 1 m + 2 := by
  apply width_of_positions (position ∘ f.symm) (position_injective.comp f.symm.injective)
  intro x y e
  apply position_span
  apply (adj _ _).mp
  rwa [f.apply_symm_apply,f.apply_symm_apply]

theorem palette (f : ((Fin m × Fin m) ⊕ Fin n) ≃ Fin p.code.N)
    (adj : ∀ x y, target false p (f x) (f y) ↔ Tail x y) (d : Bool) :
    width d p ≤ m*m+3 := by
  refine (linear_palette f adj d).trans ?_
  cases m with
  | zero => decide
  | succ m =>
    rw [max_eq_right (Nat.succ_pos m)]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.succ_pos m)) (by decide)

end HasseJump.Clique.Search.Cores.Traces.Grid
