import BridgeOrbit
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Semiconj.Basic

namespace OrderTwoFullSlits
open OrderTwoRecover OrderTwoSlit OrderTwoReachableSquare

variable {F : Type} (A : Rev F)

def asPerm : Equiv.Perm F :=
  ⟨A.run,A.rev,A.left,A.right⟩

def phase (x : F) (k : ℤ) : F := (asPerm A ^ k) x

theorem phase_zero (x : F) : phase A x 0=x := by simp [phase]

theorem phase_add (x : F) (i j : ℤ) : phase A x (i+j)=phase A (phase A x j) i := by
  rw [phase,zpow_add]
  rfl

theorem phase_one (x : F) : phase A x 1=A.run x := by simp [phase,asPerm]

theorem phase_neg_one (x : F) : phase A x (-1)=A.rev x := by simp [phase,asPerm]

theorem phase_step (x : F) (i : ℤ) : A.run (phase A x i)=phase A x (i+1) := by
  rw [add_comm i 1,phase_add,phase_one]

theorem phase_step_rev (x : F) (i : ℤ) : A.rev (phase A x i)=phase A x (i-1) := by
  rw [sub_eq_add_neg,add_comm i _,phase_add,phase_neg_one]

theorem phase_shift_eq (x : F) (k i j : ℤ) (h : phase A x i=phase A x j) :
    phase A x (k+i)=phase A x (k+j) := by
  simp only [phase_add,h]

theorem phase_of_orbit {x y : F} (h : railOrbit A x y) : ∃ k : ℤ, y=phase A x k := by
  induction h with
  | base => exact ⟨0,(phase_zero A x).symm⟩
  | forward z _ ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k+1,(congrArg A.run hk).trans (phase_step A x k)⟩
  | backward z _ ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k-1,((A.left z).symm.trans (congrArg A.rev hk)).trans (phase_step_rev A x k)⟩

theorem phase_commuting_translation (V : Rev F) (x : F) (c : ℤ)
    (hV : V.run x=phase A x c) (h : ∀ y,V.run (A.run y)=A.run (V.run y)) (k : ℤ) :
    V.run (phase A x k)=phase A x (k+c) := by
  have hs : SemiconjBy (asPerm V) (asPerm A) (asPerm A) := by
    apply Equiv.ext
    exact h
  have eq := congrArg (fun p : Equiv.Perm F => p x) ((hs.zpow_right k).eq)
  calc
    _ = phase A (V.run x) k := eq
    _ = _ := by rw [hV,phase_add]

theorem phase_anti_reflection (V : Rev F) (x : F) (c : ℤ)
    (hV : V.run x=phase A x c) (h : ∀ y,V.run (A.run y)=A.rev (V.run y)) (k : ℤ) :
    V.run (phase A x k)=phase A x (c-k) := by
  have hs : SemiconjBy (asPerm V) (asPerm A) ((asPerm A)⁻¹) := by
    apply Equiv.ext
    exact h
  have eq := congrArg (fun p : Equiv.Perm F => p x) ((hs.zpow_right k).eq)
  change V.run (phase A x k)=((asPerm A)⁻¹ ^ k) (V.run x) at eq
  rw [inv_zpow,← zpow_neg] at eq
  change V.run (phase A x k)=phase A (V.run x) (-k) at eq
  rw [hV,← phase_add,add_comm,← sub_eq_add_neg] at eq
  exact eq

#print axioms phase_commuting_translation
#print axioms phase_anti_reflection
end OrderTwoFullSlits
