import Lean

namespace M25ZeroPairTypes

def pal (v : Int) : Prop := v = 6 ∨ v = -2 ∨ v = -10 ∨ v = -18

theorem scalarKinds (c d s : Int) (hs : s = 1 ∨ s = -1)
    (h₁ : pal (s * (-3 * (c + d))))
    (h₂ : pal (s * (-3 * (c - d)))) :
    (c*c = 4 ∧ d*d = 0 ∧ s*c = -2) ∨
    (c*c = 4 ∧ d*d = 16 ∧ s*c = 2) ∨
    (c*c = 36 ∧ d*d = 0 ∧ s*c = 6) := by
  have h :
      (c = 2 ∧ d = 0 ∧ s = -1) ∨ (c = -2 ∧ d = 0 ∧ s = 1) ∨
      (c = 2 ∧ d = 4 ∧ s = 1) ∨ (c = 2 ∧ d = -4 ∧ s = 1) ∨
      (c = -2 ∧ d = 4 ∧ s = -1) ∨ (c = -2 ∧ d = -4 ∧ s = -1) ∨
      (c = 6 ∧ d = 0 ∧ s = 1) ∨ (c = -6 ∧ d = 0 ∧ s = -1) := by
    rcases hs with rfl | rfl <;> simp [pal] at h₁ h₂ ⊢ <;> omega
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide

inductive Kind where | basic | inactive | active

def c2 : Kind → Int | .basic => 4 | .inactive => 4 | .active => 36
def d2 : Kind → Int | .basic => 0 | .inactive => 16 | .active => 0
def cs : Kind → Int | .basic => -2 | .inactive => 2 | .active => 6
def activeCount : List Kind → Int
  | [] => 0
  | .active :: xs => 1 + activeCount xs
  | _ :: xs => activeCount xs
def inactiveCount : List Kind → Int
  | [] => 0
  | .inactive :: xs => 1 + inactiveCount xs
  | _ :: xs => inactiveCount xs

theorem sumKinds (xs : List Kind) :
    (xs.map c2).sum = 4 * (xs.length : Int) + 32 * activeCount xs ∧
    (xs.map d2).sum = 16 * inactiveCount xs ∧
    (xs.map cs).sum = -2 * (xs.length : Int) + 8 * activeCount xs +
      4 * inactiveCount xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rcases ih with ⟨ha,hb,hc⟩
    cases x <;> simp only [List.map_cons, List.sum_cons, List.length_cons,
      Int.natCast_add, Int.natCast_one, c2, d2, cs, activeCount, inactiveCount] <;> omega

#print axioms scalarKinds
#print axioms sumKinds

end M25ZeroPairTypes
