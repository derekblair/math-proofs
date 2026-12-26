import Lean

namespace ThresholdDisagreements

inductive Bits : Nat → Type where
  | nil : Bits 0
  | cons : Bool → Bits n → Bits (n+1)

def ones : {n : Nat} → Bits n → Nat
  | _, .nil => 0
  | _, .cons false u => ones u
  | _, .cons true u => 1+ones u

def coeff : {n : Nat} → (Bits n → Int) → Bits n → Int
  | _, f, .nil => f .nil
  | _, f, .cons false u => coeff (fun v => f (.cons false v)) u
  | _, f, .cons true u => coeff (fun v => f (.cons true v)) u -
                         coeff (fun v => f (.cons false v)) u

def below : {n : Nat} → (Bits n → Int) → Bits n → Int
  | _, f, .nil => f .nil
  | _, f, .cons false u => below (fun v => f (.cons false v)) u
  | _, f, .cons true u => below (fun v => f (.cons false v)) u +
                         below (fun v => f (.cons true v)) u

def belowTrunc : {n : Nat} → Nat → (Bits n → Int) → Bits n → Int
  | _, _, f, .nil => f .nil
  | _, t, f, .cons false u => belowTrunc t (fun v => f (.cons false v)) u
  | _, t, f, .cons true u =>
    belowTrunc t (fun v => f (.cons false v)) u +
      (if t=0 then 0 else belowTrunc (t-1) (fun v => f (.cons true v)) u)

theorem below_sub : {n : Nat} → (f g : Bits n → Int) → (u : Bits n) →
    below (fun v => f v - g v) u = below f u - below g u
  | _, f,g,.nil => rfl
  | _, f,g,.cons false u => by
    simp only [below]
    exact below_sub _ _ u
  | _, f,g,.cons true u => by
    simp only [below]
    rw [below_sub _ _ u, below_sub _ _ u]
    omega

theorem interpolation : {n : Nat} → (f : Bits n → Int) → (u : Bits n) →
    below (coeff f) u = f u
  | _, f,.nil => rfl
  | _, f,.cons false u => by
    simp only [below,coeff]
    exact interpolation _ u
  | _, f,.cons true u => by
    simp only [below,coeff]
    rw [below_sub]
    change below (coeff (fun v => f (.cons false v))) u +
      (below (coeff (fun v => f (.cons true v))) u -
       below (coeff (fun v => f (.cons false v))) u) = f (.cons true u)
    rw [interpolation (fun v => f (.cons false v)) u,
        interpolation (fun v => f (.cons true v)) u]
    omega

theorem trunc_full : {n : Nat} → (t : Nat) → (f : Bits n → Int) →
    (u : Bits n) → ones u ≤ t → belowTrunc t f u = below f u
  | _,t,f,.nil,_ => rfl
  | _,t,f,.cons false u,h => by
    simp only [belowTrunc,below]
    exact trunc_full _ _ _ h
  | _,t,f,.cons true u,h => by
    have w : 1+ones u≤t := h
    have ht : t≠0 := by omega
    simp only [belowTrunc,below,ht,ite_false]
    rw [trunc_full t _ u (by omega),trunc_full (t-1) _ u (by omega)]

theorem low_disagreement_exact {n : Nat} (t : Nat)
    (f : Bits n → Int) (u : Bits n) (h : ones u≤t) :
    belowTrunc t (coeff f) u = f u := by
  rw [trunc_full t _ u h, interpolation]

#print axioms interpolation
#print axioms low_disagreement_exact
end ThresholdDisagreements
