import Mathlib

namespace Mod37Certificate

-- Multiplication by X modulo the monic reduction
-- X^4 + 2X^3 + 29X^2 + 20X + 10 in characteristic 37.
abbrev Quad := Nat × Nat × Nat × Nat

def timesX : Quad → Quad
  | (a,b,c,d) => ((27*d)%37, (a+17*d)%37, (b+8*d)%37, (c+35*d)%37)

def xPower : Nat → Quad
  | 0 => (1,0,0,0)
  | n+1 => timesX (xPower n)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem power_1369 : xPower 1369 = (20,18,24,9) := by decide

def P : List Nat := [32,27,4,36,18]
def H : List Nat := [20,17,24,9]
def R : List Nat := [34,22,2]
def S : List Nat := [0,23]

def reconstruct (a b : Nat) (u v : List Nat) (i : Nat) : Nat :=
  let shifted := if i=0 then 0 else u[i-1]!
  (a*u[i]!+b*shifted+v[i]!)%37

theorem euclid_coefficients :
    (∀ i : Fin 5, P[i.val]! = reconstruct 11 2 H R i.val) ∧
    (∀ i : Fin 5, H[i.val]! = reconstruct 18 23 R S i.val) ∧
    (∀ i : Fin 5, R[i.val]! = reconstruct 9 21 S [34] i.val) := by decide

#print axioms power_1369
#print axioms euclid_coefficients
end Mod37Certificate
