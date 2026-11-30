import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic
import Lean.Elab.Tactic.Omega

namespace PetersenFiveBase

structure Witness where
  spread : Nat
  firstLayer : Nat
  lastLayer : Nat
  bits : String

def nbr (n : Nat) (a : Array Nat) (u : Nat) : List Nat :=
  let j := u/2
  let h := if u%2=0 then 1 else 5
  let p := (j+n-h)%n
  let q := (j+h)%n
  (if a[p]!.testBit (u%2) then [2*p+u%2] else []) ++
  (if a[j]!.testBit (u%2) then [2*q+u%2] else []) ++
  (if a[j]!.testBit 2 then [if u%2=0 then u+1 else u-1] else [])

def walk (n : Nat) (a : Array Nat) (goal : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, u, seen => decide (u=goal) && !(seen.testBit u)
  | f+1, prev, u, seen =>
    if u≥2*n || seen.testBit u then false
    else match (nbr n a u).filter (· != prev) with
    | [v] => walk n a goal f u v (seen+2^u)
    | _ => false

def valid (n : Nat) (w : Witness) : Bool :=
  let raw := w.bits.toList.map Char.toNat
  decide (raw.length=n) &&
    raw.all (fun x => decide (48≤x ∧ x≤55)) &&
    walk n (raw.map (·-48)).toArray (2*w.spread+w.lastLayer) (2*n-1) (2*n) w.firstLayer 0

def wanted (n : Nat) : List (Nat×Nat×Nat) :=
  (List.range (n/2+1)).flatMap fun s =>
    ([(0,1),(0,0),(1,1)] : List (Nat×Nat)).filterMap fun (a,b) =>
      if (s=0 ∧ a=b) ∨ (n%2=0 ∧ (s+b+a)%2=0) then none else some (s,a,b)

def verifyOrder (n : Nat) (table : List Witness) : Bool :=
  decide (table.map (fun w => (w.spread,w.firstLayer,w.lastLayer)) = wanted n) &&
    table.all (valid n)

end PetersenFiveBase
