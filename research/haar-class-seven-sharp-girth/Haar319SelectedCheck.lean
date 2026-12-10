import Haar319Decode
import Haar319Reversal

namespace Haar319Row
open Haar319.Reversal

def awN (c : Nat) : Int := if c = 1 then 1 else 0
def bwN (c : Nat) : Int := if c = 2 then 1 else 0
def selected (w : List Nat) : Bool :=
  let a := charge awN w
  decide (0 < a ∨ (a = 0 ∧ 0 ≤ charge bwN w))

def selectedCheck (shift whereAt : Nat → Nat) (l : List Nat) : Bool :=
  l.all (fun i =>
    let w := word i
    !selected w || (owner shift whereAt (key (endpoint w)) == i))

theorem check_selected_injective (shift whereAt : Nat → Nat) (l : List Nat)
    (h : selectedCheck shift whereAt l = true) {a b : Nat}
    (ha : a ∈ l) (hb : b ∈ l)
    (ka : selected (word a) = true) (kb : selected (word b) = true)
    (e : key (endpoint (word a)) = key (endpoint (word b))) : a = b := by
  have f := List.all_eq_true.mp h
  have ea : owner shift whereAt (key (endpoint (word a))) = a := by
    simpa [ka] using f a ha
  have eb : owner shift whereAt (key (endpoint (word b))) = b := by
    simpa [kb] using f b hb
  rw [e] at ea
  exact ea.symm.trans eb

theorem charge_map {P Q : Type} (f : Q → Int) (g : P → Q) (l : List P) :
    charge f (l.map g) = charge (f ∘ g) l := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [charge,ih]

#print axioms check_selected_injective
#print axioms charge_map
end Haar319Row
