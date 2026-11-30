import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.List.Basic
import Lean.Elab.Tactic.Omega

namespace StrictMajority

/-- Swapping inverted old twins makes both upper constraints weakly easier. -/
theorem swap_preserves {u v earlier later : Nat}
    (hvu : v < u) (h : earlier ≤ later) (hu : u < earlier) :
    v < earlier ∧ u < later := by omega

def oldSize : Nat := 5725
def longSize : Nat := 33554432
def markerSize : Nat := 2848
def firstMarker : Nat := 49

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem padding_arithmetic :
    100*oldSize*markerSize < 49*longSize ∧
    10^14 * ((oldSize+firstMarker-1)*markerSize)^firstMarker
       < longSize^firstMarker ∧
    longSize + markerSize = 33557280 := by decide

/-- Every prefix example has a strict forward witness unavailable after swapping. -/
theorem strict_witness {a b earlier later : Nat}
    (ha : a < earlier) (hb : earlier ≤ b) (hc : b < later) :
    (a < earlier ∧ b < later) ∧ ¬(b < earlier ∧ a < later) := by omega

def scale : Nat := 2^100
def cutoff : Nat := 2^16

def signedAdd (j i wlo whi : Nat) (slo shi : Int) : Int × Int :=
  if j ≤ i then (slo+wlo,shi+whi)
  else (slo-whi,shi-wlo)

def oneSide (j k : Nat) (up : Bool) (n i wlo whi : Nat) (A B : Int) : Int × Int :=
  match n with
  | 0 => (A,B)
  | n'+1 =>
    let a := if up then (k-i)*(markerSize-i) else i*(longSize+i-k)
    let b := if up then (i+1)*(longSize+i+1-k) else (k+1-i)*(markerSize+1-i)
    let v := if up then i+1 else i-1
    let x := wlo*a/b
    let y := (whi*a+b-1)/b
    let (C,D) := signedAdd j v x y A B
    if y ≤ cutoff then
      (C-Int.ofNat (n'*y),D+Int.ofNat (n'*y))
    else oneSide j k up n' v x y C D

def signed (j r : Nat) : Int × Int :=
  let k := r+j-1
  let b := k-longSize
  let t := min markerSize k
  let mode := (markerSize+1)*(k+1)/(longSize+markerSize+2)
  let pivot : Int := if j ≤ mode then scale else -Int.ofNat scale
  let (C,D) := oneSide j k true (t-mode) mode scale scale pivot pivot
  oneSide j k false (mode-b) mode scale scale C D

def separates (j r : Nat) : Bool :=
  let (_,b) := signed j r
  let (a,_) := signed j (r+1)
  let fixed : Int := 2*(markerSize+1)*scale
  decide (b * 10^13 < -fixed ∧ fixed < a * 10^13)

#print axioms swap_preserves
#print axioms strict_witness
#print axioms padding_arithmetic
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem endpoint_samples :
    ([(1,8165), (2,19771), (3,31501), (49,573316), (100,1174113), (339,3989620), (500,5886261), (1000,11776447), (1424,16771326), (1425,16783106), (1849,21777985), (2349,27668171), (2510,29564812), (2749,32380319), (2800,32981116), (2846,33522931), (2847,33534661), (2848,33546267)] : List (Nat × Nat)).all
       (fun jr => separates jr.1 jr.2) = true := by decide

#print axioms endpoint_samples
end StrictMajority
