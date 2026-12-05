import Std
namespace TwoStepMix

def Quad := Int × Int × Int × Int

def read (x : Quad) : Int := 2*x.1-2*x.2.1-x.2.2.1+x.2.2.2
def write (h : Int) : Quad := (h,-h,2*h,-2*h)
def encode (g : Int) : Quad := (g,1-g,g,1-g)
def input (g : Int) : Quad := (g,0,1,0)
def total (x : Quad) : Int := x.1+x.2.1+x.2.2.1+x.2.2.2

theorem annihilate (h : Int) : read (write h) = 0 := by
  simp [read, write]
  omega

theorem readEncode (g : Int) : read (encode g) = 2*g-1 := by
  simp [read, encode]
  omega

theorem readInput (g : Int) : read (input g) = 2*g-1 := by
  simp [read, input]

theorem writeTotal (h : Int) : total (write h) = 0 := by
  simp [total, write]
  omega

theorem encodeTotal (g : Int) : total (encode g) = 2 := by
  simp [total, encode]
  omega

def rowOnWrites (l : List (Int × Int)) : Int :=
  (l.map fun p => p.1 * read (write p.2)).sum

theorem zeroSquareBlockSum (l : List (Int × Int)) : rowOnWrites l = 0 := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp [rowOnWrites, annihilate] at *
    exact ih

def bit (z : Int) : Int := if 0 ≤ z then 1 else 0

theorem quantizedWrite (q : Int) :
    let h := 2*q+1
    let w := write h
    (bit w.1, bit w.2.1, bit w.2.2.1, bit w.2.2.2) = encode (bit q) := by
  dsimp [write, encode, bit]
  by_cases h : 0 ≤ q
  · have h1 : 0 ≤ 2*q+1 := by omega
    have h2 : ¬ 0 ≤ -(2*q+1) := by omega
    have h3 : 0 ≤ 2*(2*q+1) := by omega
    have h4 : ¬ 0 ≤ -2*(2*q+1) := by omega
    simp [h,h1,h3,h4] <;> omega
  · have h1 : ¬ 0 ≤ 2*q+1 := by omega
    have h2 : 0 ≤ -(2*q+1) := by omega
    have h3 : ¬ 0 ≤ 2*(2*q+1) := by omega
    have h4 : 0 ≤ -2*(2*q+1) := by omega
    simp [h,h1,h3,h4] <;> omega

theorem weightPair (a g : Int) :
    a * read (encode g) = 2*(a*g)-a := by
  rw [readEncode, Int.mul_sub, Int.mul_one, ← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc]

theorem centeredResidual (S A b : Int) :
    (2*S-A)+(A-2*b+1) = 2*(S-b)+1 := by omega

-- A single entry of (KJ+E)^2, with row/column sums and E^2 certified zero.
theorem squareExpansion (N K row col err : Int)
    (hr : row = 0) (hc : col = 0) (he : err = 0) :
    N*K*K + K*row + K*col + err = N*K*K := by simp [hr,hc,he]

#print axioms annihilate
#print axioms readEncode
#print axioms readInput
#print axioms writeTotal
#print axioms encodeTotal
#print axioms zeroSquareBlockSum
#print axioms quantizedWrite
#print axioms weightPair
#print axioms centeredResidual
#print axioms squareExpansion
end TwoStepMix
