import Mathproofs.Combinatorics.ErdosGyarfasClassTwoRankTwo

/-! Kernel-replayable finite checks for three walks that close through weight six
and have distinct prefixes already at weight three. The Magnus filtration theorem
and the translation from sheet coordinates to graph covers are separate. -/

namespace Mathproofs.ErdosGyarfasClassSix

abbrev Coeffs := Array Int

structure Fixture where
  shape : Nat
  size : Nat
  word : List Nat

def identity (degree : Nat) : Coeffs :=
  #[1] ++ Array.replicate (2^(degree+1)-2) 0

def coefficient (A : Coeffs) (i : Nat) : Int := A[i]?.getD 0

/-- Multiplication on the right by one plus a generator, or its inverse.
Indices of a fixed weight use the binary encoding of words in two letters. -/
def multiplyLetter (degree : Nat) (A : Coeffs) (g : Int) : Coeffs := Id.run do
  if g = 0 then
    return A
  let bit := if g.natAbs = 1 then 0 else 1
  let mut out : Coeffs := #[]
  for weight in [0:degree+1] do
    for code in [0:2^weight] do
      let i := 2^weight-1+code
      let base := coefficient A i
      if weight > 0 ∧ code % 2 = bit then
        let j := 2^(weight-1)-1+code/2
        if g > 0 then
          out := out.push (base + coefficient A j)
        else
          -- Q * (1+X) = A, so Q(current) = A(current) - Q(prefix).
          out := out.push (base - coefficient out j)
      else
        out := out.push base
  return out

open Mathproofs.ErdosGyarfasClassTwoRankTwo in
def traceLetters (shape : Nat) : Nat → List Nat → Option (List Int)
  | _, [] => some []
  | u, v::vs => do
      let (a,b) ← lookup u v (edges shape)
      let rest ← traceLetters shape v vs
      return (a+2*b)::rest

def letters (f : Fixture) : Option (List Int) :=
  traceLetters f.shape (f.word.headD 0) (f.word.drop 1 ++ [f.word.headD 0])

/-- An encoding need not be collision-free on arbitrary coefficients.
Distinct encoded values do imply distinct input states by congruence. -/
def codeState (u : Nat) (A : Coeffs) : Nat :=
  A.foldl (fun n i => n*1024 + 2*i.natAbs + (if i < 0 then 1 else 0)) (u+1)

def degreeThreeKeys : List Nat → List Int → Coeffs → List Nat
  | u::us, g::gs, A => codeState u A :: degreeThreeKeys us gs (multiplyLetter 3 A g)
  | _, _, _ => []

def valid (f : Fixture) (L : List Int) : Prop :=
  f.word.length = f.size ∧ (f.size = 128 ∨ f.size = 256) ∧ L.length = f.size ∧
    L.foldl (multiplyLetter 6) (identity 6) = identity 6 ∧
    (degreeThreeKeys f.word L (identity 3)).Nodup

instance (f : Fixture) (L : List Int) : Decidable (valid f L) := by
  unfold valid
  infer_instance

def checked (f : Fixture) : Bool :=
  match letters f with
  | none => false
  | some L => decide (valid f L)

theorem checked_sound (f : Fixture) (h : checked f = true) :
    ∃ L, letters f = some L ∧ valid f L := by
  cases ht : letters f with
  | none => simp [checked,ht] at h
  | some L =>
    refine ⟨L, ?_, ?_⟩
    · first | exact ht | rfl
    · apply of_decide_eq_true
      simpa only [checked,ht] using h

theorem code_different (u v : Nat) (A B : Coeffs)
    (h : codeState u A ≠ codeState v B) : u ≠ v ∨ A ≠ B := by
  by_cases hu : u = v
  · right
    intro ha
    exact h (by rw [hu,ha])
  · exact Or.inl hu

def barbell1 : Fixture := ⟨1, 128, [4,7,6,5,4,0,1,2,3,0,4,5,6,7,4,0,1,2,3,0,4,7,6,5,4,0,3,2,1,0,4,5,6,7,4,0,3,2,1,0,3,2,1,0,4,7,6,5,4,0,1,2,3,0,4,5,6,7,4,0,1,2,3,0,4,7,6,5,4,0,3,2,1,0,4,5,6,7,4,0,1,2,3,0,4,7,6,5,4,0,1,2,3,0,4,5,6,7,4,0,3,2,1,0,3,2,1,0,4,7,6,5,4,0,3,2,1,0,4,5,6,7,4,0,1,2,3,0]⟩
def ladder : Fixture := ⟨0, 256, [5,4,1,0,3,4,5,2,1,4,5,2,1,0,3,4,5,2,1,4,3,0,1,2,5,4,3,0,1,4,5,2,1,0,3,4,1,2,5,4,1,2,5,4,1,2,5,4,3,0,1,4,5,2,1,4,5,2,1,4,3,0,1,2,5,4,1,0,3,4,1,0,3,4,5,2,1,0,3,4,1,2,5,4,3,0,1,4,3,0,1,4,5,2,1,4,3,0,1,2,5,4,1,0,3,4,1,0,3,4,5,2,1,0,3,4,1,2,5,4,3,0,1,4,3,0,1,2,5,4,1,0,3,4,5,2,1,4,5,2,1,4,5,2,1,4,3,0,1,2,5,4,1,0,3,4,5,2,1,0,3,4,1,2,5,4,3,0,1,2,5,4,1,2,5,4,3,0,1,4,5,2,1,0,3,4,1,0,3,4,5,2,1,4,3,0,1,2,5,4,3,0,1,4,3,0,1,4,5,2,1,0,3,4,1,2,5,4,1,0,3,4,1,0,3,4,5,2,1,4,3,0,1,2,5,4,3,0,1,4,3,0,1,4,5,2,1,0,3,4,1,2,5,4,1,2]⟩
def barbell2 : Fixture := ⟨2, 256, [0,3,2,1,0,8,4,7,6,5,4,8,0,1,2,3,0,8,4,5,6,7,4,8,0,1,2,3,0,1,2,3,0,8,4,7,6,5,4,8,0,3,2,1,0,8,4,5,6,7,4,8,0,3,2,1,0,8,4,7,6,5,4,8,0,3,2,1,0,8,4,7,6,5,4,8,0,1,2,3,0,8,4,5,6,7,4,8,0,3,2,1,0,8,4,7,6,5,4,8,0,3,2,1,0,8,4,5,6,7,4,8,0,1,2,3,0,1,2,3,0,8,4,5,6,7,4,8,0,1,2,3,0,8,4,7,6,5,4,8,0,1,2,3,0,8,4,5,6,7,4,8,0,3,2,1,0,3,2,1,0,8,4,7,6,5,4,8,0,3,2,1,0,8,4,5,6,7,4,8,0,1,2,3,0,8,4,7,6,5,4,8,0,3,2,1,0,3,2,1,0,8,4,7,6,5,4,8,0,1,2,3,0,8,4,5,6,7,4,8,0,1,2,3,0,8,4,7,6,5,4,8,0,3,2,1,0,8,4,5,6,7,4,8,0,1,2,3,0,8,4,5,6,7,4,8]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem ladder_checked : checked ladder = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem barbell_one_checked : checked barbell1 = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem barbell_two_checked : checked barbell2 = true := by decide

#print axioms checked_sound
#print axioms ladder_checked
#print axioms barbell_one_checked
#print axioms barbell_two_checked

end Mathproofs.ErdosGyarfasClassSix
