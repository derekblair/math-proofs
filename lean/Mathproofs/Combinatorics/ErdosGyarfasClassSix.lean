import Mathproofs.Combinatorics.ErdosGyarfasClassTwoRankTwo

/-! Kernel-replayable finite checks for three walks that close through weight six
and have distinct prefixes already at weight three. The Magnus filtration theorem
and the translation from sheet coordinates to graph covers are separate. -/

namespace Mathproofs.ErdosGyarfasClassSix


abbrev Coeffs := List (List Int)

structure Fixture where
  shape : Nat
  size : Nat
  word : List Nat

def identity (degree : Nat) : Coeffs :=
  [1] :: (List.range degree).map (fun i => List.replicate (2^(i+1)) 0)

def spread (right : Bool) (P : List Int) : List Int :=
  P.flatMap (fun a => if right then [0,a] else [a,0])

def updateRows (right positive : Bool) : List Int → Coeffs → Coeffs
  | _, [] => []
  | prev, row::rest =>
      let p := spread right prev
      let q := if positive then List.zipWith Int.add row p else List.zipWith Int.sub row p
      q :: updateRows right positive (if positive then row else q) rest

/-- Right multiply by one plus a generator, or its inverse. The old previous
row is used for multiplication; the new previous row for division. -/
def multiplyLetter (_degree : Nat) (A : Coeffs) (g : Int) : Coeffs :=
  if g = 0 then A
  else match A with
    | [] => []
    | row::rest => row :: updateRows (g.natAbs == 2) (decide (g > 0)) row rest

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
  A.flatten.foldl (fun n i => n*1024 + 2*i.natAbs + (if i < 0 then 1 else 0)) (u+1)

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
