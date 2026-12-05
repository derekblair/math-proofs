import Std

namespace EdgeMono

abbrev Point (n : Nat) := BitVec n × BitVec n

def graft {n : Nat} (e : BitVec n) (z : Point n) : Point n :=
  (z.2 ^^^ e, z.1 ^^^ e)

def tau {n : Nat} (z : Point n) : Point n :=
  (z.1, z.2 ^^^ z.1)

theorem same_mono {n : Nat} (x y : BitVec n) (z : Point n) :
    graft x (graft y z) = (z.1 ^^^ (x ^^^ y), z.2 ^^^ (x ^^^ y)) := by
  rcases z with ⟨p,v⟩
  simp only [graft, Prod.mk.injEq]
  constructor <;> ac_rfl

theorem different_mono {n : Nat} (x y : BitVec n) (z : Point n) :
    graft x (tau (graft y z)) =
      (z.1 ^^^ z.2 ^^^ x, z.2 ^^^ x ^^^ y) := by
  rcases z with ⟨p,v⟩
  simp only [graft, tau, Prod.mk.injEq]
  constructor
  · calc
      _ = (p ^^^ v ^^^ x) ^^^ (y ^^^ y) := by ac_rfl
      _ = _ := by simp
  · ac_rfl

theorem graft_involution {n : Nat} (e : BitVec n) (z : Point n) :
    graft e (graft e z) = z := by
  rw [same_mono]
  rcases z with ⟨p,v⟩
  simp

/-- Write each scalar load as a pair of its high and low bits. -/
def scalarMix (q w x y : Bool) : Bool × Bool :=
  (xor (xor q w) x, xor (xor w x) y)

theorem missing_first_different (q w : Bool) :
    scalarMix q w true false = (false,false) ↔ q = false ∧ w = true := by
  cases q <;> cases w <;> decide

theorem missing_second_different :
    scalarMix false false false true = (false,true) := by decide

theorem missing_first_same (q w : Bool) :
    (xor q true, xor w true) = (false,false) ↔ q = true ∧ w = true := by
  cases q <;> cases w <;> decide

end EdgeMono

#print axioms EdgeMono.same_mono
#print axioms EdgeMono.different_mono
#print axioms EdgeMono.graft_involution
#print axioms EdgeMono.missing_first_different
#print axioms EdgeMono.missing_first_same
