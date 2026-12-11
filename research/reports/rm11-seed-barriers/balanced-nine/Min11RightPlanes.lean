import Lean

namespace Min11RightPlanes

abbrev Planes := Bool × Bool × Bool
def bit (b : Bool) : Nat := if b then 1 else 0
def val (p : Planes) : Nat := bit p.1 + 2*bit p.2.1 + 4*bit p.2.2
def add (p : Planes) (m : Bool) : Planes :=
  let c0 := p.1 && m
  let c1 := p.2.1 && c0
  (xor p.1 m, xor p.2.1 c0, xor p.2.2 c1)

theorem add_mod (p : Planes) (m : Bool) :
    val (add p m) = (val p + bit m) % 8 := by
  rcases p with ⟨l, i, h⟩
  cases l <;> cases i <;> cases h <;> cases m <;> decide

def count : List Bool → Nat
  | [] => 0
  | m::xs => count xs + bit m

def planes : List Bool → Planes
  | [] => (false, false, false)
  | m::xs => add (planes xs) m

theorem val_mod (xs : List Bool) : val (planes xs) = count xs % 8 := by
  induction xs with
  | nil => decide
  | cons m xs ih =>
    simp only [planes, count, add_mod, ih]
    omega

theorem count_le (xs : List Bool) : count xs ≤ xs.length := by
  induction xs with
  | nil => decide
  | cons m xs ih => cases m <;> simp [count, bit] <;> omega

theorem exact_prefix (xs : List Bool) (h : xs.length ≤ 6) :
    val (planes xs) = count xs := by
  rw [val_mod]
  have h' := count_le xs
  omega

def inClass (p q : Planes) : Bool :=
  (p.1 == q.1) && (p.2.1 == q.2.1) && (p.2.2 == q.2.2)

theorem class_iff (p q : Planes) :
    inClass p q = true ↔ val p = val q := by
  rcases p with ⟨a,b,c⟩
  rcases q with ⟨d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

end Min11RightPlanes
#print axioms Min11RightPlanes.exact_prefix
#print axioms Min11RightPlanes.class_iff
