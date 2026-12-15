import MathProofs.CubeParity.Axis

/-!
# A two-bit realization of the pair refinement

Use two control bits. The first pair of steps flips the second bit and
reads the first bit to choose which old step to perform. The second pair
exchanges the roles of the bits and negates the sign of the second old
step. The two pair sums are therefore p+q and p-q pointwise.
-/

namespace CubeParity.Axis

variable {X Y : Type}

def extend (p : Axis X) (f : Y → Y) (hf : Function.Involutive f) : Axis (X × Y) where
  step z := (p.step z.1, f z.2)
  sign z := p.sign z.1
  twice z := Prod.ext (p.twice z.1) (hf z.2)
  unit z := p.unit z.1
  symm z := p.symm z.1

theorem anti_extend {p q : Axis X} (h : Anti p q) (f : Y → Y) (hf : Function.Involutive f) :
    Anti (p.extend f hf) (q.extend f hf) :=
  fun z => ⟨Prod.ext (h z.1).1 rfl, (h z.1).2⟩

def extra (X : Type) : Axis (X × Bool) where
  step := id
  sign z := if z.2 then -1 else 1
  twice _ := rfl
  unit z := by cases z.2 <;> simp
  symm _ := rfl

theorem anti_extra (p : Axis X) :
    Anti (p.extend Bool.not Bool.not_not) (extra X) := by
  rintro ⟨x, a⟩
  cases a <;> simp [extend, extra]

abbrev State (X : Type) := X × Bool × Bool

def left (p q : Axis X) (i : Bool) : Axis (State X) where
  step z := ((if z.2.1 = i then p else q).step z.1, z.2.1, !z.2.2)
  sign z := (if z.2.1 = i then p else q).sign z.1
  twice z := by simp [twice]
  unit z := (if z.2.1 = i then p else q).unit z.1
  symm z := (if z.2.1 = i then p else q).symm z.1

def right (p q : Axis X) (i : Bool) : Axis (State X) where
  step z := ((if z.2.2 = i then p else q).step z.1, !z.2.1, z.2.2)
  sign z := if z.2.2 = i then p.sign z.1 else -q.sign z.1
  twice z := by simp [twice]
  unit z := by
    split
    · exact p.unit _
    · rcases q.unit z.1 with h|h <;> simp [h]
  symm z := by
    by_cases h : z.2.2 = i <;> simp [h, symm]

variable {p q a : Axis X}

theorem anti_left (h : Anti p q) : Anti (left p q false) (left p q true) := by
  rintro ⟨x, b, c⟩
  cases b
  · simpa [left] using h x
  · simpa [left] using h.symm x

theorem anti_right (h : Anti p q) : Anti (right p q false) (right p q true) := by
  rintro ⟨x, b, c⟩
  cases c <;> simp [right, (h x).1, (h x).2]

/-- Across the blocks, either both paths repeat one old step or both
perform the same ordered pair. Exactly one path picks up a minus sign. -/
theorem anti_cross (p q : Axis X) (i j : Bool) :
    Anti (left p q i) (right p q j) := by
  rintro ⟨x, b, c⟩
  have ep : p.sign x * p.sign x = 1 := by rcases p.unit x with h|h <;> norm_num [h]
  have eq' : q.sign x * q.sign x = 1 := by rcases q.unit x with h|h <;> norm_num [h]
  cases b <;> cases c <;> cases i <;> cases j <;> simp [left, right, twice, symm, ep, eq']

theorem left_extend (hp : Anti p a) (hq : Anti q a) (i : Bool) :
    Anti (left p q i) (a.extend id (fun _ => rfl)) := by
  rintro ⟨x,b,c⟩
  by_cases e : b = i
  · simpa [left, extend, e] using hp x
  · simpa [left, extend, e] using hq x

theorem right_extend (hp : Anti p a) (hq : Anti q a) (i : Bool) :
    Anti (right p q i) (a.extend id (fun _ => rfl)) := by
  rintro ⟨x,b,c⟩
  by_cases e : c = i
  · simpa [right, extend, e] using hp x
  · simp [right, extend, e, (hq x).1, (hq x).2]

theorem left_sum (p q : Axis X) (z : State X) :
    (left p q false).sign z + (left p q true).sign z = p.sign z.1 + q.sign z.1 := by
  rcases z with ⟨x,b,c⟩
  cases b <;> simp [left, add_comm]

theorem right_sum (p q : Axis X) (z : State X) :
    (right p q false).sign z + (right p q true).sign z = p.sign z.1 - q.sign z.1 := by
  rcases z with ⟨x,b,c⟩
  cases c <;> simp [right, sub_eq_add_neg, add_comm]

end CubeParity.Axis
