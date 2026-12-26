import MathProofs.ATSPCore.Scalar
import MathProofs.ATSPCore.Schedule

/-! Signed minimum and sum as explicit instruction lists, one program
per output lane. Every internal word node reuses these two lists. -/
namespace ATSPCore.Circuit

variable {b : ℕ}
abbrev Operand (b : ℕ) := {a : Option ℤ // Safe b a}

def operands (p : Operand b × Operand b) :=
  Sum.elim (packed b p.1.val) (packed b p.2.val)

def leftBits (b : ℕ) : Encoded (given (operands (b := b))) b (fun p => p.1.val) :=
  ⟨fun p => p.1.property,fun i => ⟨.inl i,rfl⟩⟩

def rightBits (b : ℕ) : Encoded (given (operands (b := b))) b (fun p => p.2.val) :=
  ⟨fun p => p.2.property,fun i => ⟨.inr i,rfl⟩⟩

def applyNet (c : UnitNet b) (p q : Scalar b) : Run (Scalar b) := fire c (Sum.elim p q)

def scalarGates (b : ℕ) := (b+2)*max (minCost b) (sumCost b)
def scalarTicks (b : ℕ) := scalarGates b+(b+2)

def Performs (c : UnitNet b) (f : Option ℤ → Option ℤ → Option ℤ) :=
  ∀ p q, Safe b p → Safe b q →
    (applyNet c (packed b p) (packed b q)).value = packed b (f p q)

/-- Store the lanes of `f` from one program per lane. -/
def unitNet (f : Option ℤ → Option ℤ → Option ℤ) {t : ℕ}
    (h : ∀ i, Has (given (operands (b := b))) t (fun p => packed b (f p.1.val p.2.val) i = true)) :
    UnitNet b := (make _ h).net

lemma unit_size (f : Option ℤ → Option ℤ → Option ℤ) {t : ℕ}
    (h : ∀ i, Has (given (operands (b := b))) t (fun p => packed b (f p.1.val p.2.val) i = true))
    (le : t ≤ max (minCost b) (sumCost b)) : (unitNet f h).ops.length ≤ scalarGates b := by
  have num : Fintype.card (Lane b) = b+2 := by simp [Lane,Fintype.card_option]
  exact (make _ h).size.trans (by rw [num]; exact Nat.mul_le_mul_left _ le)

lemma unit_performs (f : Option ℤ → Option ℤ → Option ℤ) {t : ℕ}
    (h : ∀ i, Has (given (operands (b := b))) t (fun p => packed b (f p.1.val p.2.val) i = true)) :
    Performs (unitNet f h) f := by
  intro p q hp hq
  rw [applyNet,fire_exact]
  exact funext fun i => Bool.eq_iff_iff.mpr ((make _ h).compiled (⟨p,hp⟩,⟨q,hq⟩) i)

def plusNet (b : ℕ) : UnitNet b := unitNet Word.combine (sum_output (leftBits b) (rightBits b))
def leastNet (b : ℕ) : UnitNet b := unitNet Word.better (min_bit (leftBits b) (rightBits b))

structure Arithmetic (b : ℕ) where
  plus : UnitNet b
  least : UnitNet b
  addSize : plus.ops.length ≤ scalarGates b
  minSize : least.ops.length ≤ scalarGates b
  sums : Performs plus Word.combine
  minima : Performs least Word.better

/-- The arithmetic units, generated from the gate programs. -/
def arithmetic (b : ℕ) : Arithmetic b :=
  ⟨plusNet b,leastNet b,unit_size _ _ (le_max_right ..),unit_size _ _ (le_max_left ..),
    unit_performs _ _,unit_performs _ _⟩

lemma scalar_bill {c : UnitNet b} (hc : c.ops.length ≤ scalarGates b) (x y : Scalar b) :
    (applyNet c x y).ticks ≤ scalarTicks b ∧ (applyNet c x y).peak ≤ scalarTicks b := by
  simp [applyNet,fire_exact,scalarTicks,Lane,Fintype.card_option,hc]

end ATSPCore.Circuit
