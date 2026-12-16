import MathProofs.ATSPCore.Scalar
import MathProofs.ATSPCore.Schedule

/-! Compile signed minimum and sum once. Every internal word node
can reuse these two finite instruction lists. -/
noncomputable section
namespace ATSPCore.Circuit
open scoped Classical

variable {b : ℕ}
abbrev Operand (b : ℕ) := {a : Option ℤ // Safe b a}

def operands (p : Operand b × Operand b) :=
  Sum.elim (packed b p.1.val) (packed b p.2.val)

lemma operand_bits (b : ℕ) :
    Encoded (given (operands (b := b))) b (fun p => p.1.val) ∧
    Encoded (given (operands (b := b))) b (fun p => p.2.val) :=
  ⟨⟨fun p => p.1.property,fun i => ⟨.inl i,rfl⟩⟩,
   ⟨fun p => p.2.property,fun i => ⟨.inr i,rfl⟩⟩⟩

def applyNet (c : UnitNet b) (p q : Scalar b) : Run (Scalar b) := fire c (Sum.elim p q)

def scalarGates (b : ℕ) := (b+2)*max (minCost b) (sumCost b)
def scalarTicks (b : ℕ) := scalarGates b+(b+2)

def Performs (c : UnitNet b) (f : Option ℤ → Option ℤ → Option ℤ) :=
  ∀ p q, Safe b p → Safe b q →
    (applyNet c (packed b p) (packed b q)).value = packed b (f p q)

structure Arithmetic (b : ℕ) where
  plus : UnitNet b
  least : UnitNet b
  addSize : plus.ops.length ≤ scalarGates b
  minSize : least.ops.length ≤ scalarGates b
  sums : Performs plus Word.combine
  minima : Performs least Word.better

theorem build_arithmetic (b : ℕ) : Nonempty (Arithmetic b) := by
  obtain ⟨u,v⟩ := operand_bits b
  have net (f : Option ℤ → Option ℤ → Option ℤ) (t : ℕ) (le : t ≤ max (minCost b) (sumCost b))
      (h : ∀ i, Has (given (operands (b := b))) t
        (fun p => packed b (f p.1.val p.2.val) i = true)) :
      ∃ c : UnitNet b, c.ops.length ≤ scalarGates b ∧ Performs c f := by
    let y := fun p : Operand b × Operand b => fun i => packed b (f p.1.val p.2.val) i = true
    obtain ⟨c,size,spec⟩ := compile operands y (make _ h)
    have num : Fintype.card (Lane b) = b+2 := by simp [Lane,Fintype.card_option]
    rw [num] at size
    refine ⟨c,size.trans (Nat.mul_le_mul_left _ le),?_⟩
    intro p q hp hq
    rw [applyNet,fire_exact]
    exact funext fun i => Bool.eq_iff_iff.mpr (spec (⟨p,hp⟩,⟨q,hq⟩) i)
  obtain ⟨a,al,ah⟩ := net Word.combine _ (le_max_right ..) (sum_output u v)
  obtain ⟨m,ml,mh⟩ := net Word.better _ (le_max_left ..) (min_bit u v)
  exact ⟨⟨a,m,al,ml,ah,mh⟩⟩

lemma scalar_bill {c : UnitNet b} (hc : c.ops.length ≤ scalarGates b) (x y : Scalar b) :
    (applyNet c x y).ticks ≤ scalarTicks b ∧ (applyNet c x y).peak ≤ scalarTicks b := by
  simp [applyNet,fire_exact,scalarTicks,Lane,Fintype.card_option,hc]

end ATSPCore.Circuit
