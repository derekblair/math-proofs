import URMCodeWires

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
variable {b q d : ℕ} {E : Type} [Fintype E] (a : Fin b → Bool)
    (f : Fin q ≃ E) (A : Finset (Code (Pins a E)))

/-- A property of a fetched vector. No lookup of a code or membership
search is required at runtime. -/
def Carries (z : Fin (b+q) → Bus d) :=
  ∃ c : ↥A, z = fields a f d c.val

def InRange (z : Fin (b+q) → Bus d) :=
  ∀ i, number d (pinBus a f z i) < Fintype.card (Pins a E) + 1

theorem pin_number (fit : Fintype.card (Pins a E) < 2^d)
    (c : Code (Pins a E)) (i : Pins a E) :
    number d (pinBus a f (fields a f d c) i) = (c i).val := by
  rw [pinBus_fields]
  exact number_digits _ _ ((Nat.le_of_lt_succ (c i).isLt).trans_lt fit)

theorem carries_range (fit : Fintype.card (Pins a E) < 2^d)
    (z : Fin (b+q) → Bus d) (ok : Carries a f A z) : InRange a f z := by
  obtain ⟨c,rfl⟩ := ok
  intro i
  rw [pin_number a f fit]
  exact (c.val i).isLt

/-- Interpret each word directly at its own pin. No division, reduction
modulo the alphabet size or runtime bound check is used. -/
def fromWords (z : Fin (b+q) → Bus d) (h : InRange a f z) : Code (Pins a E) :=
  fun i => ⟨number d (pinBus a f z i),h i⟩

theorem fromWords_eq (fit : Fintype.card (Pins a E) < 2^d)
    (z : Fin (b+q) → Bus d) (h : InRange a f z) (c : Code (Pins a E))
    (eq : z = fields a f d c) : fromWords a f z h = c := by
  subst z
  funext i
  exact Fin.ext (pin_number a f fit c i)

def asMember (fit : Fintype.card (Pins a E) < 2^d)
    (z : Fin (b+q) → Bus d) (ok : Carries a f A z) : ↥A :=
  let h := carries_range a f A fit z ok
  ⟨fromWords a f z h,by
    apply Exists.elim ok
    intro c eq
    rw [fromWords_eq a f fit z h c.val eq]
    exact c.property⟩

theorem asMember_eq (fit : Fintype.card (Pins a E) < 2^d)
    (z : Fin (b+q) → Bus d) (ok : Carries a f A z) (c : ↥A)
    (eq : z = fields a f d c.val) : asMember a f A fit z ok = c :=
  Subtype.ext (fromWords_eq a f fit z (carries_range a f A fit z ok) c.val eq)

/-- At the boundary to a trial the word of each recovered pin is the
corresponding word of the original record. -/
theorem asMember_bus (fit : Fintype.card (Pins a E) < 2^d)
    (z : Fin (b+q) → Bus d) (ok : Carries a f A z) :
    pinDigits d (asMember a f A fit z ok).val = pinBus a f z := by
  apply Exists.elim ok
  intro c eq
  rw [asMember_eq a f A fit z ok c eq,eq,pinBus_fields]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.pin_number
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.carries_range
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.fromWords_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.asMember_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.asMember_bus
