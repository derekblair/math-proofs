import URMCodePadded
import URMCodeRestriction

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
open KeyBits
variable {b q n m d : ℕ} {E : Type} [Fintype E] (a : Fin b → Bool)

/-- The injection into the occurrence block is fixed by the kind of
transition. All b terminal wires go straight through, including blanks. -/
def sideWords (u : Fin m → Fin q) (z : Fin (b+q) → Bus d) (x : Token b m) :=
  z (finSumFinEquiv (Sum.map id u x))

def paddedPair (p : Canon.Pins b n m) (w : Token b m → Bus d) (x y : Token b m) :
    Output Bool :=
  let cmp := wins d (Fin.cases false (w y)) (Fin.cases false (w x))
  let old := Canon.ordered p x y
  ⟨Bool.xor (Bool.xor cmp.value old.value) true,cmp.gates+old.gates+2⟩

/-- Mask the columns and then the rows by the first child's enables.
The old comparison inside each cell uses the tested child's own mask. -/
def paddedSide (p : Canon.Pins b n m) (u : Fin m → Fin q) (z : Fin (b+q) → Bus d) :=
  maskedAll a (fun x => maskedAll a (paddedPair p (sideWords u z) x))

def sideCost (l w d : ℕ) :=
  l * (l * (6*(d+1)+(6*w+2)+2+2+1) + 2 + 1)

theorem paddedSide_gates (p : Canon.Pins b n m) (u : Fin m → Fin q)
    (z : Fin (b+q) → Bus d) :
    (paddedSide a p u z).gates = sideCost (b+m) (fieldWidth b n m) d := by
  unfold paddedSide sideCost
  apply maskedAll_gates
  intro x
  apply maskedAll_gates
  intro y
  simp only [paddedPair,wins_gates,Canon.ordered_gates]

theorem maskedTokens_iff (test : Token b m → Output Bool) :
    (maskedAll a test).value = true ↔ ∀ x : Pins a (Fin m), (test (token a x)).value = true :=
  maskedAll_iff a (Equiv.refl (Fin m)) test

variable (f : Fin q ≃ E) (g : Fin m → E)

theorem sideWords_pin (z : Fin (b+q) → Bus d) (i : Pins a (Fin m)) :
    sideWords (f.symm ∘ g) z (token a i) = pinBus a f z (expose a g i) := by
  cases i <;> rfl

theorem paddedSide_iff (s : Row b n m) (size : b+q < 2^d) (z : Fin (b+q) → Bus d)
    (c : Code (Pins a E)) (hz : pinBus a f z = pinDigits d c) :
    (paddedSide a (Canon.pins s) (f.symm ∘ g) z).value = true ↔
      Respects a (Summary.Bits.decode s) g c := by
  unfold paddedSide
  rw [maskedTokens_iff]
  apply forall_congr'
  intro x
  rw [maskedTokens_iff]
  apply forall_congr'
  intro y
  simp only [paddedPair,sideWords_pin a f g,hz]
  exact pairBit_iff a s g (pin_capacity a f size) c x y

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.paddedSide_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.maskedTokens_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.sideWords_pin
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.paddedSide_iff
