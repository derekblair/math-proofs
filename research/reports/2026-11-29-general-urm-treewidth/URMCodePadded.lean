import URMCodeMasked

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
variable {b q d : ℕ} {E : Type} [Fintype E] (a : Fin b → Bool) (f : Fin q ≃ E)

/-- All sources and all targets keep their original positions. The
source mask gates the increment, even for a disabled target. -/
def paddedAt (w : Token b q → Bus d) (x : Token b q) : Output Bool :=
  let count := rankCount (live a) w (w x) (positions b q)
  let hit := equalWord count.value (highZero d (w x))
  ⟨hit.value,count.gates+hit.gates⟩

def paddedDensity (z : Fin (b+q) → Bus d) :=
  maskedAll a (paddedAt a (fun x : Token b q => z (finSumFinEquiv x)))

def paddedCost (h d : ℕ) :=
  h * (h*(6*d+1+5*(d+1)) + (2*(d+1)+1) + 2 + 1)

theorem paddedDensity_gates (z : Fin (b+q) → Bus d) :
    (paddedDensity a z).gates = paddedCost (b+q) d := by
  unfold paddedDensity paddedCost
  apply maskedAll_gates
  intro x
  simp only [paddedAt,rankCount_gates,equalWord_gates,(positions_spec b q).2.2]

include f in
theorem pin_capacity (size : b+q < 2^d) : Fintype.card (Pins a E) < 2^d := by
  have le := Fintype.card_le_of_injective _ (address_injective a f)
  apply le.trans_lt
  simpa only [Token,Fintype.card_sum,Fintype.card_fin] using size

theorem recover_word (u : Bus d) : digits d (number d u) = u :=
  Linker.number_injective d (number_digits d _ (number_lt d u))

theorem extend_word (u : Bus d) : highZero d u = digits (d+1) (number d u) := by
  have h := highZero_digits (number_lt d u)
  rw [recover_word] at h
  exact h

/-- The count at an enabled position sees each pin exactly once. This
holds on arbitrary input words, including nonzero inactive padding. -/
theorem paddedAt_iff (size : b+q < 2^d) (w : Token b q → Bus d) (i : Pins a E) :
    (paddedAt a w (address a f i)).value = true ↔
      (indexRank ((number d ∘ w) ∘ address a f) i).val = number d (w (address a f i)) := by
  let r := number d ∘ w
  have fit (x : Token b q) : r x < 2^d := number_lt d (w x)
  have wires : (fun j => digits d (r j)) = w := funext (fun j => recover_word (w j))
  have count := rankArray_spec (live a) r fit (wider_fit size) (address a f i)
  rw [wires,smaller_card (live a) r (address a f) (address_injective a f)
    (live_address a f) i] at count
  have small : (indexRank (r ∘ address a f) i).val < 2^(d+1) :=
    (Nat.le_of_lt_succ (indexRank (r ∘ address a f) i).isLt).trans_lt
      (wider_fit (pin_capacity a f size))
  simp only [paddedAt,equalWord_spec]
  change (rankArray (live a) w).value (address a f i) = highZero d (w (address a f i)) ↔
    (indexRank (r ∘ address a f) i).val = number d (w (address a f i))
  rw [count,extend_word]
  constructor
  · intro h
    have eq := congrArg (number (d+1)) h
    rw [number_digits _ _ small,number_digits _ _ (wider_fit (number_lt d (w (address a f i))))] at eq
    exact eq
  · intro h
    rw [h]

theorem paddedDensity_iff (size : b+q < 2^d) (z : Fin (b+q) → Bus d) :
    (paddedDensity a z).value = true ↔ ∀ i,
      (indexRank (number d ∘ pinBus a f z) i).val = number d (pinBus a f z i) := by
  rw [paddedDensity,maskedAll_iff a f]
  exact forall_congr' (fun i =>
    paddedAt_iff a f size (fun x => z (finSumFinEquiv x)) i)

/-- No out-of-alphabet live digit can pass the test. -/
theorem paddedDensity_range (size : b+q < 2^d) (z : Fin (b+q) → Bus d)
    (h : (paddedDensity a z).value = true) : InRange a f z := by
  intro i
  rw [← (paddedDensity_iff a f size z).mp h i]
  exact (indexRank (number d ∘ pinBus a f z) i).isLt

theorem paddedDensity_code (size : b+q < 2^d) (z : Fin (b+q) → Bus d)
    (c : Code (Pins a E)) (hz : pinBus a f z = pinDigits d c) :
    (paddedDensity a z).value = true ↔ indexRank c = c := by
  have val (i : Pins a E) : number d (pinBus a f z i) = (c i).val := by
    rw [hz]
    exact number_digits _ _ (code_fit (pin_capacity a f size) c i)
  have eq : number d ∘ pinBus a f z = fun i => (c i).val := funext val
  have ranks : indexRank (fun i => (c i).val) = indexRank c :=
    index_congr _ _ (fun _ _ => Iff.rfl)
  rw [paddedDensity_iff a f size,eq,ranks]
  simp only [val]
  exact ⟨fun h => funext (fun i => Fin.ext (h i)),fun h i => congrArg Fin.val (congrFun h i)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.paddedDensity_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.pin_capacity
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.recover_word
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.extend_word
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.paddedAt_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.paddedDensity_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.paddedDensity_range
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.paddedDensity_code
