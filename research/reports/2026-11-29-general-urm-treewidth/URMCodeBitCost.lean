import URMCodePayload

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
open KeyBits Routing Finset

/-- Cost up to the last write of the compact stream. The compact
readback and the staging of the child buses are separate operations. -/
def FilterCost (h d count price : ℕ) (u : Tally (List Bool)) :=
  u.gates = clockCost h d count + count*price ∧
  u.traffic = 2*streamSize h d count + u.value.length ∧
  u.control = 3*count+2 ∧ u.value.length ≤ streamSize h d count

/-- The set cut out by an arbitrary Boolean test is only a proof
device. No validity or membership oracle is assumed here. -/
theorem filterBits_cost {b q d : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (a : Fin b → Bool) (f : Fin q ≃ E) (gate : (Fin (b+q) → Bus d) → Output Bool)
    (fit : Fintype.card (Pins a E) < 2^d) (price : ℕ) (cost : ∀ z, (gate z).gates = price) :
    FilterCost (b+q) d (Fintype.card (Code (Pins a E))) price (filterBits a f gate fit) := by
  let A := univ.filter fun c : Code (Pins a E) => (gate (fields a f d c)).value = true
  have spec (c : Code (Pins a E)) : (gate (fields a f d c)).value = true ↔ c ∈ A := by
    simp only [A,mem_filter,mem_univ,true_and]
  have out := screened_eq a f A gate spec fit
  have len : (referenceCodes a f).length = Fintype.card (Code (Pins a E)) :=
    product_length a f
  have size := (enumeration a f f.surjective A).2.2
  have tests := test_sum (fun c => gate (fields a f d c)) (referenceCodes a f) price
    (fun c => cost (fields a f d c))
  have small : streamSize (b+q) d A.card ≤ streamSize (b+q) d (Fintype.card (Code (Pins a E))) :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (card_le_univ A)) 1
  simp only [FilterCost,filterBits,out]
  simp only [rawStream_eq,tests,len,framed,marked_length,List.length_map,size]
  exact ⟨rfl,by rw [two_mul],by omega,small⟩

/-- Even payloads that encode no well-formed child have a definite
activity mask, and hence a bounded execution of the writer and filter. -/
theorem insertBits_cost (b n m : ℕ) (x : Bus (rowWidth b n m)) :
    let a := rowMask b n m x
    let count := Fintype.card (Code (Pins a (Option (Fin m))))
    FilterCost (b+(m+1)) (slotDepth b b (m+1)) count (insertPrice b n m)
      (insertBits b n m x) :=
  filterBits_cost (rowMask b n m x) (insertion m) (insertGate b n m x)
    (pin_capacity (rowMask b n m x) (insertion m) (fits_word b b (m+1)))
    (insertPrice b n m) (insertGate_gates b n m x)

theorem joinBits_cost (b n k m j : ℕ) (z : Bus (jointWidth b n k m j)) :
    let x := front (rowWidth b n m) (rowWidth b k j) z
    let count := Fintype.card (Code (Pins (rowMask b n m x) (Fin m ⊕ Fin j)))
    FilterCost (b+(m+j)) (slotDepth b b (m+j)) count (joinPrice b n k m j)
      (joinBits b n k m j z) := by
  let x := front (rowWidth b n m) (rowWidth b k j) z
  let y := back (rowWidth b n m) (rowWidth b k j) z
  let f : Fin (m+j) ≃ (Fin m ⊕ Fin j) := finSumFinEquiv.symm
  exact filterBits_cost (rowMask b n m x) f (joinGate b n k m j x y)
    (pin_capacity (rowMask b n m x) f (fits_word b b (m+j)))
    (joinPrice b n k m j) (joinGate_gates b n k m j x y)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.filterBits_cost
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.insertBits_cost
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.joinBits_cost
