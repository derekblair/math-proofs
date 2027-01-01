import URMCodeSides
import URMForestSlots

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
open KeyBits

/-- Admission uses the untagged child payloads and the entire proposal.
All positions, widths and gate prices are functions of dimensions alone. -/
def insertGate (b n m : ℕ) (x : Bus (rowWidth b n m))
    (z : Fin (b+(m+1)) → Bus (slotDepth b b (m+1))) : Output Bool :=
  let p := (Canon.layout b n m).parse x
  let a := fun i => p.1 i 0
  let r := paddedDensity a z
  let l := paddedSide a p ((insertion m).symm ∘ some) z
  ⟨r.value && l.value,r.gates+l.gates+1⟩

def insertPrice (b n m : ℕ) :=
  let d := slotDepth b b (m+1)
  paddedCost (b+(m+1)) d + sideCost (b+m) (fieldWidth b n m) d + 1

theorem insertGate_gates (b n m : ℕ) (x : Bus (rowWidth b n m))
    (z : Fin (b+(m+1)) → Bus (slotDepth b b (m+1))) :
    (insertGate b n m x z).gates = insertPrice b n m := by
  simp only [insertGate,paddedDensity_gates,paddedSide_gates,insertPrice]

/-- Both sides share the left mask. Agreement and coverage are tested
separately and all gates are charged even when compatibility fails. -/
def joinGate (b n k m j : ℕ) (x : Bus (rowWidth b n m)) (y : Bus (rowWidth b k j))
    (z : Fin (b+(m+j)) → Bus (slotDepth b b (m+j))) : Output Bool :=
  let p := (Canon.layout b n m).parse x
  let u := (Canon.layout b k j).parse y
  let a := fun i => p.1 i 0
  let f : Fin (m+j) ≃ (Fin m ⊕ Fin j) := finSumFinEquiv.symm
  let ok := checkAll (compatibleBits p u) (indices b)
  let r := paddedDensity a z
  let l := paddedSide a p (f.symm ∘ Sum.inl) z
  let t := paddedSide a u (f.symm ∘ Sum.inr) z
  ⟨ok.value && (r.value && (l.value && t.value)),ok.gates+r.gates+l.gates+t.gates+3⟩

def joinPrice (b n k m j : ℕ) :=
  let d := slotDepth b b (m+j)
  b*5 + paddedCost (b+(m+j)) d + sideCost (b+m) (fieldWidth b n m) d +
    sideCost (b+j) (fieldWidth b k j) d + 3

theorem compatibleBits_gates {b n k m j : ℕ} (p : Canon.Pins b n m) (u : Canon.Pins b k j) :
    (checkAll (compatibleBits p u) (indices b)).gates = b*5 := by
  rw [checkAll_gates (compatibleBits p u) (indices b) 4 (fun _ => rfl),indices,List.length_ofFn]

theorem joinGate_gates (b n k m j : ℕ) (x : Bus (rowWidth b n m)) (y : Bus (rowWidth b k j))
    (z : Fin (b+(m+j)) → Bus (slotDepth b b (m+j))) :
    (joinGate b n k m j x y z).gates = joinPrice b n k m j := by
  simp only [joinGate,compatibleBits_gates,paddedDensity_gates,paddedSide_gates,joinPrice]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.insertGate_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.compatibleBits_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.joinGate_gates
