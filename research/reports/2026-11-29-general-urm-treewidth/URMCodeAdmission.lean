import URMCodeRestriction
import URMForestSlots
import URMVisits

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
open Finset KeyBits
variable {b n k m j : ℕ} (s : Row b n m) (t : Row b k j)

/-- The fixed point and child tests share a single set of pin wires. -/
def insertTest (z : Fin (b+(m+1)) → Bus (slotDepth b b (m+1))) : Output Bool :=
  let d := slotDepth b b (m+1)
  let bus := pinBus s.1 (insertion m) z
  let r := density s.1 (insertion m) d bus
  let l := restriction s.1 s some d bus
  ⟨r.value && l.value,r.gates+l.gates+1⟩

def insertPrice :=
  let d := slotDepth b b (m+1)
  densityCost (Fintype.card (Introduce.Domain s)) d +
    restrictionCost (Fintype.card (Pins s.1 (Fin m))) (fieldWidth b n m) d + 1

theorem insert_room : Fintype.card (Introduce.Domain s) < 2^slotDepth b b (m+1) := by
  apply lt_of_le_of_lt _ (fits_word b b (m+1))
  rw [Introduce.Domain,Pins,Fintype.card_sum,Fintype.card_option,Fintype.card_fin]
  exact Nat.add_le_add_right (pins_bound s.1) _

theorem insertTest_iff (c : Code (Introduce.Domain s)) :
    (insertTest s (fields s.1 (insertion m) (slotDepth b b (m+1)) c)).value = true ↔
      c ∈ Introduce.cells s := by
  simp only [insertTest,pinBus_fields,Bool.and_eq_true,density_iff s.1 (insertion m) (insert_room s),
    restriction_iff s.1 s some (insert_room s),Introduce.cells,mem_filter,mem_univ,true_and]

theorem insertTest_gates (z : Fin (b+(m+1)) → Bus (slotDepth b b (m+1))) :
    (insertTest s z).gates = insertPrice s := by
  simp only [insertTest,density_price,restriction_gates,insertPrice]

def insertList :=
  sweep s.1 (insertion m) (Introduce.cells s) (insertTest s) (insertTest_iff s)
    (insert_room s)

def insertCharge :=
  clockCost (b+(m+1)) (slotDepth b b (m+1)) (Fintype.card (Code (Introduce.Domain s))) +
    Fintype.card (Code (Introduce.Domain s)) * insertPrice s

def insertTraffic :=
  streamTraffic (b+(m+1)) (slotDepth b b (m+1))
    (Fintype.card (Code (Introduce.Domain s))) (Introduce.cells s).card

def insertControl :=
  controlCost (Fintype.card (Code (Introduce.Domain s))) (Introduce.cells s).card

theorem insertList_eq :
    insertList s = ⟨insertCodes s,insertCharge s,insertTraffic s,insertControl s⟩ :=
  sweep_eq s.1 (insertion m) (Introduce.cells s) (insertTest s) (insertTest_iff s)
    (insert_room s) (insertPrice s) (insertTest_gates s)

abbrev Joint (a : Fin b → Bool) (m j : ℕ) := Pins a (Fin m ⊕ Fin j)

/-- All four tests run even if the first slot exposes a conflict.
The right child's restrictions use the left activity mask. -/
def joinTest (z : Fin (b+(m+j)) → Bus (slotDepth b b (m+j))) : Output Bool :=
  let d := slotDepth b b (m+j)
  let a := checkAll (compatibleAt s t) (indices b)
  let bus := pinBus s.1 (finSumFinEquiv.symm : Fin (m+j) ≃ (Fin m ⊕ Fin j)) z
  let r := density s.1 finSumFinEquiv.symm d bus
  let l := restriction s.1 s Sum.inl d bus
  let u := restriction s.1 t Sum.inr d bus
  ⟨a.value && (r.value && (l.value && u.value)),a.gates+r.gates+l.gates+u.gates+3⟩

def joinPrice (k j : ℕ) :=
  let d := slotDepth b b (m+j)
  b*5 + densityCost (Fintype.card (Joint s.1 m j)) d +
    restrictionCost (Fintype.card (Pins s.1 (Fin m))) (fieldWidth b n m) d +
    restrictionCost (Fintype.card (Pins s.1 (Fin j))) (fieldWidth b k j) d + 3

theorem join_room (j : ℕ) :
    Fintype.card (Joint s.1 m j) < 2^slotDepth b b (m+j) := by
  apply lt_of_le_of_lt _ (fits_word b b (m+j))
  rw [Joint,Pins,Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  exact Nat.add_le_add_right (pins_bound s.1) _

theorem joinTest_iff (c : Code (Joint s.1 m j)) :
    (joinTest s t (fields s.1 finSumFinEquiv.symm (slotDepth b b (m+j)) c)).value = true ↔
      c ∈ RowJoin.orders s t := by
  simp only [joinTest,pinBus_fields,Bool.and_eq_true,compatible_iff,
    density_iff s.1 finSumFinEquiv.symm (join_room s j),
    restriction_iff s.1 s Sum.inl (join_room s j),restriction_iff s.1 t Sum.inr (join_room s j),
    RowJoin.orders,joinCells,mem_filter,mem_univ,true_and]

theorem joinTest_gates (z : Fin (b+(m+j)) → Bus (slotDepth b b (m+j))) :
    (joinTest s t z).gates = joinPrice s k j := by
  simp only [joinTest,compatible_gates,density_price,restriction_gates,joinPrice]

def joinList :=
  sweep s.1 finSumFinEquiv.symm (RowJoin.orders s t) (joinTest s t) (joinTest_iff s t)
    (join_room s j)

def joinCharge :=
  clockCost (b+(m+j)) (slotDepth b b (m+j)) (joinVisits s t) +
    joinVisits s t * joinPrice s k j

def joinTraffic :=
  streamTraffic (b+(m+j)) (slotDepth b b (m+j)) (joinVisits s t) (RowJoin.orders s t).card

def joinControl := controlCost (joinVisits s t) (RowJoin.orders s t).card

theorem joinList_eq :
    joinList s t = ⟨joinCodes s t,joinCharge s t,joinTraffic s t,joinControl s t⟩ :=
  sweep_eq s.1 finSumFinEquiv.symm (RowJoin.orders s t) (joinTest s t) (joinTest_iff s t)
    (join_room s j) (joinPrice s k j) (joinTest_gates s t)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.insert_room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.insertTest_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.insertTest_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.insertList_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.join_room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.joinTest_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.joinTest_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.joinList_eq
