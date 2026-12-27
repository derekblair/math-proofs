import URMCodePayload
import URMVisits

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
open Finset KeyBits
variable {b n k m j : ℕ} (s : Row b n m) (t : Row b k j)

def insertTest := insertGate b n m ((rowField b n m).bits s)

theorem insert_room : Fintype.card (Introduce.Domain s) < 2^slotDepth b b (m+1) :=
  pin_capacity s.1 (insertion m) (fits_word b b (m+1))

theorem insertTest_code (z : Fin (b+(m+1)) → Bus (slotDepth b b (m+1)))
    (c : Code (Introduce.Domain s))
    (hz : pinBus s.1 (insertion m) z = pinDigits (slotDepth b b (m+1)) c) :
    (insertTest s z).value = true ↔ c ∈ Introduce.cells s := by
  have size := fits_word b b (m+1)
  simp only [insertTest,insertGate,Canon.parse_row,Bool.and_eq_true]
  change (paddedDensity s.1 z).value = true ∧
    (paddedSide s.1 (Canon.pins s) ((insertion m).symm ∘ some) z).value = true ↔ _
  rw [paddedDensity_code s.1 (insertion m) size z c hz,
    paddedSide_iff s.1 (insertion m) some s size z c hz]
  simp only [Introduce.cells,mem_filter,mem_univ,true_and]

theorem insertTest_iff (c : Code (Introduce.Domain s)) :
    (insertTest s (fields s.1 (insertion m) (slotDepth b b (m+1)) c)).value = true ↔
      c ∈ Introduce.cells s :=
  insertTest_code s _ c (pinBus_fields s.1 (insertion m) _ c)

theorem insertTest_gates (z : Fin (b+(m+1)) → Bus (slotDepth b b (m+1))) :
    (insertTest s z).gates = insertPrice b n m :=
  insertGate_gates b n m ((rowField b n m).bits s) z

def insertList :=
  consume s.1 (insertion m) (Introduce.cells s) (insert_room s) (insertInput s)
    (source_ok s.1 (insertion m) (Introduce.cells s) (insertTest s) (insertTest_iff s)
      (insert_room s) _ _ (insertInput_eq s (insert_room s)))

def insertCharge :=
  clockCost (b+(m+1)) (slotDepth b b (m+1)) (Fintype.card (Code (Introduce.Domain s))) +
    Fintype.card (Code (Introduce.Domain s)) * insertPrice b n m

def insertTraffic :=
  (rowWidth b n m + rowWidth b n m) +
    streamTraffic (b+(m+1)) (slotDepth b b (m+1))
      (Fintype.card (Code (Introduce.Domain s))) (Introduce.cells s).card

def insertControl :=
  controlCost (Fintype.card (Code (Introduce.Domain s))) (Introduce.cells s).card

theorem insertList_eq :
    insertList s = ⟨insertCodes s,insertCharge s,insertTraffic s,insertControl s⟩ := by
  rw [insertList,consume_eq s.1 (insertion m) (Introduce.cells s) (insertTest s) (insertTest_iff s)
    (insert_room s) _ _ (insertInput_eq s (insert_room s)),
    sweep_eq s.1 (insertion m) (Introduce.cells s) (insertTest s) (insertTest_iff s)
      (insert_room s) (insertPrice b n m) (insertTest_gates s)] <;> rfl

abbrev Joint (a : Fin b → Bool) (m j : ℕ) := Pins a (Fin m ⊕ Fin j)

def joinTest := joinGate b n k m j ((rowField b n m).bits s) ((rowField b k j).bits t)

theorem join_room (j : ℕ) :
    Fintype.card (Joint s.1 m j) < 2^slotDepth b b (m+j) :=
  pin_capacity s.1 (finSumFinEquiv.symm : Fin (m+j) ≃ (Fin m ⊕ Fin j)) (fits_word b b (m+j))

theorem joinTest_code (z : Fin (b+(m+j)) → Bus (slotDepth b b (m+j)))
    (c : Code (Joint s.1 m j))
    (hz : pinBus s.1 finSumFinEquiv.symm z = pinDigits (slotDepth b b (m+j)) c) :
    (joinTest s t z).value = true ↔ c ∈ RowJoin.orders s t := by
  let f : Fin (m+j) ≃ (Fin m ⊕ Fin j) := finSumFinEquiv.symm
  have size := fits_word b b (m+j)
  simp only [joinTest,joinGate,Canon.parse_row,Bool.and_eq_true]
  change (checkAll (compatibleAt s t) (indices b)).value = true ∧
    (paddedDensity s.1 z).value = true ∧
    (paddedSide s.1 (Canon.pins s) (f.symm ∘ Sum.inl) z).value = true ∧
    (paddedSide s.1 (Canon.pins t) (f.symm ∘ Sum.inr) z).value = true ↔ _
  rw [compatible_iff,paddedDensity_code s.1 f size z c hz,
    paddedSide_iff s.1 f Sum.inl s size z c hz,paddedSide_iff s.1 f Sum.inr t size z c hz]
  simp only [RowJoin.orders,joinCells,mem_filter,mem_univ,true_and]

theorem joinTest_iff (c : Code (Joint s.1 m j)) :
    (joinTest s t (fields s.1 finSumFinEquiv.symm (slotDepth b b (m+j)) c)).value = true ↔
      c ∈ RowJoin.orders s t :=
  joinTest_code s t _ c (pinBus_fields s.1 finSumFinEquiv.symm _ c)

theorem joinTest_gates (z : Fin (b+(m+j)) → Bus (slotDepth b b (m+j))) :
    (joinTest s t z).gates = joinPrice b n k m j :=
  joinGate_gates b n k m j ((rowField b n m).bits s) ((rowField b k j).bits t) z

def joinList :=
  consume s.1 finSumFinEquiv.symm (RowJoin.orders s t) (join_room s j) (joinInput s t)
    (source_ok s.1 finSumFinEquiv.symm (RowJoin.orders s t) (joinTest s t) (joinTest_iff s t)
      (join_room s j) _ _ (joinInput_eq s t (join_room s j)))

def joinCharge :=
  clockCost (b+(m+j)) (slotDepth b b (m+j)) (joinVisits s t) +
    joinVisits s t * joinPrice b n k m j

def joinTraffic :=
  (jointWidth b n k m j + jointWidth b n k m j) +
    streamTraffic (b+(m+j)) (slotDepth b b (m+j)) (joinVisits s t) (RowJoin.orders s t).card

def joinControl := controlCost (joinVisits s t) (RowJoin.orders s t).card

theorem joinList_eq :
    joinList s t = ⟨joinCodes s t,joinCharge s t,joinTraffic s t,joinControl s t⟩ := by
  rw [joinList,consume_eq s.1 finSumFinEquiv.symm (RowJoin.orders s t) (joinTest s t) (joinTest_iff s t)
    (join_room s j) _ _ (joinInput_eq s t (join_room s j)),
    sweep_eq s.1 finSumFinEquiv.symm (RowJoin.orders s t) (joinTest s t) (joinTest_iff s t)
      (join_room s j) (joinPrice b n k m j) (joinTest_gates s t)] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.insert_room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.insertTest_code
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.insertTest_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.insertTest_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.insertList_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.join_room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.joinTest_code
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.joinTest_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.joinTest_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.joinList_eq
