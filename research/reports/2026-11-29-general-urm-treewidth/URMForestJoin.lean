import URMForestUnary
import URMProducerLayers

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open RowJoin KeyBits.Canon Linker.Producer
variable {b n k m j : ℕ} (s : Row b n m) (t : Row b k j)

theorem join_le (c : ↥(orders s t)) (i : Fin (m+j)) :
    (ofLex (RowJoin.weights s t c i)).1 ≤ b+(m+j) := by
  have cap : Fintype.card (Summary.Bits.Pins s.1 (Fin m ⊕ Fin j)) ≤ b+(m+j) := by
    rw [Summary.Bits.Pins,Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    exact Nat.add_le_add_right (pins_bound s.1) _
  exact (Nat.le_of_lt_succ (c.val (.inr (finSumFinEquiv.symm i))).isLt).trans cap

def joinTrial (c : ↥(orders s t)) :=
  slots s.1 (unionCover (Summary.Bits.decode s) (Summary.Bits.decode t))
    (RowJoin.rank s t c) (RowJoin.weights s t c) (RowJoin.ends s t) (terminals n k s.1) (join_le s t c)

theorem joinTrial_eq (c : ↥(orders s t)) :
    joinTrial s t c = ⟨RowJoin.combine s t c,slotPrice b (b+(n+k)) (m+j)⟩ := by
  unfold joinTrial
  rw [slots_eq] <;> rfl

theorem codes_le : (joinCodes s t).length ≤ joinVisits s t := by
  let f : Fin (m+j) ≃ (Fin m ⊕ Fin j) := finSumFinEquiv.symm
  have eq := (enumeration s.1 f f.surjective (orders s t)).2.2
  exact eq.le.trans (Finset.card_le_univ (orders s t))

/-- Retain every successful position, even if two entries are equal.
The scan charge includes the rejected orders. -/
def joinBatch (w d r : ℕ) (a c : State b) :=
  let trials := (joinCodes a.2.2 c.2.2).map (joinTrial a.2.2 c.2.2)
  let xs := (trials.filterMap Output.value).map (rawFinish 0 (1 : Word r))
  (⟨fixedGroup w d (joinVisits a.2.2 c.2.2) xs,(trials.map Output.gates).sum⟩ :
    Output (BranchGroup b (Actions w d r)))

def joinPrice (a c : State b) :=
  (joinCodes a.2.2 c.2.2).length * slotPrice b (b+(a.1+c.1)) (a.2.1+c.2.1)

theorem joinBatch_eq (w d r : ℕ) (a c : State b) :
    joinBatch w d r a c = ⟨joinGroup w d r a c,joinPrice a c⟩ := by
  have data (xs : List ↥(orders a.2.2 c.2.2)) :
      (xs.map (joinTrial a.2.2 c.2.2)).filterMap Output.value =
        xs.filterMap (RowJoin.combine a.2.2 c.2.2) ∧
      ((xs.map (joinTrial a.2.2 c.2.2)).map Output.gates).sum =
        xs.length * slotPrice b (b+(a.1+c.1)) (a.2.1+c.2.1) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      constructor
      · simp only [List.map_cons,joinTrial_eq,List.filterMap_cons,ih.1]
      · simp only [List.map_cons,joinTrial_eq,List.sum_cons,List.length_cons,
          Nat.succ_mul,ih.2,Nat.add_comm]
  have h := data (joinCodes a.2.2 c.2.2)
  simp only [joinBatch,h.1,h.2,joinGroup,rawJoin,joinPrice]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.join_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.joinTrial_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.codes_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.joinBatch_eq
