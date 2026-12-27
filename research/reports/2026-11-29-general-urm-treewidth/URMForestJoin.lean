import URMForestUnary
import URMCodeAllowance
import URMProducerLayers

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open RowJoin KeyBits.Canon Linker.Producer
variable {b n k m j : ℕ} (s : Row b n m) (t : Row b k j)

theorem code_le (c : ↥(orders s t)) (i : Summary.Bits.Pins s.1 (Fin m ⊕ Fin j)) :
    (c.val i).val ≤ b+(m+j) := by
  have cap : Fintype.card (Summary.Bits.Pins s.1 (Fin m ⊕ Fin j)) ≤ b+(m+j) := by
    rw [Summary.Bits.Pins,Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    exact Nat.add_le_add_right (pins_bound s.1) _
  exact (Nat.le_of_lt_succ (c.val i).isLt).trans cap

theorem join_le (c : ↥(orders s t)) (i : Fin (m+j)) :
    (ofLex (RowJoin.weights s t c i)).1 ≤ b+(m+j) :=
  code_le s t c (.inr (finSumFinEquiv.symm i))

theorem join_rank_le (c : ↥(orders s t)) (x : V b n k) :
    RowJoin.rank s t c x ≤ b+(m+j) := by
  unfold RowJoin.rank
  apply onBag_le
  intro i
  split
  next h => exact code_le s t c (.inl ⟨i,h⟩)
  next => exact Nat.zero_le _

def joinScan (c : ↥(orders s t)) (cover : Fin b → Bool) :=
  let d := slotDepth b (b+(n+k)) (m+j)
  let r := fun e : Fin (m+j) => (c.val (.inr (finSumFinEquiv.symm e))).val
  let sel := fun e : Fin (m+j) => RowJoin.flag s t (finSumFinEquiv.symm e)
  feed s.1 cover (RowJoin.rank s t c) (RowJoin.weights s t c)
    (RowJoin.ends s t) (terminals n k s.1) (copyWords d r sel)
    (copyWords_spec d r sel) (join_le s t c)

theorem joinScan_eq (c : ↥(orders s t)) (cover : Fin b → Bool) :
    joinScan s t c cover =
      ⟨scanSlots s.1 cover (RowJoin.rank s t c) (RowJoin.weights s t c)
        (RowJoin.ends s t) (terminals n k s.1),slotPrice b (b+(n+k)) (m+j) + (m+j)⟩ := by
  simp only [joinScan]
  rw [feed_eq,copyWords_gates]
  exact join_rank_le s t c

/-- One OR per bag slot, in addition to the occurrence words. This
starts with an admissible order and does not pay for finding it. -/
def joinTrial (c : ↥(orders s t)) :=
  let cover := fun i => s.2.1 i || t.2.1 i
  let z := joinScan s t c cover
  (⟨z.value,z.gates+b⟩ : Output (Option (URMForestLift.Reduction.Output.Entry b)))

theorem joinTrial_eq (c : ↥(orders s t)) :
    joinTrial s t c = ⟨RowJoin.combine s t c,joinCost b (b+(n+k)) (m+j)⟩ := by
  simp only [joinTrial,joinScan_eq,joinCost] <;> rfl

theorem codes_le : (joinCodes s t).length ≤ joinVisits s t := by
  let f : Fin (m+j) ≃ (Fin m ⊕ Fin j) := finSumFinEquiv.symm
  have eq := (enumeration s.1 f f.surjective (orders s t)).2.2
  exact eq.le.trans (Finset.card_le_univ (orders s t))

/-- Test every raw code. Charge scans for the codes passing admission,
including scans that reject. Equal outputs retain separate positions. -/
def joinBatch (w d r : ℕ) (a c : State b) :=
  let codes := CodeGen.joinList a.2.2 c.2.2
  let trials := codes.value.map (joinTrial a.2.2 c.2.2)
  let xs := (trials.filterMap Output.value).map (rawFinish 0 (1 : Word r))
  (⟨fixedGroup w d (joinVisits a.2.2 c.2.2) xs,
    codes.gates+(trials.map Output.gates).sum,codes.traffic,codes.control⟩ :
    Tally (BranchGroup b (Actions w d r)))

def joinPrice (a c : State b) :=
  CodeGen.joinCharge a.2.2 c.2.2 +
    (joinCodes a.2.2 c.2.2).length * joinCost b (b+(a.1+c.1)) (a.2.1+c.2.1)

theorem joinBatch_eq (w d r : ℕ) (a c : State b) :
    joinBatch w d r a c = ⟨joinGroup w d r a c,joinPrice a c,
      CodeGen.joinTraffic a.2.2 c.2.2,CodeGen.joinControl a.2.2 c.2.2⟩ := by
  have data (xs : List ↥(orders a.2.2 c.2.2)) :
      (xs.map (joinTrial a.2.2 c.2.2)).filterMap Output.value =
        xs.filterMap (RowJoin.combine a.2.2 c.2.2) ∧
      ((xs.map (joinTrial a.2.2 c.2.2)).map Output.gates).sum =
        xs.length * joinCost b (b+(a.1+c.1)) (a.2.1+c.2.1) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      constructor
      · simp only [List.map_cons,joinTrial_eq,List.filterMap_cons,ih.1]
      · simp only [List.map_cons,joinTrial_eq,List.sum_cons,List.length_cons,
          Nat.succ_mul,ih.2,Nat.add_comm]
  have h := data (joinCodes a.2.2 c.2.2)
  simp only [joinBatch,CodeGen.joinList_eq,h.1,h.2,joinGroup,rawJoin,joinPrice]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.code_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.join_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.join_rank_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.joinScan_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.joinTrial_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.codes_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.joinBatch_eq
