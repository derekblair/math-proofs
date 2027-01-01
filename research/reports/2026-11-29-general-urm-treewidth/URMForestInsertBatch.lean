import URMForestGroups
import URMForestActivate
import URMHistorySize

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Linker Linker.Producer KeyBits.Canon URMChoice
variable {b : ℕ}

/-- Charge even if the slot was already active. The unchanged row
requires no new indices. Active candidates keep their code order. -/
def insertBatch (w n m : ℕ) (x : Fin b) (u : State b) :=
  let s := u.2.2
  let codes := CodeGen.insertList s
  let trials := codes.value.map (insertTrial s x)
  let xs : Rows (State b) (Word m) := if s.1 x then [] else
    (u,0,1) :: trials.map fun z => (⟨u.1,u.2.1,z.value⟩,0,1)
  (⟨fixedGroup w n (introVisits s) xs,
    codes.gates+(trials.map Output.gates).sum,codes.traffic,codes.control⟩ :
    Tally (BranchGroup b (Actions w n m)))

theorem insertBatch_eq (w n m : ℕ) (x : Fin b) (u : State b) :
    insertBatch w n m x u =
      ⟨addGroup w n m x u,
        CodeGen.insertCharge u.2.2 +
          (insertCodes u.2.2).length * rankPrice b u.2.1 (insertDepth b u.2.1),
        CodeGen.insertTraffic u.2.2,CodeGen.insertControl u.2.2⟩ := by
  have cost (cs : List ↥(Introduce.cells u.2.2)) :
      ((cs.map (insertTrial u.2.2 x)).map Output.gates).sum =
        cs.length * rankPrice b u.2.1 (insertDepth b u.2.1) := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons,insertTrial_eq,List.sum_cons,List.length_cons,
        Nat.succ_mul,ih,Nat.add_comm]
  simp only [insertBatch,CodeGen.insertList_eq,cost]
  simp only [addGroup,rawIntro,List.map_map,Function.comp_def,insertTrial_eq]

theorem insert_bound (w n m : ℕ) (x : Fin b) (u : State b) (h : Good u) :
    Within (insertBatch w n m x u) := by
  have visits : (insertCodes u.2.2).length ≤ introVisits u.2.2 := by
    simp only [insertCodes,enumerate_length,introVisits]
    exact (Finset.card_le_univ (Introduce.cells u.2.2)).trans (Nat.le_succ _)
  simp only [Within,VisitBudget,insertBatch_eq,addGroup,fixedGroup]
  refine ⟨?_,CodeGen.insert_traffic u.2.2 h.2.1 h.2.2.1,CodeGen.insert_control u.2.2⟩
  rw [visitLimit,mul_add]
  exact Nat.add_le_add (CodeGen.insert_bound u.2.2 h.2.1 h.2.2.1)
    (Nat.mul_le_mul visits (insertCost_le h.2.2.1))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.insertBatch_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.insert_bound
