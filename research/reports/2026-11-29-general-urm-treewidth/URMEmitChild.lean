import URMEmitMotion
import URMCodeAdmission

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit

open KeyBits Routing
variable {b n k m j : ℕ} (s : Row b n m) (t : Row b k j)

/-- Run the staged compatibility test once on the loaded pair.
The original transfer count remains in the outgoing tally. -/
def child : Tally (List Bool) × Checked :=
  let z := concatenate ((rowField b n m).bits s) ((rowField b k j).bits t)
  let r := loadChild z []
  let u := stagedRows b n k m j r.word
  (addTraffic (r.writes+r.reads) u.1,u.2)

theorem child_eq : (child s t).1 = joinInput s t := by
  simp only [child,admission_eq,joinInput,useChild]

theorem child_bound :
    (child s t).2.work ≤ 168*b+12 ∧ (child s t).2.work ≤ 34*joinCharge s t := by
  let z := concatenate ((rowField b n m).bits s) ((rowField b k j).bits t)
  have cost : (child s t).2.work ≤ 168*b+12 ∧
      (child s t).2.work ≤ 34*(child s t).1.gates :=
    admission_bound b n k m j (loadChild z []).word
  have same : (joinInput s t).gates = joinCharge s t := by
    have h := congrArg Tally.gates (joinList_eq s t)
    exact h
  rw [child_eq,same] at cost
  exact cost

theorem child_ready :
    AdmittedTape s.1 finSumFinEquiv.symm (RowJoin.orders s t)
      (slotDepth b b (m+j)) (child s t).1.value := by
  rw [child_eq]
  exact source_ok s.1 finSumFinEquiv.symm (RowJoin.orders s t) (joinTest s t) (joinTest_iff s t)
    (join_room s j) _ _ (joinInput_eq s t (join_room s j))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.child_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.child_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.child_ready
