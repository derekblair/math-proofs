import URMAllocationUpdate

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation
open KeyBits Routing

/-- Prepend a unary slot number, counting one probe for each address
bit inspected. The zero-length case is only a total fallback. -/
def putSlot : (b : ℕ) → Bus b → List Bool → List Bool × ℕ
  | 0, _, xs => (false::xs,0)
  | b+1, a, xs =>
    if a 0 then (false::xs,1)
    else
      let z := putSlot b (fun i => a i.succ) xs
      (true::z.1,z.2+1)

theorem put_hot {b : ℕ} (i : Fin b) (xs : List Bool) :
    putSlot b (hot i) xs = (tag i.val xs,i.val+1) := by
  induction b with
  | zero => exact Fin.elim0 i
  | succ b ih =>
    cases i using Fin.cases
    · simp [putSlot,hot,tag]
    · rename_i i
      have eq : (fun j : Fin b => hot i.succ j.succ) = hot i := by
        funext j
        simp [hot]
      have miss : hot i.succ 0 ≠ true := by simp [hot]
      rw [putSlot,if_neg miss]
      simp only [eq,ih,Fin.val_succ,tag]

theorem put_bound (b : ℕ) (a : Bus b) (xs : List Bool) : (putSlot b a xs).2 ≤ b := by
  induction b with
  | zero => exact le_rfl
  | succ b ih =>
    rw [putSlot]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (ih (fun i => a i.succ))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.put_hot
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.put_bound
