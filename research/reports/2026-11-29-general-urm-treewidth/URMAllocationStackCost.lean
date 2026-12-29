import URMAllocationStack
import URMAllocationBudget

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Stamp
open URMTreewidth Dense
open Forest.Stream.Returns (Head)
variable {b d : ℕ}

theorem writeTree_eq (c : NiceTD (Bus d)) (r : Bank b d) (h : Head) :
    let y := translate c r
    writeTree c r h =
      ⟨placed y.bits h,y.gates+4*y.probes+2*y.bits.length+calls c⟩ := by
  induction c generalizing r h with
  | leaf => simp only [writeTree,send_eq,translate,calls,List.length_cons,List.length_nil] <;> rfl
  | introV _ c ih | forgetV _ c ih | introE _ _ c ih =>
    simp only [writeTree,translate,ih,calls,send_eq,address_eq,billed,placed_append,
      tag_eq,List.append_nil,List.cons_append,List.nil_append,List.append_assoc,
      List.length_append,List.length_cons,List.length_nil]
    congr 1 <;> omega
  | join l c il ic =>
    simp only [writeTree,translate,il,ic,calls,send_eq,billed,placed_append,
      List.cons_append,List.nil_append,List.length_append,List.length_cons,List.length_nil]
    congr 1 <;> omega

/-- Writing a bit pops at most one stale cell. The destination
therefore retains the larger of its old extent and final live size. -/
theorem writeTree_space (c : NiceTD (Bus d)) (r : Bank b d) (h : Head) :
    let out := (writeTree c r h).dest
    out.live.length+out.free.length = h.live.length + max h.free.length (translate c r).bits.length := by
  simp only [writeTree_eq,placed,List.length_append,List.length_drop]
  omega

/-- Count the additional address probes and writes beyond the
one unit per probe already included in the allocation invoice. -/
def increment (c : NiceTD (Bus d)) (r : Bank b d) :=
  let y := translate c r
  3*y.probes + 2*y.bits.length + calls c

theorem increment_le (c : NiceTD (Bus d)) (r : Bank b d) :
    increment c r ≤ 3*((translate c r).probes + (translate c r).bits.length) := by
  have h := calls_le c r
  unfold increment
  omega

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem increment_root (valid : td.RootValid G t) :
    increment (named td) (blank (t+1) (vertexLog V+1)) ≤ 3*overheadCost t td := by
  refine (increment_le _ _).trans ?_
  rw [translate_root valid]
  unfold overheadCost
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Stamp
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Stamp.writeTree_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Stamp.writeTree_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Stamp.increment_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Stamp.increment_root
