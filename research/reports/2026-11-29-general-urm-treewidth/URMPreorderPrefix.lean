import URMPreorderStep

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder
open URMTreewidth
open Forest.Stream.OperandTape (vacate vacate_length)
variable {b d : ℕ}

/-- The following functions only describe a completed run. -/
def joins : NiceTD (Bus d) → ℕ
  | .leaf => 0
  | .introV _ c | .forgetV _ c | .introE _ _ c => joins c
  | .join l r => joins l + joins r + 1

def pending : NiceTD (Bus d) → ℕ
  | .leaf => 0
  | .introV _ c | .forgetV _ c | .introE _ _ c => pending c
  | .join l r => max (pending l+1) (pending r)

/-- The left child may consume free cells above the saved bank.
Its actual free side, extended by the popped frame, enters the right. -/
def stale : NiceTD (Bus d) → Bank b d → List Bool → List Bool
  | .leaf, _, g => g
  | .introV x c, r, g =>
    stale c (storeWord r (seek (matchesWord r x)).value (false,zero d)).value g
  | .forgetV x c, r, g =>
    stale c (storeWord r (seek (unused r)).value (true,x)).value g
  | .introE _ _ c, r, g => stale c r g
  | .join l u, r, g => stale u r (image r ++ stale l r (vacate (image r) g))

theorem pending_le (c : NiceTD (Bus d)) :
    pending c ≤ joins c ∧ joins c ≤ c.nodeCount := by
  induction c <;> simp only [pending,joins,NiceTD.nodeCount] <;> omega

theorem stale_length (c : NiceTD (Bus d)) (r : Bank b d) (g : List Bool) :
    (stale c r g).length = max g.length (pending c * width b d) := by
  induction c generalizing r g with
  | leaf => simp [stale,pending]
  | introV _ c ih | forgetV _ c ih | introE _ _ c ih =>
    simp only [stale,pending,ih]
  | join l u il iu =>
    simp only [stale,pending,iu,il,List.length_append,image_length,vacate_length]
    rcases le_total (pending l+1) (pending u) with h | h
    · rw [max_eq_right h]
      have hh := Nat.mul_le_mul_right (width b d) h
      rw [add_mul,one_mul] at hh
      omega
    · rw [max_eq_left h,add_mul,one_mul]
      have hh := Nat.mul_le_mul_right (width b d) h
      rw [add_mul,one_mul] at hh
      omega

def bill (c : NiceTD (Bus d)) (r : Bank b d) :=
  let y := translate c r
  2*(treeBits c).length + c.nodeCount + y.gates + 4*y.probes + 2*y.bits.length +
    Stamp.calls c + 5*(joins c * width b d)

/-- Read a prefix with an arbitrary stack below it. At the last
leaf of this prefix execute the caller's resume, including the
empty-stack test. No address persists across a child visit. -/
theorem run_prefix (c : NiceTD (Bus d)) (r : Bank (b+1) d)
    (xs f dst s g : List Bool) (p : ℕ) :
    run c.nodeCount ⟨some r,⟨treeBits c ++ xs,f⟩,dst,⟨s,g⟩,p⟩ =
      resume (b+1) d ⟨xs,(treeBits c).reverse ++ f⟩ ((translate c r).bits.reverse ++ dst)
        ⟨s,stale c r g⟩ (p+bill c r) := by
  induction c generalizing r xs f dst s g p with
  | leaf =>
    simp only [treeBits,NiceTD.nodeCount,run,step,translate,stale,bill,Stamp.calls,joins,
      List.cons_append,List.nil_append,List.reverse_cons,List.reverse_nil,List.length_cons,
      List.length_nil,zero_mul] <;> rfl
  | introV _ c ih | forgetV _ c ih | introE _ _ c ih =>
    simp only [NiceTD.nodeCount,run,treeBits,List.cons_append,List.append_assoc,step,
      name_eq,Bool.false_eq_true,if_false,if_pos (rfl : true = true),address_eq,send_eq,ih,
      stale,bill,Stamp.calls,joins,translate,Stamp.tag_eq,List.append_nil,
      List.reverse_cons,List.reverse_nil,List.reverse_append,List.singleton_append,List.nil_append,
      List.length_append,List.length_cons,List.length_nil,List.length_ofFn]
    congr 1 <;> omega
  | join l u il iu =>
    rw [NiceTD.nodeCount,run,run_add]
    simp only [treeBits,List.cons_append,List.append_assoc,step,save_eq,il,resume_frame,iu,
      stale,bill,NiceTD.nodeCount,Stamp.calls,joins,translate,List.reverse_cons,
      List.reverse_append,List.singleton_append,List.nil_append,List.length_append,
      List.length_cons,add_mul,one_mul]
    congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.pending_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.stale_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.run_prefix
