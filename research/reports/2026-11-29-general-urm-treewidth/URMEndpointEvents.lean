import URMPreorderVisits
import URMPreorderInterior

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Endpoints
open URMTreewidth
open Forest.Stream.Returns (Head)
variable {b d : ℕ}

def bits (e : Bus d × Bus d) := List.ofFn e.1 ++ List.ofFn e.2
def stream (ps : List (Bus d × Bus d)) := ps.flatMap bits

theorem bits_length (e : Bus d × Bus d) : (bits e).length = d+d := by
  simp only [bits,List.length_append,List.length_ofFn]

theorem stream_length (ps : List (Bus d × Bus d)) :
    (stream ps).length = ps.length*(d+d) := by
  induction ps with
  | nil => simp [stream]
  | cons e ps ih =>
    simp only [stream,List.flatMap_cons,List.length_append,bits_length,List.length_cons,
      Nat.succ_mul] at ih ⊢
    omega

/-- Project the two name registers of the edge case of step.
The header and the register values are shared with that case.
There is no sort or reorientation at this point. -/
def packet (d : ℕ) : Head → List Bool
  | ⟨true::true::xs,f⟩ =>
    let x := Preorder.name d ⟨xs,true::true::f⟩
    let y := Preorder.name d x.2
    bits (x.1,y.1)
  | _ => []

/-- At every edge dispatch the extra writes are exactly the
name bits already sent to the reversed outline. This identity
specifies the shared data. It does not schedule fan-out wires. -/
theorem shared (r : Bank b d) (xs f dst : List Bool) (s : Head) (p w : ℕ) :
    let h : Head := ⟨true::true::xs,f⟩
    let v : Cursor b d := ⟨some r,h,dst,s,p⟩
    ∃ rest, (cycle b d (encode v w)).out = (packet d h).reverse ++ rest := by
  intro h v
  rw [cycle_eq]
  simp only [v,h,encode,step,packet,send_eq,bits,List.reverse_append,List.append_assoc]
  exact ⟨_,rfl⟩

def events : ℕ → Cursor b d → List Bool
  | 0, _ => []
  | i+1, v => packet d v.input ++ events i (step v)

theorem events_add (i j : ℕ) (v : Cursor b d) :
    events (i+j) v = events i v ++ events j (run i v) := by
  induction i generalizing v with
  | zero => simp only [events,run,zero_add,List.nil_append]
  | succ i ih =>
    rw [Nat.succ_add,events,events,run,ih,List.append_assoc]

theorem events_prefix (c : NiceTD (Bus d)) (r : Bank (b+1) d)
    (xs f dst s g : List Bool) (p : ℕ) :
    events c.nodeCount ⟨some r,⟨treeBits c ++ xs,f⟩,dst,⟨s,g⟩,p⟩ =
      stream (Dense.endpoints c) := by
  induction c generalizing r xs f dst s g p with
  | leaf => rfl
  | introV _ c ih | forgetV _ c ih | introE _ _ c ih =>
    simp only [NiceTD.nodeCount,events,treeBits,List.cons_append,List.append_assoc,
      packet,step,name_eq,ih,Dense.endpoints,List.nil_append]
    <;> rfl
  | join l u il iu =>
    rw [NiceTD.nodeCount,events,events_add]
    simp only [treeBits,List.cons_append,List.append_assoc,packet,step,save_eq,il,
      run_prefix,resume_frame,iu,Dense.endpoints,List.nil_append]
    simp only [stream,List.flatMap_append]

theorem stream_le (c : NiceTD (Bus d)) :
    (stream (Dense.endpoints c)).length ≤ (treeBits c).length := by
  induction c <;>
    simp only [treeBits,Dense.endpoints,stream,List.flatMap_cons,List.flatMap_nil,
      List.flatMap_append,bits_length,List.length_cons,List.length_nil,List.length_append,
      List.length_ofFn] at * <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Endpoints
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Endpoints.bits_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Endpoints.stream_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Endpoints.events_add
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Endpoints.events_prefix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Endpoints.stream_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.Endpoints.shared
