import URMFeedNest
import URMTableLive

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak
open Sequential.Serial.Memory
open KeyBits
variable {b : ℕ}

/-- Allow the reversed capture, restored key, assembled tapes, all
returned memory tapes and both delivered copies to coexist. Some are
the same bits. This is an interface bound for Frame.transfer. -/
def copyCells (k : List Bool) :=
  let a := Frame.assemble k
  let z := Sequential.Serial.Memory.run a.blank a.writes
  let p := Frame.transfer k
  k.reverse.length+k.length+a.cursor.length+a.writes.length+a.reads.length+a.blank.length+
    z.memory.length+z.saved.length+z.answers.length+p.first.length+p.second.length

theorem copyCells_eq (k : List Bool) :
    copyCells k = k.length*k.length+14*k.length := by
  have count := Frame.ramp_eq 0 k.length
  rw [mul_zero,zero_mul,zero_add] at count
  have cmds := (Frame.storage k).2.2
  simp only [Frame.assemble_eq] at cmds
  simp only [copyCells,Frame.assemble_eq,Sequential.Serial.Memory.run_eq (Frame.schedule_trace k),
    Frame.transfer_eq,List.length_reverse,Frame.marks,List.length_replicate,List.length_nil,
    List.length_append]
  omega

def copyLimit (b : ℕ) := keyWidth b*keyWidth b+14*keyWidth b

theorem copyCells_le (u : Program.State b) (hu : Good u) :
    copyCells (encodeKey u) ≤ copyLimit b := by
  have h := key_length u hu
  rw [copyCells_eq,copyLimit]
  exact Nat.add_le_add (Nat.mul_le_mul h h) (Nat.mul_le_mul_left 14 h)

/-- Follow Frame.turn on its actual tapes and deposited keys. At each
row the source and destination together occupy the same number of
live cells before and after the deposit. Add the output slots and
the client observation. The stop still pays for parked tapes. -/
def passCut (park : ℕ) (client : List Bool → ℕ) :
    List Bool → List Bool → List Bool → ℕ
  | bs, [], dst => bs.length+dst.length+park
  | bs, false::xs, dst => bs.length+(false::xs).length+dst.length+park
  | bs, true::xs, dst =>
    let y := Frame.invoke bs xs
    let z := y.2
    let here := bs.length+(true::xs).length+dst.length+y.1.length+copyCells z.key+client z.key
    max here (passCut park client y.1 z.rest (Sequential.emit dst (true::z.copy)).1)
termination_by _ xs _ => xs.length
decreasing_by exact Frame.invoke_shorter bs xs

theorem passCut_le (park r : ℕ) (client : List Bool → ℕ) (us : List (Program.State b))
    (good : ∀ u ∈ us, Good u) (parked : park ≤ r)
    (visit : ∀ u ∈ us, client (encodeKey u) ≤ r) (xs dst : List Bool) :
    passCut park client (Frame.marks b) (TableTape.pack us ++ xs) dst ≤
      (TableTape.pack us ++ xs).length+dst.length+2*b+copyLimit b+r := by
  have size : (Frame.marks b).length = b := List.length_replicate
  induction us generalizing dst with
  | nil =>
    simp only [TableTape.pack,List.cons_append,passCut,size]
    omega
  | cons u us ih =>
    have hu := good u (by simp)
    have pay := copyCells_le u hu
    have now := visit u (by simp)
    have tail := ih (fun v h => good v (List.mem_cons_of_mem _ h))
      (fun v h => visit v (List.mem_cons_of_mem _ h)) (true::(encodeKey u ++ dst))
    rw [TableTape.pack,List.cons_append,List.append_assoc,passCut,
      Frame.invoke_key u (TableTape.Child.label_good u hu)]
    simp only [Sequential.emit_spec,List.cons_append,size,List.length_cons,
      List.length_append] at tail ⊢
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.copyCells_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.copyCells_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.Feed.Peak.passCut_le
