import URMStreamMarkHead
import URMStreamMarkFields

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks.Head
open KeyBits Sequential
variable {α : Type} {f : Marks.Field α}

theorem save_counts (s l r : List Bool) :
    (save s l).1.rest = (save s r).1.rest ∧
    (save s l).1.reads = (save s r).1.reads ∧ (save s l).2 = (save s r).2 := by
  induction s generalizing l r with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x s ih =>
    cases x with
    | false => exact ⟨rfl,rfl,rfl⟩
    | true =>
      have h := ih (true::l) (true::r)
      simp only [save,h.1,h.2.1,h.2.2] <;> exact ⟨rfl,rfl,rfl⟩

/-- Reserve a stop, fill the unary stack, then execute the pop
loop on that same tape, including any bits left by previous calls. -/
def runList (d : Device f) (l r s : List Bool) : Trip (List α) :=
  let a := fill s (false::l) r.tail
  let z := pop d a.1.1.value a.2 a.1.1.rest
  let v := z.result
  ⟨⟨⟨v.value.value,v.value.rest,a.1.1.reads+v.value.reads⟩,
      v.gates,a.1.2+1+v.traffic,a.1.1.reads+v.control⟩,
    z.left,z.right,a.1.2+1+z.moves⟩

theorem runList_eq (d : Device f) (l r s : List Bool) :
    let a := runList d l r s
    a.result = batch f s ∧ a.left = l ∧ a.moves = (batch f s).traffic := by
  obtain ⟨j,h⟩ := saved_shape s
  have shape (xs : List Bool) : (save s (false::xs)).1.value = tag j xs := by
    simpa only [zero_add,tag] using h 0 xs
  have same (xs : List Bool) :
      (save s (false::xs)).1.rest = (save s [false]).1.rest ∧
      (save s (false::xs)).1.reads = (save s [false]).1.reads ∧
      (save s (false::xs)).2 = (save s [false]).2 := by
    exact save_counts s (false::xs) [false]
  have z := pop_eq d j l (fill s (false::l) r.tail).2 (save s [false]).1.rest
  simp only [runList,batch,fill_eq,shape,(same l).1,(same l).2.1,(same l).2.2,
    z.1,z.2.1,z.2.2] <;> exact ⟨rfl,rfl,rfl⟩

def nested (d : Device f) : Device (batch f) where
  run := runList d
  agrees l r s := (runList_eq d l r s).1
  restores l r s := (runList_eq d l r s).2.1
  steps l r s := (runList_eq d l r s).2.2

/-- Count head moves in addition to read and write transfers.
The caller may reuse dirty scratch between any two complete fields. -/
def drive (d : Device f) (l r s : List Bool) : Tally (Readout α) :=
  let a := d.run l r s
  let z := a.result
  ⟨z.value,z.gates,z.traffic+a.moves,z.control⟩

theorem drive_eq (d : Device f) (l r s : List Bool) :
    drive d l r s =
      ⟨(f s).value,(f s).gates,(f s).traffic+(f s).traffic,(f s).control⟩ := by
  simp only [drive,Device.agrees,Device.steps]

def payloads (b : ℕ) : Device (batch (payloadReader b)) :=
  nested (direct (payloadReader b) (fun _ => rfl))

def actions (w n m : ℕ) : Device (batch (action w n m)) :=
  nested (direct (action w n m) (fun _ => rfl))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks.Head
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks.Head.save_counts
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks.Head.runList_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Marks.Head.drive_eq
