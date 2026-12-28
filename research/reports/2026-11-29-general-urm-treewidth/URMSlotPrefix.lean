import URMSlotMachine

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Slots
open Stream.Returns (Head)
open Sequential.Serial.Memory.Frame (marks marks_succ)
open Sequential.Serial.Ribbon.Spindle (cells)
open KeyBits (tag tag_length)

def reading (xs f : List Bool) (n : ℕ) : Machine :=
  ⟨.read,⟨xs,f⟩,⟨tag n [],[]⟩,⟨marks n,[]⟩,⟨marks n,[]⟩⟩

def testing (x : Bool) (xs f : List Bool) (n : ℕ) : Machine :=
  ⟨.test x,⟨xs,x::f⟩,⟨tag n [],[]⟩,⟨marks (n+1),[]⟩,⟨marks (n+1),[]⟩⟩

def ready (xs f : List Bool) (n : ℕ) : Machine :=
  ⟨.done true,⟨xs,f⟩,⟨tag n [],[]⟩,⟨marks (n+1),[]⟩,⟨marks (n+1),[]⟩⟩

theorem issue (x : Bool) (xs f : List Bool) (n j p : ℕ) :
    run (reading (x::xs) f n) j p = run (testing x xs f n) (j+3) (p+7) := by
  let u : Machine := ⟨.left x,⟨xs,x::f⟩,⟨tag n [],[]⟩,⟨marks n,[]⟩,⟨marks n,[]⟩⟩
  let v : Machine := {u with pc := .right x, first := ⟨true::marks n,[]⟩}
  have a : tick (reading (x::xs) f n) = some (3,u) := rfl
  have b : tick u = some (2,v) := rfl
  have c : tick v = some (2,testing x xs f n) := by
    simp only [testing,marks_succ] <;> rfl
  rw [one a,one b,one c] <;> rfl

theorem advance (xs f : List Bool) (n j p : ℕ) :
    run (reading (true::xs) f n) j p = run (reading xs (true::f) (n+1)) (j+5) (p+10) := by
  let u : Machine := {testing true xs f n with pc := .extend}
  have a : tick (testing true xs f n) = some (1,u) := rfl
  have b : tick u = some (2,reading xs (true::f) (n+1)) := rfl
  rw [issue,one a,one b] <;> rfl

/-- The bit after the last one belongs to both clocks. It is also
the last bit inspected, independently of the following record. -/
theorem scan (t : ℕ) (xs f : List Bool) (n j p : ℕ) :
    run (reading (tag t xs) f n) j p =
      (ready xs ((tag t []).reverse ++ f) (n+t),j+5*t+4,p+10*t+8) := by
  induction t generalizing n j p f with
  | zero =>
    have a : tick (testing false xs f n) = some (1,ready xs (false::f) n) := rfl
    rw [tag,issue,one a,run] <;> rfl
  | succ t ih =>
    rw [tag,advance,ih]
    simp only [tag,List.reverse_cons,List.append_assoc,List.singleton_append,
      show n+1+t = n+t.succ by omega,
      show j+5+5*t+4 = j+5*t.succ+4 by omega,
      show p+10+10*t+8 = p+10*t.succ+8 by omega]

def splitInput (x : Head) := run (start x) 0 0

theorem split_eq (t : ℕ) (xs f : List Bool) :
    splitInput ⟨tag t xs,f⟩ =
      (ready xs ((tag t []).reverse ++ f) t,5*(t+1),10*(t+1)) := by
  have first : tick (start ⟨tag t xs,f⟩) = some (2,reading (tag t xs) f 0) := rfl
  rw [splitInput,one first,scan,zero_add t]
  rw [show 0+1+5*t+4 = 5*(t+1) by omega,show 0+2+10*t+8 = 10*(t+1) by omega]

/-- All four heads, including the untouched suffix, old free cells
and the entire vacated prefix, at any pause of the setup. -/
theorem split_space (t : ℕ) (xs f : List Bool) (i : ℕ) :
    room (pause i (start ⟨tag t xs,f⟩)) ≤ xs.length+f.length+4*(t+1) := by
  refine (room_le _ i 0 0).trans ?_
  change room (splitInput ⟨tag t xs,f⟩).1 ≤ _
  rw [split_eq]
  simp only [room,ready,cells,tag_length,marks,List.length_nil,List.length_append,
    List.length_reverse,List.length_replicate]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Slots
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Slots.issue
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Slots.advance
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Slots.scan
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Slots.split_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Slots.split_space
