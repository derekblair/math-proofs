import URMRawSelect

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
variable {n m : ℕ}

/-- The socket timer has two flag positions before the key.
Split off a copy, remove those two marks and read the score
after the live bit. The residual source is the histogram. -/
def parts (socket xs : List Bool) : Strips :=
  let w := Spindle.read socket.tail.tail ⟨[],xs.tail⟩
  ⟨[xs.headD false],w.bits,w.head.src⟩

theorem parts_eq (x : Cell n m) :
    parts (marks (2+(n+1))) (record (cellLayout n m) x) = splitCell x := by
  let h : Cursor := ⟨[],List.ofFn x.data.objective ++ List.ofFn x.data.residue⟩
  obtain ⟨a,b,_⟩ := HeadTape.draw_spec (n+1) h
  simp only [h,pull_spec] at a b
  have first (b : Bool) (xs : List Bool) : (b::xs).headD false = b := rfl
  simp only [parts,cell_word,first,List.tail_cons,score_timer,Spindle.read_eq,field_eq,a,b,splitCell]

def pack (x : Strips) : List Bool :=
  (pushBits (pushBits x.coeff x.key).1 x.flag).1

theorem pack_eq (x : Cell n m) :
    pack (splitCell x) = record (cellLayout n m) x := by
  rw [← cell_record]
  simp only [pack,push_eq,emit_spec]

/-- An edge replaces the live bit and score, preserving the seed's
histogram. The bypass only replaces the live bit before inversion. -/
def applyEdge (socket base row : List Bool) : List Bool :=
  (pushBits (parts socket base).coeff row.tail).1

def applySkip (base row : List Bool) := row.headD false :: base.tail

def invert (xs : List Bool) := Bool.xor (xs.headD false) true :: xs.tail

theorem edge_eq (x : Cell n m) (z : Socket n) :
    applyEdge (marks (2+(n+1))) (record (cellLayout n m) x) (record (socketLayout n) z) =
      record (cellLayout n m) ⟨z.allowed,⟨z.weight,x.data.residue⟩⟩ := by
  rw [applyEdge,parts_eq,push_eq,emit_spec,socket_bits,cell_word] <;> rfl

theorem skip_eq (x : Cell n m) (z : Socket n) :
    applySkip (record (cellLayout n m) x) (record (socketLayout n) z) =
      record (cellLayout n m) ⟨z.required,x.data⟩ := by
  rw [applySkip,socket_bits,cell_word,cell_word] <;> rfl

theorem invert_eq (x : Cell n m) :
    invert (record (cellLayout n m) x) =
      record (cellLayout n m) ⟨Bool.xor x.live true,x.data⟩ := by
  rw [invert,cell_word,cell_word] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.parts_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.pack_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.edge_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.skip_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.invert_eq
