import URMHeaderReuse

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
open Sequential.Serial.Ribbon
open Returns (Head putBit)

/-- One control bit selects which of the two physical heads is
currently the reader. The parity head always has the same role. -/
def orient (b : Bool) (v : File) := if b then swap v else v

theorem orient_swap (b : Bool) (v : File) : orient (!b) v = orient b (swap v) := by
  cases b <;> rfl

inductive Point where
  | load (b : Bool) (v : File)
  | half (b : Bool) (a : Head) (s : Source.Half.State)
  | peek (b : Bool) (v : File)
  | done (v : File)

def Point.file : Point → File
  | .load b v | .peek b v => orient b v
  | .half b a s => orient b ⟨s.src,s.dst,a,s.paid⟩
  | .done v => v

def size (v : File) := Spindle.cells v.input + Spindle.cells v.spare + Spindle.cells v.saved

theorem orient_paid (b : Bool) (v : File) : (orient b v).paid = v.paid := by
  cases b <;> rfl

theorem orient_size (b : Bool) (v : File) : size (orient b v) = size v := by
  cases b <;> simp [orient,swap,size,add_comm]

/-- Every edge moves at most one head by one cell. A positive
peek only toggles the direction. The terminal peek also pops
the stop. Save the parity before looking at the quotient. -/
inductive Step : Point → Point → Prop where
  | load (b : Bool) (x y a : Head) (p : ℕ) :
      Step (.load b ⟨x,y,a,p⟩) (.half b a ⟨.read false,x,putBit false y,p+2⟩)
  | half (b : Bool) (a : Head) {s t : Source.Half.State} :
      Source.Half.Move s t → Step (.half b a s) (.half b a t)
  | emit (b v : Bool) (x y a : Head) (p : ℕ) :
      Step (.half b a ⟨.done v,x,y,p⟩) (.peek b ⟨x,y,putBit v a,p+2⟩)
  | again (b : Bool) (x y a : Head) (p : ℕ) :
      more y.live = true → Step (.peek b ⟨x,y,a,p⟩) (.load (!b) ⟨y,x,a,p+1⟩)
  | stop (b : Bool) (x a : Head) (s f : List Bool) (p : ℕ) :
      Step (.peek b ⟨x,⟨false::s,f⟩,a,p⟩)
        (.done (orient b ⟨x,⟨s,false::f⟩,a,p+3⟩))

inductive Path : Point → Point → Prop where
  | idle (x : Point) : Path x x
  | next {x y z : Point} : Step x y → Path y z → Path x z

theorem Step.growth {x y : Point} (h : Step x y) :
    x.file.paid < y.file.paid ∧ size x.file ≤ size y.file := by
  cases h with
  | half b a e =>
    simp only [Point.file,orient_paid,orient_size]
    cases e <;> simp only [size,Spindle.cells,putBit,List.length_cons,List.length_tail] <;> omega
  | _ =>
    simp only [Point.file,orient_paid,orient_size]
    simp only [size,Spindle.cells,putBit,List.length_cons,List.length_tail] <;> omega

theorem Path.growth {x y : Point} (h : Path x y) :
    x.file.paid ≤ y.file.paid ∧ size x.file ≤ size y.file := by
  induction h with
  | idle => exact ⟨le_rfl,le_rfl⟩
  | next e _ ih => exact ⟨e.growth.1.le.trans ih.1,e.growth.2.trans ih.2⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.orient_swap
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.orient_paid
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.orient_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.Step.growth
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.Path.growth
