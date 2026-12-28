import URMCodeBitCost
import URMStreamReturnTape

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Step
open Stream.Returns (Head getBit putBit)

/-- The two stored bits are the enable and the immediate test result.
The accumulator survives in finite control across all instructions. -/
inductive Point where
  | fetch (ok : Bool)
  | data (ok a : Bool)
  | invert (ok a b : Bool)
  | merge (ok a b : Bool)
  | collect (ok c : Bool)
  | done (ok : Bool)

structure Machine where
  pc : Point
  tape : Head

def tick : Machine → Option (ℕ × Machine)
  | ⟨.fetch v,h⟩ =>
    match getBit h with
    | none => some (1,⟨.done v,h⟩)
    | some (a,k) => some (3,⟨.data v a,k⟩)
  | ⟨.data v a,h⟩ =>
    match getBit h with
    | none => some (1,⟨.done false,h⟩)
    | some (b,k) => some (3,⟨.invert v a b,k⟩)
  | ⟨.invert v a b,h⟩ => some (1,⟨.merge v (Bool.xor a true) b,h⟩)
  | ⟨.merge v a b,h⟩ => some (1,⟨.collect v (a || b),h⟩)
  | ⟨.collect v c,h⟩ => some (1,⟨.fetch (c && v),h⟩)
  | ⟨.done _,_⟩ => none

def level : Point → ℕ
  | .fetch _ | .data .. => 1
  | .invert .. => 4
  | .merge .. => 3
  | .collect .. => 2
  | .done _ => 0

def rank (s : Machine) := 4*s.tape.live.length+level s.pc
def room (s : Machine) := s.tape.live.length+s.tape.free.length

theorem decreases {s v : Machine} {k : ℕ} (go : tick s = some (k,v)) :
    rank v < rank s ∧ room v = room s := by
  obtain ⟨pc,⟨xs,f⟩⟩ := s
  cases pc <;> cases xs <;> simp only [tick,getBit] at go <;> cases go <;>
    simp only [rank,room,level,List.length_cons,List.length_nil] <;> constructor <;> omega

def run (s : Machine) (p : ℕ) : Machine × ℕ :=
  match go : tick s with
  | none => (s,p)
  | some (k,v) => run v (p+k)
termination_by rank s
decreasing_by exact (decreases go).1

theorem one {s v : Machine} {k : ℕ} (go : tick s = some (k,v)) (p : ℕ) :
    run s p = run v (p+k) := by
  rw [run]
  simp only [go]

def start (xs f : List Bool) (v : Bool) : Machine := ⟨.fetch v,⟨xs,f⟩⟩

theorem instruction (a b v : Bool) (t f : List Bool) (p : ℕ) :
    run (start (a::b::t) f v) p =
      run (start t (b::a::f) ((Bool.xor a true || b) && v)) (p+9) := by
  let h : Head := ⟨t,b::a::f⟩
  rw [one (s := start (a::b::t) f v) (v := ⟨.data v a,⟨b::t,a::f⟩⟩) (k := 3) rfl,
    one (v := ⟨.invert v a b,h⟩) (k := 3) (s := ⟨.data v a,⟨b::t,a::f⟩⟩) rfl,
    one (v := ⟨.merge v (Bool.xor a true) b,h⟩) (k := 1) (s := ⟨.invert v a b,h⟩) rfl,
    one (v := ⟨.collect v (Bool.xor a true || b),h⟩) (k := 1)
      (s := ⟨.merge v (Bool.xor a true) b,h⟩) rfl,
    one (v := start t (b::a::f) ((Bool.xor a true || b) && v)) (k := 1)
      (s := ⟨.collect v (Bool.xor a true || b),h⟩) rfl] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Step
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Step.decreases
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Step.one
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Step.instruction
