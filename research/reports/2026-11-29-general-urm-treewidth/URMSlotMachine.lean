import URMSpindleSpace
import URMKeyBitsRow
import URMFrameCursor

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Slots
open Stream.Returns (Head getBit putBit)
open Sequential.Serial.Ribbon.Spindle (cells)

/-- The tag and two scan clocks have distinct output heads. Seed the
tag with its stop. Every input bit up to and including the first zero
produces a mark on each clock. Only ones extend the tag. -/
inductive Point where
  | seed
  | read
  | left (x : Bool)
  | right (x : Bool)
  | test (x : Bool)
  | extend
  | done (ok : Bool)

structure Machine where
  pc : Point
  source : Head
  param : Head
  first : Head
  second : Head

def start (x : Head) : Machine := ⟨.seed,x,⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩⟩

def tick (s : Machine) : Option (ℕ × Machine) :=
  match s.pc with
  | .seed => some (2,{s with pc := .read, param := putBit false s.param})
  | .read =>
    match getBit s.source with
    | none => some (1,{s with pc := .done false})
    | some (x,h) => some (3,{s with pc := .left x, source := h})
  | .left x => some (2,{s with pc := .right x, first := putBit true s.first})
  | .right x => some (2,{s with pc := .test x, second := putBit true s.second})
  | .test x => some (1,{s with pc := if x then .extend else .done true})
  | .extend => some (2,{s with pc := .read, param := putBit true s.param})
  | .done _ => none

def level : Point → ℕ
  | .seed | .extend => 2
  | .read => 1
  | .left _ => 5
  | .right _ => 4
  | .test _ => 3
  | .done _ => 0

def rank (s : Machine) := 5*s.source.live.length+level s.pc
def room (s : Machine) := cells s.source+cells s.param+cells s.first+cells s.second

theorem progress {s u : Machine} {k : ℕ} (go : tick s = some (k,u)) :
    rank u < rank s ∧ room s ≤ room u := by
  obtain ⟨pc,⟨xs,f⟩,a,l,r⟩ := s
  cases pc with
  | read =>
    cases xs <;> simp only [tick,getBit] at go <;> cases go <;>
      simp only [rank,level,room,cells,List.length_cons,List.length_nil] <;> constructor <;> omega
  | test x =>
    cases x <;> simp only [tick,if_true,if_false,Bool.false_eq_true] at go <;> cases go <;>
      simp only [rank,level,room] <;> constructor <;> omega
  | seed | left | right | extend | done =>
    simp only [tick] at go <;> cases go <;>
      simp only [rank,level,room,cells,putBit,List.length_cons,List.length_tail] <;>
      constructor <;> omega

/-- Both counters observe the run. No width or fuel is supplied. -/
def run (s : Machine) (j p : ℕ) : Machine × ℕ × ℕ :=
  match go : tick s with
  | none => (s,j,p)
  | some (k,u) => run u (j+1) (p+k)
termination_by rank s
decreasing_by exact (progress go).1

theorem one {s u : Machine} {k : ℕ} (go : tick s = some (k,u)) (j p : ℕ) :
    run s j p = run u (j+1) (p+k) := by
  rw [run]
  simp only [go]

def pause : ℕ → Machine → Machine
  | 0, s => s
  | i+1, s =>
    match tick s with
    | none => s
    | some (_,u) => pause i u

theorem room_le (s : Machine) (i j p : ℕ) :
    room (pause i s) ≤ room (run s j p).1 := by
  cases go : tick s with
  | none =>
    rw [run]
    cases i <;> simp only [pause,go] <;> exact le_rfl
  | some z =>
    obtain ⟨k,u⟩ := z
    rw [one go]
    cases i with
    | zero => exact (progress go).2.trans (room_le u 0 (j+1) (p+k))
    | succ i =>
      rw [pause,go]
      exact room_le u i (j+1) (p+k)
termination_by rank s
decreasing_by all_goals exact (progress go).1

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Slots
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Slots.progress
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Slots.one
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Slots.room_le
