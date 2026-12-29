import URMAllocationStackCost
import URMDirectSetupClock
import URMDirectSetupTape
import URMDirectDispatch

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Setup
open URMTreewidth Linker Dense
open Returns (Head)

/-- The named parser and the slot bank are still grouped operations.
Separate their output from the cost of writing it onto the suffix. -/
structure Parts where
  bits : List Bool
  rest : List Bool
  fee : ℕ

def parts (t N q : ℕ) (xs : List Bool) : Parts :=
  let d := Nat.log 2 q+1
  let c := Allocation.readTree d N xs
  let y := Allocation.translate c.value (Allocation.blank (t+1) d)
  ⟨y.bits,c.rest,c.reads+y.gates+y.probes⟩

theorem slot_eq (t N q : ℕ) (xs : List Bool) :
    let u := parts t N q xs
    slotInput t N q xs = (u.bits ++ u.rest,u.fee+u.bits.length) := by
  simp only [parts,slotInput,Sequential.emit_spec]

/-- The new output stack is filled right child first. Leave the
old translation in parts for the statement of equivalence only. -/
def stamped (t N q : ℕ) (xs : List Bool) : Parts :=
  let d := Nat.log 2 q+1
  let c := Allocation.readTree d N xs
  let y := Allocation.Stamp.writeTree c.value (Allocation.blank (t+1) d) ⟨[],[]⟩
  ⟨y.dest.live,c.rest,c.reads+y.cost⟩

def stampFee (t N q : ℕ) (xs : List Bool) :=
  let d := Nat.log 2 q+1
  let c := Allocation.readTree d N xs
  Allocation.Stamp.increment c.value (Allocation.blank (t+1) d)

theorem stamped_eq (t N q : ℕ) (xs : List Bool) :
    let u := parts t N q xs
    stamped t N q xs = ⟨u.bits,u.rest,u.fee+stampFee t N q xs⟩ := by
  simp only [stamped,parts,stampFee,Allocation.Stamp.writeTree_eq,Allocation.Stamp.placed,
    Allocation.Stamp.increment,List.append_nil]
  congr 1 <;> omega

structure Result where
  clock : List Bool
  input : List Bool
  work : ℕ

/-- Feed the actual fork output and the actual second turn to
the controller. The binary dimension head is an explicit input. -/
def prepare (t N q : ℕ) (xs : List Bool) (w : Head) : Result :=
  let r := CodeGen.Emit.Feed.clock w
  let u := stamped t N q xs
  let z := place u.bits u.rest [] [] []
  ⟨r.made.live,z.2.1.live,u.fee+z.2.2+r.work⟩

def extra (t N q : ℕ) (xs : List Bool) :=
  stampFee t N q xs+9*(parts t N q xs).bits.length+2+(18*(Nat.log 2 q+1)+3)

theorem prepare_eq (t N q : ℕ) (xs : List Bool) :
    Setup.prepare t N q xs (Setup.word q) =
      ⟨Sequential.Serial.Memory.Frame.marks (Nat.log 2 q+1),(slotInput t N q xs).1,
        (slotInput t N q xs).2 + Setup.extra t N q xs⟩ := by
  obtain ⟨_,clock,work⟩ := Setup.endpoint q
  obtain ⟨_,out,fee⟩ := place_eq (parts t N q xs).bits (parts t N q xs).rest [] [] []
  simp only [Setup.prepare,stamped_eq,clock,work,out,fee,slot_eq,Setup.extra]
  congr 1 <;> omega

/-- Retain both sets of tapes, even when the two observations are
made at different steps. The allocator's internal storage is separate. -/
def sample (t N q : ℕ) (xs : List Bool) (i j : ℕ) :=
  let u := parts t N q xs
  clockSpace (Setup.word q) i + tapeSpace u.bits u.rest [] [] [] j

theorem sample_peak (t N q : ℕ) (xs : List Bool) :
    let u := parts t N q xs
    let v := Nat.log 2 q+1
    let cap := 4*v + (3*u.bits.length+u.rest.length)
    (∀ i j, sample t N q xs i j ≤ cap) ∧
      sample t N q xs (8*v+3) (4*u.bits.length+2) = cap := by
  intro u v cap
  obtain ⟨clock,clockEnd⟩ := clock_peak q
  obtain ⟨tape,tapeEnd⟩ := fresh_peak u.bits u.rest
  exact ⟨fun i j => Nat.add_le_add (clock i) (tape j),congrArg₂ Nat.add clockEnd tapeEnd⟩

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem prepare_named (valid : td.RootValid G t) (B : ℕ) (a : Input V) (Q D : Finset (Sym2 V)) :
    let xs := Allocation.namedInput B td a Q D
    let q := Fintype.card V
    Setup.prepare t td.nodeCount q xs (Setup.word q) =
      ⟨Sequential.Serial.Memory.Frame.marks (vertexLog V+1),Producer.input t B td a Q D,
        Allocation.overheadCost t td + Setup.extra t td.nodeCount q xs⟩ := by
  simp only [Setup.prepare_eq,Control.slotted_named valid B a Q D] <;> rfl

theorem lengths (valid : td.RootValid G t) (B : ℕ) (a : Input V) (Q D : Finset (Sym2 V)) :
    let xs := Allocation.namedInput B td a Q D
    let u := parts t td.nodeCount (Fintype.card V) xs
    u.bits.length ≤ Allocation.overheadCost t td ∧ u.rest.length ≤ xs.length := by
  have d : Nat.log 2 (Fintype.card V) = vertexLog V := rfl
  simp only [parts,d,Allocation.namedInput,Allocation.read_named,
    Allocation.translate_root valid,Allocation.overheadCost,List.length_append]
  constructor <;> omega

theorem extra_le (valid : td.RootValid G t) (B : ℕ) (a : Input V) (Q D : Finset (Sym2 V)) :
    Setup.extra t td.nodeCount (Fintype.card V) (Allocation.namedInput B td a Q D) ≤
      12*Allocation.overheadCost t td + 18*(vertexLog V+1)+5 := by
  have price : stampFee t td.nodeCount (Fintype.card V) (Allocation.namedInput B td a Q D) ≤
      3*Allocation.overheadCost t td := by
    have d : Nat.log 2 (Fintype.card V) = vertexLog V := rfl
    simp only [stampFee,d,Allocation.namedInput,Allocation.read_named]
    exact Allocation.Stamp.increment_root valid
  have le := (lengths valid B a Q D).1
  unfold Setup.extra vertexLog
  omega

theorem sample_le (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (i j : ℕ) :
    sample t td.nodeCount (Fintype.card V) (Allocation.namedInput B td a Q D) i j ≤
      3*Allocation.overheadCost t td + (Allocation.namedInput B td a Q D).length +
        4*(vertexLog V+1) := by
  obtain ⟨left,right⟩ := lengths valid B a Q D
  refine ((sample_peak t td.nodeCount (Fintype.card V) (Allocation.namedInput B td a Q D)).1 i j).trans ?_
  unfold vertexLog
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Setup
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Setup.stamped_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Setup.slot_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Setup.prepare_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Setup.sample_peak
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Setup.prepare_named
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Setup.lengths
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Setup.extra_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Setup.sample_le
