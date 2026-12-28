import URMHandoffReserve
import URMFusedStep

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
open Returns Linker
variable {w h n m : ℕ}

/-- Up and done hold the insertion tape itself. The separate
numbers are observations, including the saved gate counts. -/
inductive Phase (w h n m : ℕ) where
  | down (buf : Buffer w h n m) (input live free : List Bool) (saved : Saved) (bill : Bill)
  | up (z : IndexTape.Store w h n m) (input live free : List Bool) (saved : Saved) (bill : Bill)
  | done (z : IndexTape.Store w h n m) (input live free : List Bool) (saved : Saved) (bill : Bill)
  | invalid

abbrev MachineBits (w h n m : ℕ) := Phase w h n m × List Bool
abbrev Reading (w h n m : ℕ) := ((MachineBits w h n m × ℕ) × ℕ) × ℕ

def display (z : IndexTape.Store w h n m) : Output (Pool w h n m) :=
  ⟨⟨z.buf,(IndexTape.drain w h n m z.bits).rows⟩,z.gates⟩

def project : MachineBits w h n m → OperandTape.Device w h n m
  | (.down buf s l r y a,f) => (.down buf s l r y a,f)
  | (.up z s l r y a,f) => (.up (display z) s l r y a,f)
  | (.done z s l r y a,f) =>
    (.done ⟨⟨display z,s,a.reads⟩,a.gates,a.traffic,a.tests⟩ l r y a.extra,f)
  | (.invalid,f) => (.invalid,f)

def report (v : Reading w h n m) : Attach.Reading w h n m :=
  (((project v.1.1.1,v.1.1.2),v.1.2),v.2)

def prior (k : ℕ) (z : IndexTape.Store w h n m) := {z with gates := k+z.gates}

def closeBank (buf : Buffer w h n m) (v : Fused.Loaded) :=
  let p := v.bank
  stop p.code.bits p.keys ⟨buf,[false],p.gates,2⟩ (JobTape.blank w h n m) (p.code.work+2)

theorem close_eq (b : ℕ) (buf : Buffer w h n m) (v : Fused.Loaded) :
    observe (closeBank buf v) = Attach.finish buf (Fused.ready b v).1 :=
  stop_eq v.bank.code.bits v.bank.keys ⟨buf,[false],v.bank.gates,2⟩
    (JobTape.blank w h n m) (v.bank.code.work+2)

def through (buf : Buffer w h n m) (v : Fused.Loaded)
    (next : IndexTape.Store w h n m → MachineBits w h n m) : Reading w h n m :=
  let z := closeBank buf v
  (((next z.1,z.2),price z.1),v.cost)

theorem through_eq (b : ℕ) (buf : Buffer w h n m) (v : Fused.Loaded)
    (next : IndexTape.Store w h n m → MachineBits w h n m)
    (old : Output (Pool w h n m) → OperandTape.Device w h n m)
    (same : ∀ z, project (next z) = old (display z)) :
    report (through buf v next) = Attach.through buf (Fused.ready b v) old := by
  simp only [through,report,same,Attach.through,← close_eq b buf v,observe,
    IndexTape.release,display,price,(reserve_spec w h n m (closeBank buf v).1.bits).1]
  <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.close_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.through_eq
