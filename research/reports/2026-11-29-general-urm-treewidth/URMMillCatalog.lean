import URMMillInterpreter

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
open Forest.Stream.Returns (Head putBit getBit)

/-- Enumerate both Boolean responses and exhaustion on a pop.
A gate already carries its two input bits, hence has one successor.
Keep duplicates. This list is a certificate of finite control. -/
def fragments (c : Code) : List Code :=
  match c with
  | .exit p => [.exit p]
  | .pop i k => .pop i k :: (fragments (k none) ++
      (fragments (k (some false)) ++ fragments (k (some true))))
  | .push i b t => .push i b t :: fragments t
  | .gate g a b k => .gate g a b k :: fragments (k (bitOp g a b))
termination_by structural c

def phases : List Phase :=
  [.load,.seed,.back,.pick,.clear,.halt,
   .row false false false,.row false false true,.row false true false,.row false true true,
   .row true false false,.row true false true,.row true true false,.row true true true]

theorem phases_mem (p : Phase) : p ∈ phases := by
  cases p with
  | row b h l => cases b <;> cases h <;> cases l <;> simp [phases]
  | load | seed | back | pick | clear | halt => simp [phases]

def catalog := phases.flatMap (fun p => fragments (code p))

def listed (c : Code) := ∀ t ∈ fragments c, t ∈ catalog

theorem root_listed (p : Phase) : listed (code p) := by
  intro t h
  exact List.mem_flatMap.mpr ⟨p,phases_mem p,h⟩

theorem pop_listed {i : Port} {k : Option Bool → Code}
    (h : listed (.pop i k)) (b : Option Bool) : listed (k b) := by
  intro t a
  apply h
  rw [fragments]
  apply List.mem_cons.mpr
  right
  cases b with
  | none => exact List.mem_append.mpr (.inl a)
  | some v =>
    apply List.mem_append.mpr
    right
    cases v with
    | false => exact List.mem_append.mpr (.inl a)
    | true => exact List.mem_append.mpr (.inr a)

theorem push_listed {i : Port} {b : Bool} {c : Code} (h : listed (.push i b c)) :
    listed c := by
  intro t a
  apply h
  rw [fragments]
  exact List.mem_cons.mpr (.inr a)

theorem gate_listed {g : Op} {a b : Bool} {k : Bool → Code}
    (h : listed (.gate g a b k)) : listed (k (bitOp g a b)) := by
  intro t u
  apply h
  rw [fragments]
  exact List.mem_cons.mpr (.inr u)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.phases_mem
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.root_listed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.pop_listed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.push_listed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.gate_listed
