import URMShuttleRun

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle
open Forest.Stream.Returns (Head putBit getBit)

def modes : List Mode :=
  [.raiseBit,.lowerBit,.switch false,.switch true,.subtract,.credit false,
    .credit true,.plus,.joint false false,.joint false true,.joint true false,.joint true true]

theorem mem_modes (o : Mode) : o ∈ modes := by
  cases o with
  | joint a b => cases a <;> cases b <;> simp [modes]
  | switch a | credit a => cases a <;> simp [modes]
  | raiseBit | lowerBit | subtract | plus => simp [modes]

/-- Count both the push and its destination. At a gate both
arguments are already fixed, so it has just one successor. -/
def branch (t : Logic) : List Point :=
  match t with
  | .save b c => [.applyGate (.save b c),.read c]
  | .gate g x y k => .applyGate (.gate g x y k) :: branch (k (Mill.bitOp g x y))
termination_by structural t

def script (k : Option Bool → Logic) : List Point :=
  .right k :: (branch (k none) ++ (branch (k (some false)) ++ branch (k (some true))))

def scripts (o : Mode) := script (root o false false) ++ script (root o false true) ++
    script (root o true false) ++ script (root o true true)

def controls : List Point :=
  [.read false,.read true,.selectOp false false,.selectOp false true,.selectOp true false,
   .selectOp true true,.deliver false,.deliver true,.give false false,.give false true,
   .give true false,.give true true,.done false,.done true]

def catalog := controls ++ modes.flatMap scripts

theorem branch_size (t : Logic) : (branch t).length = length t+2 := by
  induction t with
  | save => rfl
  | gate g x y k ih =>
    rw [branch,List.length_cons,ih,length]
    omega

theorem scripts_size (o : Mode) : (scripts o).length = 28+12*gates o := by
  simp only [scripts,script,List.length_append,List.length_cons,branch_size,root,column_length]
  omega

theorem catalog_size : catalog.length = 1070 := by
  simp only [catalog,List.length_append,show controls.length = 14 from rfl,
    modes,List.flatMap_cons,List.flatMap_nil,List.length_nil,scripts_size,gates] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle.mem_modes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle.branch_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle.scripts_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Shuttle.catalog_size
