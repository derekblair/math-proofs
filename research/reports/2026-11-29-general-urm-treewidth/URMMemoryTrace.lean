import URMSerialUniform

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory
/-- An abstract access returns the previous bit in both modes.
The replacement bit is present in the record even on a read. -/
structure Access where
  addr : ℕ
  store : Bool
  value : Bool

def replaceBit (a : Access) (old : Bool) :=
  if a.store then a.value else old

/-- The list split specifies the addressed location. The interpreter
below is given only a unary address on its instruction tape. -/
inductive Trace : List Bool → List Access → List Bool → List Bool → Prop where
  | done (xs : List Bool) : Trace xs [] xs []
  | step (l : List Bool) (b : Bool) (r : List Bool) (a : Access)
      {ops : List Access} {dst out : List Bool} (atBit : a.addr = l.length)
      (next : Trace (l ++ replaceBit a b :: r) ops dst out) :
      Trace (l ++ b :: r) (a::ops) dst (b::out)

def distance : List Access → ℕ
  | [] => 0
  | a::ops => a.addr + distance ops

def encodeOps : List Access → List Bool
  | [] => []
  | a::ops => List.replicate a.addr true ++ false::a.store::a.value::encodeOps ops

theorem encoded_length (ops : List Access) :
    (encodeOps ops).length = distance ops + 3*ops.length := by
  induction ops with
  | nil => rfl
  | cons a ops ih =>
    simp only [encodeOps,List.length_append,List.length_replicate,List.length_cons,
      ih,distance]
    omega

variable {xs dst out : List Bool} {ops : List Access}

theorem extent (h : Trace xs ops dst out) :
    dst.length = xs.length ∧ out.length = ops.length := by
  induction h with
  | done => exact ⟨rfl,rfl⟩
  | @step l b r a ops dst out addr next ih =>
    simp only [List.length_append,List.length_cons] at ih ⊢
    omega

theorem travel (h : Trace xs ops dst out) :
    distance ops ≤ xs.length*ops.length := by
  induction h with
  | done => simp [distance]
  | @step l b r a ops dst out addr next ih =>
    simp only [distance,addr,List.length_append,List.length_cons,Nat.mul_succ] at ih ⊢
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.encoded_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.extent
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.travel
