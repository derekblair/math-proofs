import URMDirectLayers

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
open KeyBits TableTape Sequential.Serial.Memory
variable {b : ℕ} {us : List (State b)}

/-- Additional allowance per deposited key, covering the marker,
destination writes and unused copy. Each turn has a stop of its own. -/
def handling (k : List Bool) (p : ℕ) := p+12*(k.length+1)

def movement (u : State b) := 12*((encodeKey u).length+1)
def oneWay (us : List (State b)) := 5 + (us.map movement).sum + Frame.rawCost us

theorem handling_eq (us : List (State b)) :
    us.foldr (fun u => handling (encodeKey u)) 5 = 5+(us.map movement).sum := by
  induction us with
  | nil => simp
  | cons u us ih =>
    rw [List.foldr_cons,ih,List.map_cons,List.sum_cons]
    simp only [handling,movement]
    omega

def shift (c : Clock b) (xs dst : List Bool) :=
  Frame.turn handling c.val xs (false::dst) 5 0

theorem shift_eq (c : Clock b) (g : ∀ u ∈ us, Good u) (xs tail dst : List Bool)
    (h : xs = TableTape.pack us ++ tail) :
    shift c xs dst =
      ⟨5+(us.map movement).sum,Sequential.Serial.Memory.Frame.marks b,
        TableTape.pack us.reverse ++ dst,tail,Frame.rawCost us⟩ := by
  rw [shift,c.property,h,Frame.single handling us g,handling_eq,Child.reverse_sum,zero_add]

structure Saved (us : List (State b)) (s : List Bool) where
  clock : Clock b
  tape : List Bool
  work : ℕ
  stored : tape = TableTape.pack us.reverse ++ s
  paid : work = oneWay us

def park (c : Clock b) (x : Source us) (g : ∀ u ∈ us, Good u) (s : List Bool) : Saved us s :=
  let y := shift c x.val.val s
  have h := shift_eq c g x.val.val [] s (source_eq x)
  ⟨⟨y.slots,congrArg Frame.Pass.slots h⟩,y.tape,y.value+y.cost,
    congrArg Frame.Pass.tape h,by dsimp only [y]; rw [h] <;> rfl⟩

structure Recovered (us : List (State b)) (s : List Bool) where
  clock : Clock b
  rows : Source us
  rest : List Bool
  work : ℕ
  restored : rest = s
  paid : work = oneWay us

/-- Read through the first stop only. The caller's previous stack
is recovered from the reader remainder, independent of its length. -/
def recover (c : Clock b) (g : ∀ u ∈ us, Good u) {s : List Bool} (xs : List Bool)
    (h : xs = TableTape.pack us.reverse ++ s) : Recovered us s :=
  let y := shift c xs []
  have e := shift_eq c (us := us.reverse) (fun u hu => g u (List.mem_reverse.mp hu)) xs s [] h
  rw [List.reverse_reverse,List.append_nil,Child.reverse_sum,Frame.rawCost,Child.reverse_sum] at e
  ⟨⟨y.slots,congrArg Frame.Pass.slots e⟩,keepSource y.tape (congrArg Frame.Pass.tape e),
    y.rest,y.value+y.cost,congrArg Frame.Pass.rest e,by dsimp only [y]; rw [e] <;> rfl⟩

theorem recovered_eq {s : List Bool} (r : Recovered us s) (x : Source us) : r.rows = x :=
  Subtype.ext (r.rows.property.trans x.property.symm)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.handling_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.shift_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.recovered_eq
