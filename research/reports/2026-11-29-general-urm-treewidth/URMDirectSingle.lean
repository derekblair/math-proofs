import URMDirectServe
import URMWireTree

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
open CodeGen.Roster Linker.Producer
open Sequential.Serial.Memory
variable {b : ℕ} {us : List (State b)}

abbrev Layer (b : ℕ) := Meter × Clock b × Clock b

def frames (us : List (State b)) := TableTape.Child.twice Frame.payment us

theorem bill_eq (us : List (State b)) (step : State b → Bank → Bank)
    (fee : State b → ℕ) (z : Bank) (p : ℕ) :
    us.foldr (fun u => billed (step u) (fee u)) (z,p) =
      (us.foldr (grouped step) z,p+(us.map fee).sum) :=
  Slots.chargeFold us (fun u => billed (step u) (fee u)) (grouped step) fee
    (fun _ _ _ _ => rfl) z p

def unary (c d : Clock b) (s : Source us) (g : ∀ u ∈ us, Good u)
    (f : Key b → Meter → Meter) (step : State b → Bank → Bank) (fee : State b → ℕ)
    (ok : ∀ k, f k = billed (step (row k)) (fee (row k))) (z : Bank) : Layer b :=
  let y := repeatable c s g f (fun u => billed (step u) (fee u)) ok (z,0)
  ((y.1.1.1,y.1.2+y.1.1.2),y.2.1,d)

theorem unary_eq (c d : Clock b) (s : Source us) (g : ∀ u ∈ us, Good u)
    (f : Key b → Meter → Meter) (step : State b → Bank → Bank) (fee : State b → ℕ)
    (ok : ∀ k, f k = billed (step (row k)) (fee (row k))) (z : Bank) :
    unary c d s g f step fee ok z =
      ((single s g step z,frames us + (us.map fee).sum),c,d) := by
  simp only [unary,repeatable_eq,bill_eq,zero_add,frames,single,sweep_eq]

theorem plus_mark (q : ℕ) (f : State b → ℕ) (xs : List (State b)) :
    (xs.map (fun u => q + f u)).sum = q*xs.length + (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons u xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.mul_succ]
    omega

variable (a : Param b) (w n m : ℕ) (c d : Clock b) (i : Fin b) (t : Tree b)
    (s : Source (keys m t))

def adding (z : Bank) :=
  unary c d s (rows_good m t) (onAdd a w n m i) (emitAdd w n m i)
    (addFee a) (onAdd_eq a w n m i) z

theorem adding_eq (z : Bank) :
    adding a w n m c d i t s z =
      ((single s (rows_good m t) (emitAdd w n m i) z,singleCost a.val (keys m t)),c,d) := by
  rw [adding,unary_eq]
  have h := plus_mark 2 (fun u : State b => setup a.val u + Align.oneBill u.2.2) (keys m t)
  unfold addFee
  rw [h]
  simp only [frames,singleCost,CodeGen.Emit.Feed.Feeder.unaryCost,add_assoc]

/-- Obtain the bus directly from the deposited key, including
inactive fields. The slot tags still come from typed positions. -/
def bits (k : Key b) := List.ofFn (field k).bits

theorem bits_eq (k : Key b) : bits k = Wire.payload (row k).2.2 := by
  rw [bits,field_eq k (row k) (ready k).2] <;> rfl

def dropping (k : Key b) (z : Meter) : Meter :=
  let y := Wire.sendForget w n m i (row k) (bits k) (KeyBits.tag i.val []) (enter z.1)
  (leave y.1,z.2+y.2)

theorem dropping_eq (k : Key b) :
    dropping w n m i k = billed (emitForget w n m i (row k))
      (Wire.forgetFee b (row k).1 (row k).2.1 i.val) := by
  funext z
  simp only [dropping,bits_eq,Wire.sendForget_eq,billed]

def edging (e : Bus w) (j : Fin b) (k : Key b) (z : Meter) : Meter :=
  let y := Wire.sendEdge n m e i j (row k) (bits k) (Wire.tags i j) (enter z.1)
  (leave y.1,z.2+y.2)

theorem edging_eq (e : Bus w) (j : Fin b) (k : Key b) :
    edging w n m i e j k = billed (decideEdge n m e i j (row k))
      (Wire.pairFee b (row k).1 (row k).2.1 i.val j.val) := by
  funext z
  simp only [edging,bits_eq,Wire.sendEdge_eq,billed]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.bill_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.unary_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.plus_mark
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.adding_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.bits_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.dropping_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.edging_eq
