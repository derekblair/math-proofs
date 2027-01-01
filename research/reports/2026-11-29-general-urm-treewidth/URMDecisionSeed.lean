import URMStorageUniform

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)

structure Seed where
  source : Head
  ticks : Head
  tape : Head
  work : ℕ

/-- Each decision mark supplies one new mark and a marker position.
The failed pop and the final one cost three more units. -/
def seedBits : List Bool → List Bool → Head → Head → ℕ → Seed
  | [], f, r, s, p => ⟨⟨[],f⟩,r,putBit true s,p+3⟩
  | x::xs, f, r, s, p => seedBits xs (x::f) (putBit true r) (putBit false s) (p+7)

def seed (a r s : Head) (p : ℕ) := seedBits a.live a.free r s p

theorem seed_step (a r s : Head) (p : ℕ) :
    seed a r s p =
      match getBit a with
      | none => Seed.mk a r (putBit true s) (p+3)
      | some (_,b) => seed b (putBit true r) (putBit false s) (p+7) := by
  obtain ⟨xs,f⟩ := a
  cases xs <;> rfl

theorem seed_spec (a r s : Head) (p : ℕ) :
    let z := seed a r s p
    z.source = ⟨[],a.live.reverse ++ a.free⟩ ∧
      (z.ticks.live,z.tape.live) = seedMarker a.live r.live s.live ∧
      z.work = p+7*a.live.length+3 := by
  obtain ⟨xs,f⟩ := a
  induction xs generalizing f r s p with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨src,out,cost⟩ := ih (f:=x::f) (r:=putBit true r) (s:=putBit false s) (p:=p+7)
    refine ⟨src.trans ?_,out,cost.trans ?_⟩
    · simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    · simp only [List.length_cons]
      omega

def start (js : List Bool) : (List Bool × List Bool) × ℕ :=
  let z := seed ⟨js,[]⟩ ⟨[],[]⟩ ⟨[],[]⟩ 0
  ((z.ticks.live,z.tape.live),z.work)

theorem start_eq (m : ℕ) :
    start (marks m) = ((marks m,Pulse.tape m 0),7*m+3) := by
  obtain ⟨_,out,cost⟩ := seed_spec ⟨marks m,[]⟩ ⟨[],[]⟩ ⟨[],[]⟩ 0
  have init : seedMarker (marks m) [] [] = (marks m,Pulse.tape m 0) := marker_eq m
  simp only [start,out,init,cost,Extent.marks_length,zero_add]

/-- The fork leaves the decision timer in place. Its second output
is already zero throughout, so only the extra high position is new. -/
def zeros (js : List Bool) : (List Bool × List Bool) × ℕ :=
  let z := Spindle.ForkStep.execute .zero ⟨js,[]⟩ [] [] []
  ((z.kept.live,(putBit false z.made).live),z.work+2)

theorem zeros_eq (m : ℕ) :
    zeros (marks m) = ((marks m,List.ofFn (zero (m+1))),forkFee m+2) := by
  have allZero (j : ℕ) : image (fun _ _ => false) (marks j) = Pulse.pad j [] := by
    induction j with
    | zero => rfl
    | succ j ih => rw [marks_succ j,image,ih,Pulse.pad]
  obtain ⟨kept,made,_,_,cost,_⟩ :=
    Spindle.forkHeads_spec (fun _ _ => false) ⟨marks m,[]⟩ [] [] []
  simp only [zeros,Spindle.ForkStep.execute_zero,kept,putBit,made,allZero,cost,Extent.marks_length,zero_bits,Pulse.pad]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.seed_step
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.seed_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.start_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.zeros_eq
