import URMSerialWords

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
open HeadTape
variable {d : ℕ}

/-- Two separate tapes supply the doubled operand. The multiply
accumulator is never read by two heads on the same tape. -/
def twicePlus (b : Bool) (xs zs : List Bool) : Mixed :=
  let u := duplicate zs
  let t := plusWord u.kept u.made
  let y := sumPass id (fun x => b && x) 1 t.bits xs false
  ⟨y.bits,t.gates+y.gates,u.extra+t.extra+y.extra⟩

def digitStep (b : Bool) (x z : Bus d) :=
  (add d (add d z z).value (mask d b x).value).value

theorem twicePlus_eq (b : Bool) (x z : Bus d) :
    twicePlus b (List.ofFn x) (List.ofFn z) =
      ⟨List.ofFn (digitStep b x z),11*d,forkFee d+passFee d+passFee d⟩ := by
  simp only [twicePlus,duplicate_eq,List.length_ofFn,plus_eq,sumPass_eq,id,
    digitStep,add,mask]
  congr 1 <;> omega

structure Acc where
  base : List Bool
  data : List Bool
  gates : ℕ
  extra : ℕ

/-- One loop test, read and move on the reversed multiplier. -/
def update (b : Bool) (a : Acc) : Acc :=
  let c := duplicate a.base
  let z := twicePlus b c.made a.data
  ⟨c.kept,z.bits,a.gates+z.gates,a.extra+3+c.extra+z.extra⟩

def digitFee (d : ℕ) := 3+2*forkFee d+2*passFee d

theorem update_eq (b : Bool) (x z : Bus d) (g p : ℕ) :
    update b ⟨List.ofFn x,List.ofFn z,g,p⟩ =
      ⟨List.ofFn x,List.ofFn (digitStep b x z),g+11*d,p+digitFee d⟩ := by
  simp only [update,duplicate_eq,List.length_ofFn,twicePlus_eq,digitFee]
  congr 1 <;> omega

def sweepDigits : List Bool → Acc → Acc
  | [], a => a
  | b::bs, a => sweepDigits bs (update b a)

theorem sweep_last (bs : List Bool) (b : Bool) (a : Acc) :
    sweepDigits (bs ++ [b]) a = update b (sweepDigits bs a) := by
  induction bs generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih (update x a)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.twicePlus_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.update_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.sweep_last
