import URMRibbonLaunch

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Routing Dense
open Memory.Frame (marks)
variable {m : ℕ}

structure Run (n m : ℕ) where
  value : Pulse.Session n m
  unrank : Bus (m+1) → ℕ
  rank : Bus m → ℕ

/-- One branch is requested. Its answer and the new allowance
come from the same supply-threaded computation. The type indices
remain at the fixed cell, mask and bank port boundaries. -/
def session (n : ℕ) (bs t input : List Bool) (force permit : Bus m)
    (k : Bus (m+1)) : Run n m :=
  let u := inspect bs input force
  let g := u.check.reads
  if u.check.bad then
    let y : Cell n m := ⟨false,loadValue n (0,0)⟩
    let w := emit [] (record (cellLayout n m) y)
    ⟨⟨⟨⟨y,g⟩,w.1,t,g,w.2⟩,none⟩,fun _ => u.work,fun _ => u.work⟩
  else
    let x := launch n m u.info t u.check.bank (u.work+markerWork m)
    let z := x.answer
    let w := z.out.value.data.objective
    let lo := runDown w k u.info.decisions x.tapes u.force permit
    let hi := runUp w k u.info.decisions x.tapes u.force permit
    let v : Maps m :=
      ⟨fun i => start z (lo i).1.result,fun M => start z (hi M).1.result⟩
    ⟨⟨⟨⟨z.out.value,g+z.out.gates⟩,z.bits,z.rest,g+z.reads,z.writes⟩,some v⟩,
      fun i => (lo i).2.paid,fun M => (hi M).2.paid⟩

def price (B n g : ℕ) (x : Streams m) :=
  let p := setup B n m g
  if (HeadTape.screen g x.input false).1 then p
  else p+markerWork m+reserve n m x.steps+m*probeReserve n m x.steps

theorem decisions_eq (n m : ℕ) : (sizes n m).decisions = marks m := rfl

theorem paid_eq (n m r p : ℕ) (t b : List Bool) :
    (ready n m r t b p).paid = p := rfl

theorem session_eq (B g : ℕ) (x : Streams m) (k : Bus (m+1))
    (input : x.input.length = g+bankSize (Nat.log 2 m+1+B) m)
    (code : x.tape.length = tapeBits (Nat.log 2 m+1+B) m x.steps) :
    let n := Nat.log 2 m+1+B
    session n (marks B) x.tape x.input x.force x.permit k =
      ⟨Serial.session n g x k,fun _ => price B n g x,fun _ => price B n g x⟩ := by
  cases h : (HeadTape.screen g x.input false).1 with
  | true =>
    simp only [session,inspect_eq B g x.input x.force input,Serial.session,
      price,h,if_true]
  | false =>
    have start_ok := launch_eq x.tape (HeadTape.screen g x.input false).2
      (setup B (Nat.log 2 m+1+B) m g+markerWork m) code
    simp only [session,inspect_eq B g x.input x.force input,Serial.session,
      price,h,Bool.false_eq_true,if_false,start_ok,decisions_eq,runDown_eq,runUp_eq,
      paid_eq,Serial.replay_eq,Serial.trial_eq]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.decisions_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.paid_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.session_eq
