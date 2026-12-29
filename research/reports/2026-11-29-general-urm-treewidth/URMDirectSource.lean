import URMDirectSourceBinary

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source
open Returns (Head)
open Sequential.Serial.Ribbon
open Linker.Allocation.Stamp (placed)

/-- The preserved vertex tape supplies the unary word. The fork
provides one unit of fuel per input mark, without a typed width. -/
def gather (s : Head) : List Bool × ℕ :=
  let r := CodeGen.Emit.Feed.clock s
  let z := addTag r.kept ⟨[],[]⟩
  let y := squeeze r.made.live z.1.live
  (y.1,r.work+z.2+y.2)

def gatherFee (q : ℕ) :=
  18*q+3+(5*q+3)+((if q = 0 then 3 else 1)+meter q q)

theorem gather_eq (q : ℕ) :
    gather ⟨Sequential.Serial.Memory.Frame.marks q,[]⟩ = ((Setup.word q).live.reverse,gatherFee q) := by
  obtain ⟨kept,clock,work⟩ := CodeGen.Emit.Feed.clock_eq ⟨Sequential.Serial.Memory.Frame.marks q,[]⟩
  have len : (Sequential.Serial.Memory.Frame.marks q).length = q := by simp [Sequential.Serial.Memory.Frame.marks]
  simp only [gather,kept,clock,work,len,addTag_eq,squeeze_eq,gatherFee]

def reverseOut (ys : List Bool) : Head × ℕ :=
  let z := Spindle.ForkStep.Turn.transfer ⟨ys,[]⟩ ⟨[],[]⟩
  (z.dst,z.work)

theorem reverse_eq (ys : List Bool) :
    reverseOut ys = (⟨ys.reverse,[]⟩,5*ys.length+1) := by
  have cost := (Spindle.turn_eq ⟨ys,[]⟩ ⟨[],[]⟩).2.2.1
  simp only [reverseOut,Spindle.ForkStep.Turn.transfer_eq,cost,turn_head]
  simp [placed]

def readCount (s : Head) : Head × ℕ :=
  let y := gather s
  let z := reverseOut y.1
  (z.1,y.2+z.2)

def wordFee (q : ℕ) := gatherFee q + (5*(Nat.log 2 q+1)+1)

theorem readCount_eq (q : ℕ) :
    readCount ⟨Sequential.Serial.Memory.Frame.marks q,[]⟩ = (Setup.word q,wordFee q) := by
  have len : (Setup.word q).live.length = Nat.log 2 q+1 := by
    simp only [Setup.word,List.length_ofFn]
  simp only [readCount,gather_eq,reverse_eq,List.length_reverse,List.reverse_reverse,len,wordFee] <;> rfl

/-- Inputs are one marker per unit of t and one per vertex, plus
the bare named bits and their existing free side. Neither a unary
stop nor a binary dimension word is supplied to these passes. -/
def generate (t q : ℕ) (xs f : List Bool) : InputTape t × Head × ℕ :=
  let a := tagged t xs f
  let b := readCount ⟨Sequential.Serial.Memory.Frame.marks q,[]⟩
  (a.1,b.1,a.2+b.2)

def fee (t q : ℕ) := (5*t+3)+wordFee q

theorem generate_eq (t q : ℕ) (xs f : List Bool) :
    generate t q xs f = (prefixed t xs (f.drop (t+1)),Setup.word q,fee t q) := by
  simp only [generate,tagged_eq,readCount_eq,fee]

theorem fee_le (t q : ℕ) : fee t q ≤ 64*(t+q+1) := by
  have h := meter_le q q
  have w := Nat.log_le_self 2 q
  unfold fee wordFee gatherFee
  split <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source.gather_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source.reverse_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source.readCount_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source.generate_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source.fee_le
