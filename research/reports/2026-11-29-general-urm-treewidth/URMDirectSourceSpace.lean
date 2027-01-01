import URMDirectSource
import URMInsideDims

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source
open Returns (Head putBit)
open Sequential.Serial.Memory.Frame (depthPushes depthPushes_le)
open Sequential.Serial.Ribbon

/-- The same halving recurrence as the depth pass. The extra bit
per quotient is now a saved parity bit. Retain every pushed cell,
including obsolete quotient words, plus any zero seed. -/
def pushed (s : Head) :=
  let r := CodeGen.Emit.Feed.clock s
  let z := addTag r.kept ⟨[],[]⟩
  (initial z.1.live).1.length + depthPushes r.made.live z.1.live

theorem pushed_le (q : ℕ) : pushed ⟨Sequential.Serial.Memory.Frame.marks q,[]⟩ ≤ 1+3*q := by
  obtain ⟨kept,clock,_⟩ := CodeGen.Emit.Feed.clock_eq ⟨Sequential.Serial.Memory.Frame.marks q,[]⟩
  have len : (Sequential.Serial.Memory.Frame.marks q).length = q := by simp [Sequential.Serial.Memory.Frame.marks]
  have first (xs : List Bool) : (initial xs).1.length ≤ 1 := by
    cases xs with
    | nil => exact le_rfl
    | cons x xs => cases x <;> simp [initial]
  simp only [pushed,kept,clock,len,addTag_eq]
  exact Nat.add_le_add (first _) (depthPushes_le q q)

theorem fork_space (q j : ℕ) : Setup.clockSpace ⟨Sequential.Serial.Memory.Frame.marks q,[]⟩ j ≤ 4*q := by
  refine ((Spindle.ForkStep.room .one ⟨Sequential.Serial.Memory.Frame.marks q,[]⟩ [] [] []).1 j).trans ?_
  simp only [Spindle.ForkStep.capacity,Spindle.cells,Sequential.Serial.Memory.Frame.marks,List.length_replicate,List.length_nil]
  omega

theorem reverse_space (q l : ℕ) :
    turnSpace ⟨(gather ⟨Sequential.Serial.Memory.Frame.marks q,[]⟩).1,[]⟩ ⟨[],[]⟩ l ≤ 2*(Nat.log 2 q+1) := by
  refine (Spindle.ForkStep.Turn.turn_room ⟨(gather ⟨Sequential.Serial.Memory.Frame.marks q,[]⟩).1,[]⟩ ⟨[],[]⟩ l).2.2.2.trans ?_
  simp only [Spindle.cells,gather_eq,Setup.word,List.length_reverse,List.length_ofFn,List.length_nil]
  omega

/-- Four independent pauses. The marker fork and both turns in
the count conversion are charged even when they share a head.
The grouped halving loop is covered by its whole push reserve. -/
def sample (t q : ℕ) (xs f : List Bool) (i j k l : ℕ) :=
  let s : Head := ⟨Sequential.Serial.Memory.Frame.marks q,[]⟩
  let r := CodeGen.Emit.Feed.clock s
  turnSpace ⟨Sequential.Serial.Memory.Frame.marks t,[]⟩ (putBit false ⟨xs,f⟩) i +
    Setup.clockSpace s j + turnSpace r.kept (putBit false ⟨[],[]⟩) k +
    pushed s + turnSpace ⟨(gather s).1,[]⟩ ⟨[],[]⟩ l

theorem sample_le (t q : ℕ) (xs f : List Bool) (i j k l : ℕ) :
    sample t q xs f i j k l ≤ xs.length+f.length+2*t+11*q+5 := by
  have a := tag_space t [] xs f i
  have b := fork_space q j
  have c := tag_space q [] [] [] k
  have d := pushed_le q
  have e := reverse_space q l
  have w := Nat.log_le_self 2 q
  simp only [List.length_nil] at a c
  simp only [sample,(CodeGen.Emit.Feed.clock_eq ⟨Sequential.Serial.Memory.Frame.marks q,[]⟩).1]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source.pushed_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source.fork_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source.reverse_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source.sample_le
