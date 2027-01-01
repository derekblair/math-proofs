import URMRawExtent
import URMRawSweeps
import URMRawSession

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)

/-- Copy a socket clock, remove two marks, read the score and
allow three drains plus fixed flag operations. -/
def splitFee (d : ℕ) := forkFee d+4+(17*d+2)+3*(3*d+1)+6

/-- Per block or terminal pin. This includes slack for the
outer score extraction, selector retention and rank seed. -/
def localFee (n m : ℕ) :=
  let c := cellBits n m
  5*splitFee (2+(n+1))+5*forkFee c+6*(12*c+4)+8*(3*c+1)+20

theorem local_le (n m : ℕ) : localFee n m ≤ 512*(cellBits n m+1) := by
  have a := cell_ge n m
  simp only [localFee,splitFee,forkFee]
  omega

/-- Retain the previous drains and tests and allow for all the
physical selections again. The final term includes each rewind. -/
def overhead (n m r : ℕ) :=
  (r+1)*localFee n m+3*readCost n m r+2*HeadTape.offers m r+
    (32*readCost n m r+9*HeadTape.offers m r+3*(5*r+2))

theorem overhead_le (n m r : ℕ) :
    overhead n m r ≤ 9*reserve n m r := by
  have a := (offers_le n m r).2
  have b := Nat.mul_le_mul_left (r+1) (local_le n m)
  rw [show (r+1)*(512*(cellBits n m+1)) = 512*(writeCost n m r+(r+1)) by
    unfold writeCost; ring] at b
  unfold overhead reserve
  omega

def additional {m : ℕ} (n g : ℕ) (x : Dense.Streams m) :=
  if (HeadTape.screen g x.input false).1 then 0
  else overhead n m x.steps+m*overhead n m x.steps

theorem additional_le {m : ℕ} (B n g : ℕ) (x : Dense.Streams m) :
    additional n g x ≤ 9*Ribbon.price B n g x := by
  cases bad : (HeadTape.screen g x.input false).1 with
  | true => simp [additional,bad]
  | false =>
    have a := overhead_le n m x.steps
    have b := Nat.mul_le_mul_left m a
    rw [mul_left_comm m 9] at b
    have c := Nat.mul_le_mul_left m (show reserve n m x.steps ≤ probeReserve n m x.steps
      from Nat.le_add_right _ _)
    simp only [additional,Ribbon.price,bad,Bool.false_eq_true,if_false]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.local_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.overhead_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.additional_le
