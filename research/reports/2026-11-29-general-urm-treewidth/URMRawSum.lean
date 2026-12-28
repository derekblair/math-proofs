import URMRawEvents
import URMRawBank

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)

/-- Replay the raw loop to sum spindle charges. This is a
mathematical observer. Its sum does not drive the evaluator. -/
def blockSum : List Bool → State → ℕ
  | [], _ => 0
  | _::xs, s => blockWork s + blockSum xs (tick s)

theorem blockSum_succ (j : ℕ) (s : State) :
    blockSum (marks (j+1)) s =
      blockSum (marks j) s+blockWork (loop (marks j) s) := by
  induction j generalizing s with
  | zero => simp [marks,blockSum,loop]
  | succ j ih =>
    rw [marks_succ (j+1),blockSum,ih,marks_succ j,blockSum,loop,add_assoc]

def entry (u : Kit) (t b : List Bool) : State :=
  ⟨⟨[],t⟩,b,[],⟨⟨u.cell,u.edges,[]⟩,u.socket⟩,0,0,0⟩

def measured (u : Kit) (t b : List Bool) :=
  blockSum u.steps (entry u t b) + finalWork (executeBits u t b)

/-- Reserve two stops for each future selector in the terminal
register pass. This avoids subtraction in the induction. -/
theorem blocks_paid (n m j : ℕ) (t b : List Bool) :
    blockSum (marks j) (entry (kit n m 0) t b)+2*j ≤
      17*prefixReads n m j+2*(7*j+3*j*m+j*j) := by
  induction j with
  | zero => simp [marks,blockSum,prefixReads]
  | succ j ih =>
    have h : loop (marks j) (entry (kit n m 0) t b) =
        snapshot n m j (HeadTape.execute n m j t b) := executeBits_eq n m j t b
    have a := blockWork_le n m j (HeadTape.execute n m j t b)
    rw [blockSum_succ,h,prefixReads]
    calc
      _ = (blockSum (marks j) (entry (kit n m 0) t b)+2*j) +
          blockWork (snapshot n m j (HeadTape.execute n m j t b))+2 := by ring
      _ ≤ _ := (Nat.add_le_add_right (Nat.add_le_add ih a) 2).trans (le_of_eq (by ring))

theorem measured_le (n m r : ℕ) (t b : List Bool) :
    measured (kit n m r) t b ≤
      17*readCost n m r+2*(7*r+3+HeadTape.offers m r) := by
  have a := blocks_paid n m r t b
  have c := finalWork_le n m r (HeadTape.execute n m r t b)
  rw [measured,executeBits_eq,← reads_eq,HeadTape.offers]
  change blockSum (marks r) (entry (kit n m 0) t b) +
    finalWork (snapshot n m r (HeadTape.execute n m r t b)) ≤ _
  rw [show (3*r+1)*m = 3*r*m+m by ring]
  omega

theorem measured_paid (n m r : ℕ) (t b : List Bool) :
    measured (kit n m r) t b ≤ allowance (playBits (kit n m r) t b) := by
  have h := measured_le n m r t b
  have o := (offers_le n m r).2
  rw [allowance_eq,reserve]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.blockSum_succ
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.blocks_paid
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.measured_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.measured_paid
