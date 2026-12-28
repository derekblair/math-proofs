import URMRawSum
import URMRawPickCosts

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)

/-- Replace the file-only field measurements by the full work
of the five physical picks at each block and two at the end.
Count the program fields once. -/
def billSum : List Bool → State → ℕ
  | [], _ => 0
  | _::xs, s => blockBill s + billSum xs (tick s)

theorem billSum_succ (j : ℕ) (s : State) :
    billSum (marks (j+1)) s =
      billSum (marks j) s+blockBill (loop (marks j) s) := by
  induction j generalizing s with
  | zero => simp [marks,billSum,loop]
  | succ j ih =>
    rw [marks_succ (j+1),billSum,ih,marks_succ j,billSum,loop,add_assoc]

def readerBill (u : Kit) (t b : List Bool) :=
  billSum u.steps (entry u t b) + finalBill (executeBits u t b)

/-- Reserve nine units for each future selector in the terminal
register pass. This avoids subtraction in the induction. -/
theorem bills_paid (n m j : ℕ) (t b : List Bool) :
    billSum (marks j) (entry (kit n m 0) t b)+9*j ≤
      32*prefixReads n m j+9*(3*j*m+j*j)+29*j := by
  induction j with
  | zero => simp [marks,billSum,prefixReads]
  | succ j ih =>
    have h : loop (marks j) (entry (kit n m 0) t b) =
        snapshot n m j (HeadTape.execute n m j t b) := executeBits_eq n m j t b
    have a := blockBill_le n m j (HeadTape.execute n m j t b)
    rw [billSum_succ,h,prefixReads]
    calc
      _ = (billSum (marks j) (entry (kit n m 0) t b)+9*j) +
          blockBill (snapshot n m j (HeadTape.execute n m j t b))+9 := by ring
      _ ≤ _ := (Nat.add_le_add_right (Nat.add_le_add ih a) 9).trans (le_of_eq (by ring))

theorem readerBill_le (n m r : ℕ) (t b : List Bool) :
    readerBill (kit n m r) t b ≤
      32*readCost n m r+9*HeadTape.offers m r+29*r+12 := by
  have a := bills_paid n m r t b
  have c := finalBill_le n m r (HeadTape.execute n m r t b)
  rw [readerBill,executeBits_eq,← reads_eq,HeadTape.offers]
  change billSum (marks r) (entry (kit n m 0) t b) +
    finalBill (snapshot n m r (HeadTape.execute n m r t b)) ≤ _
  rw [show (3*r+1)*m = 3*r*m+m by ring]
  omega

theorem readerBill_paid (n m r : ℕ) (t b : List Bool) :
    readerBill (kit n m r) t b ≤ allowance (playBits (kit n m r) t b) := by
  have h := readerBill_le n m r t b
  have o := (offers_le n m r).2
  rw [allowance_eq,reserve]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.billSum_succ
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.bills_paid
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.readerBill_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.readerBill_paid
