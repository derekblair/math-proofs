import URMStorageDrive

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

/-- Reserve the terminal pass over all j registers on the left.
This eliminates the predecessor from the square on the right. -/
theorem prefixDeck_work (n m j : ℕ) (t b : List Bool) :
    (prefixDeck n m j t b).work+9*j ≤
      opening n m+32*prefixReads n m j+9*(3*j*m+j*j)+36*j+10*(j*cellBits n m) := by
  induction j with
  | zero =>
    have a : (prefixDeck n m 0 t b).work = opening n m := (startDeck_spec n m t b).2.1
    simp [a,prefixReads]
  | succ j ih =>
    have a := (stepDeck_spec (prefixDeck_fits n m j t b)).2.1
    rw [prefixDeck_succ,prefixReads]
    calc
      _ ≤ ((prefixDeck n m j t b).work+9*j)+stepPrice n m j+9 := by omega
      _ ≤ _ := (Nat.add_le_add_right (Nat.add_le_add_right ih _) _).trans
        (le_of_eq (by unfold stepPrice scans; ring))

def startSpace (n m : ℕ) (b : List Bool) := b.length+(2+(n+1))+cellBits n m

/-- Count just the fourteen persistent file heads. Include every
vacated cell, even at a pause after writing a new register. -/
theorem prefixDeck_space (n m j : ℕ) (t b : List Bool) :
    (prefixDeck n m j t b).files.space+7*(j*cellBits n m) ≤
      startSpace n m b+7*(3*j*bankSize n m+j*j*cellBits n m)+2*(j*cellBits n m) := by
  induction j with
  | zero =>
    have a : (prefixDeck n m 0 t b).files.space = startSpace n m b :=
      (startDeck_spec n m t b).2.2
    simp [a]
  | succ j ih =>
    have a := (stepDeck_spec (prefixDeck_fits n m j t b)).2.2
    rw [prefixDeck_succ]
    calc
      _ ≤ ((prefixDeck n m j t b).files.space+7*(j*cellBits n m))+
          (7*scans n m j+9*cellBits n m) := by rw [Nat.succ_mul]; omega
      _ ≤ _ := (Nat.add_le_add_right ih _).trans (le_of_eq (by unfold scans; ring))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.prefixDeck_work
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.prefixDeck_space
