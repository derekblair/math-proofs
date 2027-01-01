import URMStorageReturn

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

/-- The same initial two packs run all the way through the last
pin. Count the separate answer head at handoff. -/
theorem terminal_space (n m r : ℕ) (t b : List Bool) :
    let z := (terminal (prefixDeck n m r t b)).result
    z.files.space+cells z.out ≤ startSpace n m b+
      7*((3*r+1)*bankSize n m+r*r*cellBits n m)+2*writeCost n m r := by
  have a := prefixDeck_space n m r t b
  have h := (terminal_spec (prefixDeck_fits n m r t b)).2.2
  refine h.trans ?_
  rw [show (3*r+1)*bankSize n m = 3*r*bankSize n m+bankSize n m by ring,
    writeCost,Nat.succ_mul]
  omega

def storageLimit (n m r : ℕ) :=
  let a := readCost n m r
  opening n m+(32*a+9*HeadTape.offers m r+29*r+12)+
    (10*writeCost n m r+2*(r+1))+(5*r+1)+(5*a+1)+(3*(r*cellBits n m)+1)

theorem storageLimit_le (n m r : ℕ) : storageLimit n m r ≤ reserve n m r := by
  have h := (offers_le n m r).2
  have g := cell_ge n m
  simp only [storageLimit,opening,forkFee,reserve,writeCost,Nat.succ_mul]
  omega

theorem report_le (n m r : ℕ) (t b : List Bool) :
    (report (terminal (prefixDeck n m r t b))).2 ≤ storageLimit n m r := by
  have a := prefixDeck_work n m r t b
  obtain ⟨ok,price,_⟩ := terminal_spec (prefixDeck_fits n m r t b)
  have rewind := (back_spec n m r t b).2.2
  have pass := (HeadTape.execute_spec n m r t b).1
  rw [pass,(HeadTape.stack_extent n m r t b).1] at price
  unfold lastPrice at price
  have w : writeCost n m r = r*cellBits n m+cellBits n m := Nat.succ_mul _ _
  simp only [report,ok.pos,storageLimit,HeadTape.offers,w]
  have h := reads_eq n m r
  rw [show (3*r+1)*m = 3*r*m+m by ring]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.terminal_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.storageLimit_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.report_le
