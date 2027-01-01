import URMStorageArithmetic
import URMStorageControlPick

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

theorem hit_width (bs : List Bool) (d : ℕ) (h : Cursor) (p : ℕ) (row : List Bool)
    (e : (gather bs (marks d) h none p).hit = some row) : row.length = d := by
  induction bs generalizing h p with
  | nil => cases e
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [gather,Spindle.read_eq,field_eq,keep] at e
      exact ih _ _ e
    | true =>
      simp only [gather,Spindle.read_eq,field_eq,keep,locked,Option.some.injEq] at e
      rw [← e,List.length_ofFn]

/-- On a miss retire the socket clock copy. On a hit use it
for the split, clearing the old flag and old score. -/
def chooseEdge (u base : List Bool) : Option (List Bool) → List Bool × ℕ
  | none => (base,(Spindle.drain ⟨u,[]⟩).2)
  | some row =>
    let z := replaceScore u base row
    (z.1.live,z.2)

theorem chooseEdge_eq (u base : List Bool) (hit : Option (List Bool)) :
    (chooseEdge u base hit).1 = resolve base (applyEdge u base) hit := by
  cases hit with
  | none => rfl
  | some row => exact (replaceScore_spec u base row).1

def edgeBudget (n m : ℕ) :=
  splitFee (2+(n+1))+(12*cellBits n m+4)+2*(3*cellBits n m+1)+(3*cellBits n m+2)

/-- Keep one hit test and a full drain in reserve until the register pass. -/
theorem chooseEdge_room {n m : ℕ} (x : Cell n m) (bs : List Bool) (h : Cursor) :
    let d := 2+(n+1)
    let hit := (gather bs (marks d) h none 0).hit
    forkFee d+(chooseEdge (marks d) (record (cellLayout n m) x) hit).2+
      (3*cellBits n m+2) ≤ edgeBudget n m := by
  dsimp only
  cases e : (gather bs (marks (2+(n+1))) h none 0).hit with
  | none =>
    have fee := (Spindle.drain_eq ⟨marks (2+(n+1)),[]⟩).2.1
    simp only [chooseEdge,fee,Extent.marks_length,edgeBudget,splitFee]
    omega
  | some row =>
    have a := replaceScore_le x row (hit_width bs _ h 0 row e)
    simp only [Extent.marks_length] at a
    exact Nat.add_le_add_right a _

theorem chooseEdge_le {n m : ℕ} (x : Cell n m) (bs : List Bool) (h : Cursor) :
    let d := 2+(n+1)
    let hit := (gather bs (marks d) h none 0).hit
    forkFee d+(chooseEdge (marks d) (record (cellLayout n m) x) hit).2 ≤ edgeBudget n m :=
  (Nat.le_add_right _ _).trans (chooseEdge_room x bs h)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.hit_width
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.chooseEdge_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.chooseEdge_room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.chooseEdge_le
