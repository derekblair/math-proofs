import URMStorageStep

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

def drive : List Bool → List Bool → Deck → Head × Deck
  | [], f, u => (⟨[],f⟩,u)
  | b::bs, f, u => drive bs (b::f) (stepDeck u)

def consume (r : Head) (u : Deck) := drive r.live r.free u

theorem consume_step (r : Head) (u : Deck) :
    consume r u =
      match getBit r with
      | none => (r,u)
      | some (_,q) => consume q (stepDeck u) := by
  obtain ⟨xs,f⟩ := r
  cases xs <;> rfl

theorem drive_end (xs f : List Bool) (u : Deck) :
    (drive xs f u).1.live = [] ∧ cells (drive xs f u).1 = cells ⟨xs,f⟩ := by
  induction xs generalizing f u with
  | nil => exact ⟨rfl,rfl⟩
  | cons b xs ih =>
    obtain ⟨endPos,room⟩ := ih (b::f) (stepDeck u)
    refine ⟨endPos,room.trans ?_⟩
    simp only [cells,List.length_cons]
    omega

theorem drive_succ (j : ℕ) (f : List Bool) (u : Deck) :
    (drive (marks (j+1)) f u).2 = stepDeck (drive (marks j) f u).2 := by
  induction j generalizing f u with
  | zero => rfl
  | succ j ih =>
    rw [marks_succ (j+1),drive,ih,marks_succ j,drive]

def prefixDeck (n m j : ℕ) (t b : List Bool) :=
  (drive (marks j) [] (startDeck (kit n m 0) t b)).2

theorem prefixDeck_succ (n m j : ℕ) (t b : List Bool) :
    prefixDeck n m (j+1) t b = stepDeck (prefixDeck n m j t b) := drive_succ j _ _

theorem prefixDeck_fits (n m j : ℕ) (t b : List Bool) :
    Fits (prefixDeck n m j t b) n m j (HeadTape.execute n m j t b) := by
  induction j with
  | zero => exact (startDeck_spec n m t b).1
  | succ j ih =>
    rw [prefixDeck_succ,HeadTape.execute_succ]
    exact (stepDeck_spec ih).1

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.consume_step
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.drive_end
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.drive_succ
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.prefixDeck_succ
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.prefixDeck_fits
