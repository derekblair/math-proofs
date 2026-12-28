import URMRoomFiles
import URMSievePlay

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

open Routing
open Memory.Frame (marks)
variable {A R n m j : ℕ} {u : Deck} {s : HeadTape.Stage}

theorem fresh (d : ℕ) (b : List Bool) :
    Bounded b.length d (Spindle.load ⟨marks d,[]⟩ ⟨b,[]⟩ [] [] [] [] []) := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩ <;>
    simp [Spindle.load,cells,Extent.marks_length]

theorem opening (n m : ℕ) (t b : List Bool) :
    Limits n m b.length 0 (startDeck (kit n m 0) t b).files := by
  have x := (Spindle.copyHead_eq ⟨marks (2+(n+1)),[]⟩ [] [] []).2.1
  have y := (Spindle.copyHead_eq ⟨marks (cellBits n m),[]⟩ [] [] []).2.1
  simp only [startDeck,kit,Spindle.ForkStep.execute_copy,x,y]
  exact ⟨fresh _ b,fresh _ []⟩

theorem step_limits (ok : Fits u n m j s) (h : Limits n m A R u.files) :
    Limits n m A (R+cellBits n m) (stepDeck u).files := by
  have p := (instruction_spec n m j ⟨s.saved,s.pass.rest⟩).1
  let w := (fetch (blockLayout n m j) s.pass.rest).value
  obtain ⟨bits,_,ready,_⟩ := issue_spec ok.files w
  have len := congrArg List.length bits
  rw [record_length] at len
  simp only [stepDeck,ok.time,ok.code,ok.socket,p]
  exact write ready (issue_limits ok.files h w) _ len

theorem last_limits (ok : Fits u n m j s) (h : Limits n m A R u.files) :
    let z := (terminal u).result
    Limits n m A R z.files ∧ cells z.out = cellBits n m := by
  have p := (pin_spec n m j ⟨s.saved,s.pass.rest⟩).1
  let w := (fetch (pinLayout n m j) s.pass.rest).value
  obtain ⟨bits,ready,_⟩ := readPin_spec ok.files w
  have len := congrArg List.length bits
  rw [record_length] at len
  simp only [terminal,ok.time,ok.code,ok.socket,p,portCopy_eq,duplicate_eq]
  exact close ready (read ok.files h _ _) _ len

/-- Physical space after any number of writes. Neither repeated
lookups nor the terminal pass contribute another copy of the file. -/
theorem prefix_limits (n m j : ℕ) (t b : List Bool) :
    Limits n m b.length (j*cellBits n m) (prefixDeck n m j t b).files := by
  induction j with
  | zero => rw [zero_mul]; exact opening n m t b
  | succ j ih =>
    rw [prefixDeck_succ,Nat.succ_mul]
    exact step_limits (prefixDeck_fits n m j t b) ih

theorem end_limits (n m j : ℕ) (t b : List Bool) :
    let z := (terminal (prefixDeck n m j t b)).result
    z.files.space+cells z.out ≤ bound n m b.length (j*cellBits n m)+cellBits n m := by
  obtain ⟨h,out⟩ := last_limits (prefixDeck_fits n m j t b) (prefix_limits n m j t b)
  exact Nat.add_le_add h.space out.le

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.fresh
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.opening
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.step_limits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.last_limits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.prefix_limits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Room.end_limits
