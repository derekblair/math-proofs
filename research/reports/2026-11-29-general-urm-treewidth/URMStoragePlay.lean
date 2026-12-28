import URMStoragePrice
import URMRawUniform

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

/-- No block count or numeric widths as inputs. All integer
fields are ledger entries. The session uses the returned
program, bank and four clocks for its next call. -/
def play (u : Kit) (t b : List Bool) : PlayedBits × ℕ :=
  let z := consume ⟨u.steps,[]⟩ (startDeck u t b)
  report (terminal z.2)

theorem play_spec (n m r : ℕ) (t b : List Bool) :
    (Storage.play (kit n m r) t b).1 = playBits (kit n m r) t b ∧
      (Storage.play (kit n m r) t b).2 ≤ reserve n m r := by
  have h := (terminal_spec (prefixDeck_fits n m r t b)).1
  exact ⟨report_eq h,(report_le n m r t b).trans (storageLimit_le n m r)⟩

theorem play_complete {n m r : ℕ} (t b : List Bool) (len : t.length = tapeBits n m r) :
    let z := Storage.play (kit n m r) t b
    z.1.rest = [] ∧ z.1.code = t ∧ z.1.bank = b ∧ z.1.released = [] ∧
      z.1.next = kit n m r ∧ z.2 ≤ allowance z.1 := by
  obtain ⟨eq,paid⟩ := play_spec n m r t b
  dsimp only
  rw [eq,allowance_eq]
  refine ⟨no_suffix t b len,?_,?_,?_,?_,paid⟩ <;> rw [playBits_eq]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.play_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.play_complete
