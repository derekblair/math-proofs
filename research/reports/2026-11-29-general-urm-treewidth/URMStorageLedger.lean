import URMStoragePortBill
import URMStoragePlay

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

structure Bill where
  storage : ℕ
  ports : ℕ

def Bill.add (x y : Bill) : Bill := ⟨x.storage+y.storage,x.ports+y.ports⟩

def covered (x : Bill) (p : ℕ) := x.storage ≤ p ∧ x.ports ≤ 8*p

theorem cover_add {x y : Bill} {p q : ℕ} (h : covered x p) (g : covered y q) :
    covered (x.add y) (p+q) := by
  refine ⟨Nat.add_le_add h.1 g.1,?_⟩
  rw [mul_add]
  exact Nat.add_le_add h.2 g.2

theorem cover_flat (p : ℕ) : covered ⟨p,0⟩ p := ⟨le_rfl,Nat.zero_le _⟩

theorem prefix_ports (n m r : ℕ) (t b : List Bool) :
    (prefixDeck n m r t b).ports ≤ r*localFee n m := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    rw [prefixDeck_succ,Nat.succ_mul]
    exact (step_ports (prefixDeck_fits n m j t b)).trans (Nat.add_le_add_right ih _)

/-- Retain both meters of the same execution. The caller still
has one target extraction or one objective test to perform. -/
def measuredPlay (u : Kit) (t b : List Bool) : PlayedBits × Bill :=
  let x := consume ⟨u.steps,[]⟩ (startDeck u t b)
  let y := terminal x.2
  let z := report y
  (z.1,⟨z.2,y.ports⟩)

theorem measuredPlay_spec (n m r : ℕ) (t b : List Bool) :
    let z := measuredPlay (kit n m r) t b
    z.1 = playBits (kit n m r) t b ∧ z.2.storage ≤ reserve n m r ∧
      z.2.ports ≤ r*localFee n m+edgeBudget n m := by
  obtain ⟨out,work⟩ := Storage.play_spec n m r t b
  have h := terminal_ports (prefixDeck_fits n m r t b)
  exact ⟨out,work,h.trans (Nat.add_le_add_right (prefix_ports n m r t b) _)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.cover_add
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.cover_flat
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.prefix_ports
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.measuredPlay_spec
