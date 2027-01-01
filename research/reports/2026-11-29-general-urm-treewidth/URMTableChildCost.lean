import URMTableChildRewind
import URMTablePairs

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Child
open Linker.Producer
variable {b : ℕ}

/-- The second table is scanned once per first-table row. This sum
counts occurrences, including repeated right scans of the same tape. -/
def scans (m : ℕ) (price : List (State b) → ℕ) : Tree b → ℕ
  | .empty => 0
  | .add _ t | .drop _ t | .edge _ _ _ _ _ t => price (keys m t)
  | .join l r => price (keys m l) + (keys m l).length * price (keys m r)

/-- Reserve output tag tests once per raw emission, independently
of the number of times the parent later scans this table. -/
def nodeTests (m : ℕ) (t : Tree b) :=
  scans m (twice Raw.carries) t + Raw.nodeTests m t + 3*Tags.count (rawStates m t)

/-- Markers, tags and carries fit in the existing two-pass position
budget. The empty tape still pays for two stop decisions. -/
theorem control_budget (xs : List (State b)) (good : ∀ x ∈ xs, Good x) :
    2*checks xs + twice Raw.carries xs ≤ (xs.length+1) * insertTests b := by
  rw [twice,← mul_add,Raw.controls]
  have bits := (lengths xs good).1
  have room : (xs.length+1) * insertTests b =
      4*(xs.length*(KeyBits.keyWidth b+1)) + 2*xs.length + 4*KeyBits.keyWidth b + 6 := by
    unfold insertTests
    ring
  rw [room]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Child
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Child.control_budget
