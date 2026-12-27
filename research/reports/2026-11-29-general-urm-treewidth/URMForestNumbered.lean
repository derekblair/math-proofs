import URMForestGuard
import URMSize

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
open Finset
variable {b v m : ℕ}

def depth (b : ℕ) := Nat.log 2 (7*b+1) + 1

theorem capacity (b : ℕ) : 7*b+1 < 2^depth b :=
  Nat.lt_pow_succ_log_self (by decide : 1 < 2) _

/-- Input interface to a scan. Forming these words from a child row
or an order extension is a separate operation. -/
def numbered (b : ℕ) (p : Fin m → Fin v × Fin v) (w : Fin m → Weight) :=
  test (fun x => digits (depth b) (endpoint p x).val) (fun i => word (depth b) (w i))

def FitsScan (b v : ℕ) (w : Fin m → Weight) :=
  v ≤ 7*b+1 ∧ ∀ i, (ofLex (w i)).1 ≤ 7*b+1

theorem numbered_spec (p : Fin m → Fin v × Fin v) (w : Fin m → Weight) (fit : FitsScan b v w) :
    let z := numbered b p w
    let kept := accepted p w (fun e => e ∈ (univ : Finset (Fin m)))
    (∀ i, z.value.1 i = true ↔ i ∈ kept) ∧
    (z.value.2 = true ↔ ∀ i, (ofLex (w i)).2 = false → i ∈ kept) := by
  have size (x : Port m) : (endpoint p x).val < 2^depth b :=
    ((endpoint p x).isLt.trans_le fit.1).trans (capacity b)
  apply test_spec p w (fun x => digits (depth b) (endpoint p x).val)
  · intro x y
    constructor
    · intro h
      have eq := congrArg (number (depth b)) h
      rw [number_digits _ _ (size x),number_digits _ _ (size y)] at eq
      exact Fin.ext eq
    · intro h
      rw [h]
  · exact fun i => (fit.2 i).trans_lt (capacity b)

def scanLimit (b : ℕ) := testPrice (6*b+1) (depth b)

theorem numbered_gates (b : ℕ) (p : Fin m → Fin v × Fin v) (w : Fin m → Weight) :
    (numbered b p w).gates = testPrice m (depth b) :=
  test_gates (fun x => digits (depth b) (endpoint p x).val) (fun i => word (depth b) (w i))

theorem price_le (hm : m ≤ 6*b+1) : testPrice m (depth b) ≤ scanLimit b := by
  unfold scanLimit testPrice price
  gcongr

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.capacity
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.numbered_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.numbered_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.price_le
