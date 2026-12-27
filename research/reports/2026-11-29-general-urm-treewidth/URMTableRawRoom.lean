import URMCodeAllowance
import URMTableRawFetch

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw
open KeyBits
variable {b h : ℕ}

/-- Even a short source returns a prefix. One last carry test
is charged whether the length expires or the source ends. -/
theorem fixed_accounting (x : Bus h) (xs : List Bool) :
    let z := fixed x xs
    z.value.value ++ z.value.rest = xs ∧
    z.value.reads = z.value.value.length ∧
    z.tests = z.value.reads+1 ∧ z.gates = 5*h*z.tests := by
  induction xs generalizing x with
  | nil =>
    rw [fixed]
    cases e : (down x).value.2 <;> simp [e,down_gates]
  | cons y ys ih =>
    rw [fixed]
    cases e : (down x).value.2 with
    | false => simp [e,down_gates]
    | true =>
      obtain ⟨bits,reads,tests,gates⟩ := ih (down x).value.1
      simp only [e,if_true,if_pos (rfl : true = true),List.cons_append,List.length_cons,down_gates]
      refine ⟨congrArg (List.cons y) bits,congrArg Nat.succ reads,congrArg Nat.succ tests,?_⟩
      rw [gates]
      ring

/-- The raw buffer has the same logical bit bound as one untagged
child record. This excludes allocation and indexing of the list. -/
theorem fixed_room {u v : ℕ} (hu : u ≤ 3*b) (hv : v ≤ 3*b)
    (x : Bus (rowWidth b u v)) (tail : List Bool) :
    let z := fixed (digits (probeWidth b) (rowWidth b u v)) (List.ofFn x ++ tail)
    z.value.value.length ≤ CodeGen.rowLimit b ∧
      (z.tests = CodeGen.rowLimit b + 1 ↔ v = 3*b) := by
  have size := frame_length hu hv
  have room : keyWidth b < 2^probeWidth b :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have fit : rowWidth b u v < 2^probeWidth b := by omega
  simp only [fixed_bus x tail fit,List.length_ofFn]
  refine ⟨CodeGen.row_bound hu hv,?_⟩
  have top : rowWidth b u (3*b) = CodeGen.rowLimit b := by
    rw [CodeGen.row_width hu (le_refl (3*b)),CodeGen.rowLimit]
    ring
  rw [← top,CodeGen.row_width hu hv,CodeGen.row_width hu (le_refl (3*b))]
  have le := Nat.mul_le_mul_right (depth b) (show b+3*v ≤ b+3*(3*b) by omega)
  constructor
  · intro eq
    omega
  · intro eq
    rw [eq]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.fixed_accounting
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.fixed_room
