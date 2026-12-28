import URMTableRawFetch

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
open KeyBits Sequential TableTape
variable {h : ℕ}

/-- One input bit supplies the next available lane. Discard
overrun on inconsistent dimensions, and pad an early stop. -/
def putLane : (k : ℕ) → Bool → Bus (k-1) → Bus k
  | 0, _, _ => Fin.elim0
  | _+1, y, v => Fin.cases y v

theorem lane_eq (k : ℕ) (y : Bool) (ys : List Bool) :
    putLane k y (Raw.ports ys) = Raw.ports (y::ys) := by
  funext i
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    cases i using Fin.cases <;>
      simp [putLane,Raw.ports,Fin.val_succ,List.getElem?_cons_succ]

theorem no_lanes (k : ℕ) : zero k = Raw.ports [] := by
  funext i
  simp [zero,Raw.ports]

/-- The carry, including the final failed decrement, controls
input consumption. The number of ports is a layout parameter.
There is no variable-length field buffer to index. -/
def tap (k : ℕ) (x : Bus h) (xs : List Bool) : Raw.Meter (Readout (Bus k)) :=
  let z := TableTape.down x
  if z.value.2 then
    match xs with
    | [] => ⟨⟨zero k,[],0⟩,z.gates,1⟩
    | y::ys =>
      let t := tap (k-1) z.value.1 ys
      ⟨⟨putLane k y t.value.value,t.value.rest,t.value.reads+1⟩,z.gates+t.gates,t.tests+1⟩
  else ⟨⟨zero k,xs,0⟩,z.gates,1⟩
termination_by structural xs

theorem tap_eq (k : ℕ) (x : Bus h) (xs : List Bool) :
    tap k x xs =
      let z := Raw.fixed x xs
      ⟨⟨Raw.ports z.value.value,z.value.rest,z.value.reads⟩,z.gates,z.tests⟩ := by
  induction xs generalizing k x with
  | nil =>
    rw [tap,Raw.fixed]
    cases e : (TableTape.down x).value.2 <;> simp [e,no_lanes]
  | cons y ys ih =>
    rw [tap,Raw.fixed]
    cases e : (TableTape.down x).value.2 <;> simp only [e,Bool.false_eq_true,if_false,
      if_true,if_pos (rfl : true = true),no_lanes,ih,lane_eq]

theorem tap_bus {k : ℕ} (x : Bus k) (tail : List Bool) (fit : k < 2^h) :
    tap k (digits h k) (List.ofFn x ++ tail) =
      ⟨⟨x,tail,k⟩,5*h*(k+1),k+1⟩ := by
  simp only [tap_eq,Raw.fixed_bus x tail fit,Raw.ports_eq]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.lane_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.no_lanes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.tap_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.tap_bus
