import URMFusedPorts

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch
open Sequential Stream.Fused
variable {h : ℕ}

/-- The child scan needs both the fixed ports and the original
bits for the opposite stack. One carry controls both destinations.
Even bits beyond the declared ports are copied. -/
def tee (k : ℕ) (x : Bus h) (xs : List Bool) :
    Raw.Meter (Readout (Bus k)) × List Bool :=
  let z := TableTape.down x
  if z.value.2 then
    match xs with
    | [] => (⟨⟨zero k,[],0⟩,z.gates,1⟩,[])
    | y::ys =>
      let t := tee (k-1) z.value.1 ys
      let a := t.1
      (⟨⟨putLane k y a.value.value,a.value.rest,a.value.reads+1⟩,
        z.gates+a.gates,a.tests+1⟩,y::t.2)
  else (⟨⟨zero k,xs,0⟩,z.gates,1⟩,[])
termination_by structural xs

theorem tee_eq (k : ℕ) (x : Bus h) (xs : List Bool) :
    tee k x xs =
      let z := Raw.fixed x xs
      (⟨⟨Raw.ports z.value.value,z.value.rest,z.value.reads⟩,z.gates,z.tests⟩,z.value.value) := by
  induction xs generalizing k x with
  | nil =>
    rw [tee,Raw.fixed]
    cases e : (TableTape.down x).value.2 <;> simp [e,no_lanes]
  | cons y ys ih =>
    rw [tee,Raw.fixed]
    cases e : (TableTape.down x).value.2 <;> simp only [e,Bool.false_eq_true,if_false,
      if_true,if_pos (rfl : true = true),no_lanes,ih,lane_eq]

theorem tee_port (k : ℕ) (x : Bus h) (xs : List Bool) :
    (tee k x xs).1 = tap k x xs := by
  simp only [tee_eq,tap_eq]

theorem tee_bus {k : ℕ} (x : Bus k) (tail : List Bool) (fit : k < 2^h) :
    tee k (digits h k) (List.ofFn x ++ tail) =
      (⟨⟨x,tail,k⟩,5*h*(k+1),k+1⟩,List.ofFn x) := by
  simp only [tee_eq,Raw.fixed_bus x tail fit,Raw.ports_eq]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.tee_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.tee_port
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.tee_bus
