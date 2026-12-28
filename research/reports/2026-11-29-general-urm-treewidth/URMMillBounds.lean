import URMMillPeak

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
open Forest.Stream.Returns (Head putBit getBit)

variable {d r : ℕ}

/-- Physical peak at every individual action, including pauses
between the two pushes. Vacated cells count even after release. -/
theorem product_space (x : Bus d) (y : Bus r) (f : Words) (j : ℕ) :
    let s := start (List.ofFn x) (List.ofFn y) f
    size (after j (.dispatch s)).1 ≤ footprint s+3*d+r := by
  intro s
  obtain ⟨g,tr,_⟩ := run_spec x y f
  have cap := tr.capacity_eq (start_fits (List.ofFn x) (List.ofFn y) f)
  have h := start_capacity (List.ofFn x) (List.ofFn y) f
  simp only [List.length_ofFn] at cap h
  exact (tr.atoms.peak rfl j).trans ((footprint_le _ d r).trans (cap.le.trans h))

theorem fresh_space (x : Bus d) (y : Bus r) (j : ℕ) :
    size (after j (.dispatch (start (List.ofFn x) (List.ofFn y) empty))).1 ≤ 4*d+2*r := by
  have h := product_space x y empty j
  refine h.trans ?_
  simp only [footprint,start,mount,input,empty,Spindle.cells,List.length_ofFn,List.length_nil]
  omega

theorem cost_le (d : ℕ) (one : 1 ≤ d) : cost d d ≤ timesFee d d := by
  have sq : d ≤ d*d := le_mul_of_one_le_right (Nat.zero_le _) one
  rw [cost_eq,times_closed]
  simp only [mul_assoc]
  omega

theorem histogram_cost (m : ℕ) : cost (width m) (width m) ≤ timesFee (width m) (width m) :=
  cost_le _ (by unfold width; exact Nat.succ_le_of_lt (by positivity))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.product_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.fresh_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.cost_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.histogram_cost
