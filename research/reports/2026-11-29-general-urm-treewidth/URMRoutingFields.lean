import URMRoutingSolver

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
open Finset
variable {d n m : ℕ}

theorem add_exact (x y : Bus d) (fit : number d x + number d y < 2^d) :
    number d (add d x y).value = number d x + number d y := by
  rcases add_range d x y with eq|wrap
  · exact eq.symm
  · omega

/-- Prefix sums of masked buses. Activating one field or every
field has the same price. Indices in this loop are fixed wires. -/
def accumulate (d : ℕ) (a : ℕ → Bool) (x : ℕ → Bus d) : ℕ → Output (Bus d)
  | 0 => ⟨zero d,0⟩
  | j+1 =>
    let p := accumulate d a x j
    let v := mask d (a j) (x j)
    let z := add d p.value v.value
    ⟨z.value,p.gates + v.gates + z.gates⟩

theorem accumulate_gates (d : ℕ) (a : ℕ → Bool) (x : ℕ → Bus d) (k : ℕ) :
    (accumulate d a x k).gates = 6*d*k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    simp only [accumulate,ih,add_gates,mask]
    ring

theorem accumulate_value (d : ℕ) (a : ℕ → Bool) (x : ℕ → Bus d) (k : ℕ)
    (fit : (∑ i ∈ range k, bit (a i) * number d (x i)) < 2^d) :
    number d (accumulate d a x k).value = ∑ i ∈ range k, bit (a i) * number d (x i) := by
  induction k with
  | zero => simp [accumulate,number_zero]
  | succ j ih =>
    rw [sum_range_succ] at fit ⊢
    have prev := ih (by omega)
    have step := add_exact (accumulate d a x j).value (mask d (a j) (x j)).value
      (by rw [prev,mask_spec]; exact fit)
    change number d (add d (accumulate d a x j).value (mask d (a j) (x j)).value).value = _
    rw [step,prev,mask_spec]

def fields (m : ℕ) (x : Bus (width m)) (i : ℕ) : Bus (m+1) :=
  if h : i < m+1 then fieldBits m x ⟨i,h⟩ else zero (m+1)

def sizeBits (m : ℕ) (k : Option ℕ) : Bus (m+1) := fun i =>
  match k with
  | none => true
  | some j => decide (i.val = j)

theorem fields_value (m : ℕ) (x : Bus (width m)) (i : ℕ) :
    number (m+1) (fields m x i) = field m (decode m x) i := by
  by_cases h : i < m+1
  · rw [fields,dif_pos h,field,if_pos (Nat.le_of_lt_succ h)]
    exact fieldBits_spec m x ⟨i,h⟩
  · rw [fields,dif_neg h,number_zero,field,if_neg (show ¬ i ≤ m by omega)]

theorem selected_sum (m : ℕ) (x : Bus (width m)) (k : Option ℕ) :
    (∑ i ∈ range (m+1), bit (paddedBits (sizeBits m k) i) * number (m+1) (fields m x i)) =
      Radix.read m (decode m x) k := by
  cases k with
  | none =>
    rw [Radix.read]
    refine sum_congr rfl fun i hi => ?_
    rw [paddedBits,dif_pos (mem_range.mp hi),fields_value]
    simp [sizeBits,bit]
  | some j =>
    have eq : (∑ i ∈ range (m+1), if i = j then field m (decode m x) i else 0) =
        field m (decode m x) j := by
      rw [sum_ite_eq',mem_range]
      split
      · rfl
      next h => rw [field,if_neg (show ¬ j ≤ m by omega)]
    rw [Radix.read,← eq]
    refine sum_congr rfl fun i hi => ?_
    rw [paddedBits,dif_pos (mem_range.mp hi),fields_value]
    by_cases e : i = j <;> simp [sizeBits,bit,e]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.add_exact
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.accumulate_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.accumulate_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.fields_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.selected_sum
