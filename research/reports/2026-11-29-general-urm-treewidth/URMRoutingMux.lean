import URMStaticSolver

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
/-- A full cell has one presence bit and two little-endian buses. -/
def cellBits (n m : ℕ) := 1 + ((n+1) + width m)
def muxPrice (n m : ℕ) := 3 * cellBits n m

variable {n m d : ℕ}

/-- Switch the presence bit with exactly the same control as the data. -/
def blend (a : Bool) (x y : Cell n m) : Output (Cell n m) :=
  let z := mux a x.data y.data
  ⟨⟨Bool.xor y.live (a && Bool.xor x.live y.live),z.value⟩,3 + z.gates⟩

theorem blend_value (a : Bool) (x y : Cell n m) :
    (blend a x y).value = if a then x else y := by
  obtain ⟨b,u⟩ := x
  obtain ⟨c,v⟩ := y
  simp only [blend,mux_spec]
  cases a <;> cases b <;> cases c <;> rfl

theorem blend_gates (a : Bool) (x y : Cell n m) :
    (blend a x y).gates = muxPrice n m := by
  simp only [blend,mux,selectBus,muxPrice,cellBits]
  ring

/-- Every position has a physical switch, including on an all-zero
address. Multiple set bits give priority to the smallest index. -/
def route (base : Cell n m) : (d : ℕ) → Bus d → (Fin d → Cell n m) → Output (Cell n m)
  | 0, _, _ => ⟨base,0⟩
  | d+1, a, xs =>
    let tail := route base d (fun i => a i.succ) (fun i => xs i.succ)
    let z := blend (a 0) (xs 0) tail.value
    ⟨z.value,tail.gates + z.gates⟩

theorem route_gates (x : Cell n m) (d : ℕ) (a : Bus d) (xs : Fin d → Cell n m) :
    (route x d a xs).gates = muxPrice n m * d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [route,blend_gates,ih,Nat.mul_succ]

theorem route_empty (x : Cell n m) (d : ℕ) (xs : Fin d → Cell n m) :
    (route x d (zero d) xs).value = x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [route,blend_value,if_neg (show zero (d+1) 0 ≠ true from Bool.false_ne_true)]
    exact ih (fun i => xs i.succ)

def hot (i : Fin d) : Bus d := fun j => decide (j = i)

theorem route_hot (x : Cell n m) (xs : Fin d → Cell n m) (i : Fin d) :
    (route x d (hot i) xs).value = xs i := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases
    · simp [route,blend_value,hot]
    · rename_i i
      have eq : (fun j : Fin d => hot i.succ j.succ) = hot i := by
        funext j
        simp [hot]
      have no : hot i.succ 0 ≠ true := by simp [hot]
      simp only [route,blend_value,if_neg no,eq]
      exact ih (fun j => xs j.succ) i

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.blend_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.blend_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.route_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.route_empty
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.route_hot
