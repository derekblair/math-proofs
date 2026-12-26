import URMRoutingFields

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
variable {n m : ℕ}

theorem equal_wins (n : ℕ) (x y : Bus (n+1)) :
    ((wins n x y).value && (wins n y x).value) = true ↔ score n x = score n y := by
  rw [Bool.and_eq_true,wins_spec,wins_spec,decide_eq_true_eq,decide_eq_true_eq,
    max_comm (score n y) (score n x)]
  constructor
  · exact fun h => h.1.trans h.2.symm
  · intro e
    rw [e,max_self]
    exact ⟨rfl,rfl⟩

/-- Compare with the original score and sum the selected fields.
Even absent or suboptimal answers run the whole arithmetic path. -/
def scalar (w : Bus (n+1)) (k : Bus (m+1)) (y : Cell n m) : Output (Bus (m+1)) :=
  let l := wins n y.data.objective w
  let r := wins n w y.data.objective
  let count := accumulate (m+1) (paddedBits k) (fields m y.data.residue) (m+1)
  let z := mask (m+1) (y.live && (l.value && r.value)) count.value
  ⟨z.value,l.gates + r.gates + 2 + count.gates + z.gates⟩

def scalarPrice (n m : ℕ) := 12*(n+1) + 2 + 6*(m+1)*(m+1) + (m+1)

theorem scalar_gates (w : Bus (n+1)) (k : Bus (m+1)) (y : Cell n m) :
    (scalar w k y).gates = scalarPrice n m := by
  simp only [scalar,mask,wins_gates,accumulate_gates,scalarPrice]
  ring

theorem scalar_value (w : Bus (n+1)) (k : Option ℕ) (y : Cell n m)
    (fit : ∀ v, readCell y = some v → Radix.read m v.2 k < base m) :
    number (m+1) (scalar w (sizeBits m k) y).value =
      match readCell y with
      | none => 0
      | some v => if v.1 = score n w then Radix.read m v.2 k else 0 := by
  simp only [scalar,mask_spec,bit]
  cases h : y.live with
  | false => simp [readCell,h]
  | true =>
    have small := fit (readValue y.data) (by rw [readCell,if_pos h])
    have total := selected_sum m y.data.residue k
    have exactSum := accumulate_value (m+1) (paddedBits (sizeBits m k))
      (fields m y.data.residue) (m+1) (total.trans_lt small)
    simp only [h,Bool.true_and,equal_wins,readCell,if_true,exactSum,total,readValue]
    by_cases eq : score n y.data.objective = score n w <;> simp [eq]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.equal_wins
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.scalar_gates
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Routing.scalar_value
