import URMTableRawStack

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw
open KeyBits KeyBits.Canon Linker.Producer URMChoice
variable {b : ℕ}

def gateLimit (b : ℕ) := 5*depth b*(6*b)+widthLimit b

theorem length_bound {u v : ℕ} (hu : u ≤ 3*b) (hv : v ≤ 3*b) :
    5*probeWidth b*(v+rowWidth b u v+1) ≤ widthLimit b := by
  rw [widthLimit_eq hu,rowWidth_affine hu hv,rowWidth_affine hu (le_refl (3*b))]
  have le := Nat.mul_le_mul_right (1+3*depth b) hv
  exact Nat.mul_le_mul_left _ (by omega)

/-- Both dimensions must be maximal for the raw arithmetic
to attain its bound, even on arbitrary fixed contents. -/
theorem fetch_max {u v : ℕ} (hu : u ≤ 3*b) (hv : v ≤ 3*b)
    (x : Bus (rowWidth b u v)) (tail : List Bool) :
    (fetch b (tag u (tag v (List.ofFn x)) ++ tail)).gates = gateLimit b ↔
      u = 3*b ∧ v = 3*b := by
  simp only [fetch_eq hu hv x tail,gateLimit]
  constructor
  · intro eq
    have le := length_bound hu hv
    have pos : 0 < 5*depth b := by unfold depth; positivity
    have sum : 6*b ≤ u+v := by
      by_contra! lt
      have smaller := Nat.mul_lt_mul_of_pos_left lt pos
      omega
    omega
  · rintro ⟨rfl,rfl⟩
    rw [widthLimit_eq (le_refl (3*b)),show 3*b+3*b = 6*b by omega]

theorem gates_bound (u : State b) (good : Good (labelOf u)) : gates u ≤ gateLimit b := by
  have hu : u.1 ≤ 3*b := good.2.1
  have hv : u.2.1 ≤ 3*b := good.2.2.1
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega : u.1+u.2.1 ≤ 6*b))
    (length_bound hu hv)

theorem raw_length (m : ℕ) (t : Tree b) : (rawStates m t).length ≤ 2^attemptBits b := by
  let X := (base m : Word m)
  have len := congrArg List.length (incoming_labels X t)
  simp only [mapKeys,List.length_map] at len
  rw [rawStates,List.length_map,len]
  exact (incoming_length X t).trans (attempts_power b)

/-- Raw arithmetic scales with emissions, independently of how
deeply each insertion searches the table. -/
theorem nodeCost_rows (m : ℕ) (t : Tree b) :
    nodeCost m t ≤ (rawStates m t).length * gateLimit b := by
  let xs := rawStates m t
  calc
    (xs.map gates).sum ≤ (xs.map fun _ => gateLimit b).sum :=
      List.sum_le_sum fun u hu => gates_bound u (labels_good m t u hu)
    _ = xs.length * gateLimit b := by simp

theorem nodeCost_bound (m : ℕ) (t : Tree b) :
    nodeCost m t ≤ gateLimit b * 2^attemptBits b := by
  rw [mul_comm (gateLimit b)]
  exact (nodeCost_rows m t).trans (Nat.mul_le_mul_right _ (raw_length m t))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.length_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.fetch_max
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.gates_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.raw_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.nodeCost_rows
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Raw.nodeCost_bound
