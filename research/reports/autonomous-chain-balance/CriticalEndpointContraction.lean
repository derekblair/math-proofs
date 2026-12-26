import Init
namespace CriticalEndpointContraction

/-- Scaled tail bound in an overlapping rectangle; real-volume proof is in the report. -/
theorem overlap_bound (u v A B : Nat) (ha : u + v ≤ A) (hb : u + v ≤ B) :
    (u + v) * (u + v) ≤ v * A + u * B := by
  calc
    (u + v) * (u + v) = v * (u + v) + u * (u + v) := by
      rw [← Nat.add_mul, Nat.add_comm v u]
    _ ≤ v * A + u * B :=
      Nat.add_le_add (Nat.mul_le_mul_left v ha) (Nat.mul_le_mul_left u hb)

theorem overlap_strict_left (u v A B : Nat)
    (ha : u + v < A) (hb : u + v ≤ B) (hv : 0 < v) :
    (u + v) * (u + v) < v * A + u * B := by
  have h : v * (u + v) < v * A := Nat.mul_lt_mul_of_pos_left ha hv
  have h' : u * (u + v) ≤ u * B := Nat.mul_le_mul_left u hb
  calc
    (u + v) * (u + v) = v * (u + v) + u * (u + v) := by
      rw [← Nat.add_mul, Nat.add_comm v u]
    _ < v * A + u * B := by omega

#print axioms overlap_bound
#print axioms overlap_strict_left

/-- Summing the two exterior-order swap injections contracts the marked inversion. -/
theorem exterior_swap_bound (acb bac bca cab cba : Nat)
    (h1 : bca ≤ bac) (h2 : cab ≤ acb) :
    2 * (bca + cab + cba) ≤ (bac + bca + cba) + (acb + cab + cba) := by omega

theorem exterior_swap_strict (acb bac bca cab cba : Nat)
    (h1 : bca ≤ bac) (h2 : cab ≤ acb) (hs : bca < bac ∨ cab < acb) :
    2 * (bca + cab + cba) < (bac + bca + cba) + (acb + cab + cba) := by omega

#print axioms exterior_swap_bound
#print axioms exterior_swap_strict

/-- Numerators from a decomposition at backbone anchors in the explicit 223-point fixture. -/
def choose (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => choose n k * (n-k) / (k+1)

def nested (releasedAt : Nat) : Nat :=
  (List.range 10).foldl (fun s j =>
    (List.range 10).foldl (fun t i =>
      t + choose (releasedAt-1+j) j *
          choose (115-releasedAt+i+9-j) i *
          choose (115-releasedAt+9-j) (9-j) *
          choose (98-i) (9-i)) s) 0

def reversed : Nat :=
  (List.range 116).foldl (fun s t => s + choose (t+8) 8 * choose (214-max 90 t) 9) 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem marked_counts :
    nested 90 = 234905028726770229262050460 ∧
    nested 103 = 78255692320220674159960085 ∧
    reversed = 78383870920494319995202531 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem wrong_midpoint :
    3 * nested 103 < nested 90 ∧
    nested 90 < 3 * reversed ∧
    2 * reversed < nested 90 := by decide

#print axioms marked_counts
#print axioms wrong_midpoint

end CriticalEndpointContraction
