import Mathlib

/-! Exact arithmetic certificates for the fully crossed radius-two split.
The source and sink bundles have a,b arms, sizes Y,X, and slacks u,v. -/

namespace Sumner.DiameterFour

def arms (a b : ℕ) : ℕ := a + b
def half (X Y a b : ℕ) : ℕ := X + Y + arms a b
def hostOrder (X Y a b : ℕ) : ℕ := 2 * half X Y a b

/-- A degree cannot satisfy both of the two complementary bad-center
    inequalities. The scores here are actual full-host scores. -/
theorem low_high_disjoint (X Y a b u v indeg outdeg : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hu : u ≤ Y) (hv : v ≤ X)
    (total : indeg + outdeg = hostOrder X Y a b - 1) :
    ¬ (outdeg < X + v ∧ indeg < Y + u) := by
  simp only [hostOrder,half,arms] at total
  omega

/-- Peripheral pivots translate the forbidden large degree into
    the global opposite floor used by both queue arguments. -/
theorem peripheral_opposite_floor (X Y a b y indeg outdeg : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hy : y ≤ Y)
    (total : indeg + outdeg = hostOrder X Y a b - 1)
    (outCap : outdeg ≤ 2 * (half X Y a b - y) - 3) :
    2*y + 2 ≤ indeg := by
  simp only [hostOrder,half,arms] at *
  omega

/-- The lower class sizes obtained from the opposite upper sizes and
    the exact partition of the host. Subtraction is avoided in the
    reusable statements. -/
theorem partition_lower_bounds (X Y a b u v l h : ℕ)
    (ha : 0 < a) (hb : 0 < b) (haY : a ≤ Y) (hbX : b ≤ X)
    (partition : l + h = hostOrder X Y a b)
    (upperL : l ≤ 2 * (X + v) - 1)
    (upperH : h ≤ 2 * (Y + u) - 1) :
    2 * X + 2 * arms a b + 1 ≤ l + 2 * u ∧
    2 * Y + 2 * arms a b + 1 ≤ h + 2 * v := by
  simp only [hostOrder,half,arms] at *
  omega

/-- A low vertex has the claimed indegree floor; a high vertex has
    the dual outdegree floor. The additive form avoids Nat underflow. -/
theorem partition_degree_floors (X Y a b u v indeg outdeg : ℕ)
    (ha : 0 < a) (hb : 0 < b)
    (degree : indeg + outdeg = hostOrder X Y a b - 1) :
    (outdeg < X + v → X + 2 * Y + 2 * arms a b ≤ indeg + v) ∧
    (indeg < Y + u → 2 * X + Y + 2 * arms a b ≤ outdeg + u) := by
  simp only [hostOrder,half,arms] at *
  omega

/-- The moderate score partition: the two class-size bounds, both
    n−1 score floors, and one cross-class quota necessarily hold. -/
theorem moderate_partition (X Y a b u v l h : ℕ)
    (ha : 0 < a) (hb : 0 < b)
    (partition : l + h = hostOrder X Y a b)
    (lowerL : 2 * X + 2 * arms a b + 1 ≤ l + 2 * u)
    (lowerH : 2 * Y + 2 * arms a b + 1 ≤ h + 2 * v)
    (moderateU : u ≤ X + a) (moderateV : v ≤ Y + b) :
    (2 * b + 1 ≤ l) ∧ (2 * a + 1 ≤ h) ∧
    (half X Y a b + u ≤ 2 * X + Y + 2 * arms a b) ∧
    (half X Y a b + v ≤ X + 2 * Y + 2 * arms a b) ∧
    ((X + v + a - 1 ≤ h) ∨ (Y + u + b - 1 ≤ l)) := by
  simp only [hostOrder,half,arms] at *
  omega

/-- Actual sorted maximizing prefix gives j times the current leaf
    count as a lower bound on the total leaf demand. -/
theorem sorted_prefix_product (pre tail : List ℕ) (y : ℕ)
    (sorted : ∀ z ∈ pre, y ≤ z) :
    (pre.length + 1) * y ≤ (pre ++ y :: tail).sum := by
  have hpre : pre.length * y ≤ pre.sum := by
    clear tail
    induction pre with
    | nil => simp
    | cons z pre ih =>
      have h := sorted z (by simp)
      have hh := ih (fun z hz => sorted z (by simp [hz]))
      simp only [List.length_cons, List.sum_cons, Nat.add_mul]
      omega
  rw [List.sum_append, List.sum_cons, Nat.add_mul]
  omega

/-- Convert a queue maximum realized by a literal prefix into its
    slack identity, while accounting exactly for the unused suffix. -/
theorem maximizing_prefix_slack (pre tail : List ℕ) (y P Y u : ℕ)
    (capacity : P = pre.sum + pre.length + 2 * y)
    (total : Y = (pre ++ y :: tail).sum)
    (admissible : Y ≤ P) (slack : u = P - Y) :
    u + tail.sum + 1 = y + (pre.length + 1) := by
  rw [List.sum_append, List.sum_cons] at total
  omega

/-- If the queue capacity exceeds the first-term threshold, any literal
    maximizing prefix is nonempty, giving j≥2 exactly. -/
theorem nonfirst_maximizing_prefix (pre tail : List ℕ) (y y₁ P : ℕ)
    (head : pre ++ y :: tail = y₁ :: (pre ++ y :: tail).tail)
    (capacity : P = pre.sum + pre.length + 2 * y)
    (large : 2 * y₁ + 2 < P) :
    2 ≤ pre.length + 1 := by
  cases pre with
  | nil =>
    have hh : y :: tail = y₁ :: tail := head
    have he : y = y₁ := (List.cons.inj hh).1
    simp only [List.sum_nil,List.length_nil,zero_add] at capacity
    omega
  | cons z pre => simp only [List.length_cons]; omega

/-- The first exact extreme inequality. The maximizing source index j
    must be at least two; z is its bundle size, and t the suffix mass. -/
theorem extreme_leaf_mass (X Y a u j z t : ℕ)
    (extreme : X + a + 1 ≤ u)
    (jLow : 2 ≤ j) (jHigh : j ≤ a)
    (pivot : u + t + 1 = z + j)
    (prefix : j * z ≤ Y) :
    (X + a + 2 ≤ z + j) ∧ (2 * X + 2 * a ≤ Y) := by
  have hz : X + (a - j) + 2 ≤ z := by omega
  have h1 : j * (X + (a - j) + 2) ≤ j * z := Nat.mul_le_mul_left _ hz
  have h2 : 2 * (X + (a - j)) ≤ j * (X + (a - j)) :=
    Nat.mul_le_mul_right _ jLow
  have hr : j * (X + (a - j) + 2) = j * (X + (a - j)) + 2*j := by ring
  omega

/-- Consequences used to choose the largest outdegree vertex in H and
    guarantee enough H-predecessors for vertices of L. -/
theorem extreme_high_class (X Y a b v h : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hv : v ≤ X)
    (largeY : 2 * X + 2 * a ≤ Y)
    (lowerH : 2 * Y + 2 * arms a b + 1 ≤ h + 2 * v) :
    (X + v + a - 1 ≤ h) ∧ (X + v ≤ half X Y a b) := by
  simp only [half,arms] at *
  omega

/-- With a large global indegree floor, the two sets of bad center
    candidates cannot fill the maximum-outneighbor pool. -/
theorem extreme_large_floor (X Y a b s badIn badOut : ℕ)
    (ha : 2 ≤ a) (hb : 0 < b) (haY : a ≤ Y) (hbX : b ≤ X)
    (pool : half X Y a b ≤ s)
    (badI : badIn ≤ 2 * a - 3) (badO : badOut ≤ 2 * b - 1) :
    2 * arms a b ≤ s ∧ badIn + badOut < s := by
  simp only [half,arms] at *
  omega

/-- The second exact extreme inequality, in additive form
    (Y+b+3 > 3X+a). It is nonlinear only through positive products. -/
theorem extreme_small_floor_mass (X Y a b y₁ j z : ℕ)
    (hbX : b ≤ X) (jHigh : j ≤ a) (zMax : z ≤ y₁)
    (pivot : X + a + 2 ≤ z + j)
    (prefix : j * z ≤ Y)
    (small : 2 * y₁ + 2 < X + arms a b) :
    (a + 6 < 2*j) ∧ (3*X + a < Y + b + 3) := by
  simp only [arms] at small
  have hj : a + 6 < 2*j := by omega
  have hz : X + 2 ≤ z := by omega
  have hlow : j * (X + 2) ≤ Y := (Nat.mul_le_mul_left _ hz).trans prefix
  have hX : 0 < X + 2 := by omega
  have hm := Nat.mul_lt_mul_of_pos_right hj hX
  have expand₁ : (2*j) * (X+2) = 2 * (j * (X+2)) := by ring
  have expand₂ : (a+6) * (X+2) = a*X + 2*a + 6*X + 12 := by ring
  rw [expand₁,expand₂] at hm
  exact ⟨hj,by omega⟩

/-- The actual intersection-score criterion, with the usual pigeonhole
    premise h+s≤M+intersection. In this branch some point of H∩S
    survives even a 2a−3 obstruction. -/
theorem extreme_intersection (X Y a b v h s inter : ℕ)
    (ha : 2 ≤ a) (hv : v ≤ X)
    (strongY : 3*X + a < Y + b + 3)
    (lowerH : 2*Y + 2 * arms a b + 1 ≤ h + 2*v)
    (pool : half X Y a b ≤ s)
    (pigeonhole : h + s ≤ hostOrder X Y a b + inter) :
    2*a - 2 < inter := by
  simp only [hostOrder,half,arms] at *
  omega

/-- The low-floor extreme choice of c in H can pack the whole sink
    forest, and the later source-pool cleanup needs no extra degree
    hypothesis. All computations are expressed without truncated scores. -/
theorem extreme_cleanup (X Y a b u v y₁ : ℕ)
    (hv : v ≤ X) (hu : u ≤ Y)
    (largest : u ≤ y₁ + a - 1) :
    (X + v + u ≤ 2 * X + Y + 2 * arms a b) ∧
    (X + arms a b + (Y - y₁) + u ≤ 2 * X + Y + 2 * arms a b) ∧
    (X + arms a b + Y = half X Y a b) := by
  simp only [half,arms] at *
  omega

/-- Remaining scalar obligations when the source queue already fits
    the global floor; the reverse sign follows by exchanging labels. -/
theorem one_queue_cleanup (X Y a b v x₁ : ℕ)
    (hb : 0 < b) (haY : a ≤ Y) (hbX : b ≤ X) (hv : v ≤ X)
    (largest : v ≤ x₁ + b - 1) :
    (2*b ≤ half X Y a b) ∧
    (X + v + Y + arms a b + (X - x₁) ≤ hostOrder X Y a b) ∧
    (Y + arms a b + X = half X Y a b) := by
  simp only [hostOrder,half,arms] at *
  omega

#print axioms Sumner.DiameterFour.low_high_disjoint
#print axioms Sumner.DiameterFour.peripheral_opposite_floor
#print axioms Sumner.DiameterFour.partition_lower_bounds
#print axioms Sumner.DiameterFour.partition_degree_floors
#print axioms Sumner.DiameterFour.moderate_partition
#print axioms Sumner.DiameterFour.sorted_prefix_product
#print axioms Sumner.DiameterFour.maximizing_prefix_slack
#print axioms Sumner.DiameterFour.nonfirst_maximizing_prefix
#print axioms Sumner.DiameterFour.extreme_leaf_mass
#print axioms Sumner.DiameterFour.extreme_high_class
#print axioms Sumner.DiameterFour.extreme_large_floor
#print axioms Sumner.DiameterFour.extreme_small_floor_mass
#print axioms Sumner.DiameterFour.extreme_intersection
#print axioms Sumner.DiameterFour.extreme_cleanup
#print axioms Sumner.DiameterFour.one_queue_cleanup

end Sumner.DiameterFour
