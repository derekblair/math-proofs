import Std
import Lean

namespace TernaryAffineTriple

abbrev Digit := Fin 3

def histCount (s : Digit) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x = s.val then 1 else 0) + histCount s xs

def differences (x y z : Digit) : List Nat :=
  [(3-x.val)%3, (5-y.val)%3, (4-z.val)%3]

def neutral (x y z : Digit) : Prop :=
  histCount 0 (differences x y z) = 1 ∧
  histCount 1 (differences x y z) = 1 ∧
  histCount 2 (differences x y z) = 1

instance (x y z : Digit) : Decidable (neutral x y z) :=
  by unfold neutral; infer_instance

/-- Exact criterion in the global order whose tested digits are 0, 2, 1. -/
theorem fixed_order_iff :
    ∀ x y z : Digit, neutral x y z ↔
      (y.val = x.val ∧ z.val = x.val) ∨
      (y.val = (x.val+1)%3 ∧ z.val = (x.val+2)%3) := by
  decide

abbrev RowTriple := Digit × Digit × Digit

def tripleDifferences (v : RowTriple) : List Nat :=
  differences v.1 v.2.1 v.2.2

theorem matches_append (s : Digit) (xs ys : List Nat) :
    histCount s (xs ++ ys) = histCount s xs + histCount s ys := by
  induction xs with
  | nil => simp [histCount]
  | cons x xs ih => simp [histCount, ih, Nat.add_assoc]

theorem neutral_match (v : RowTriple) (h : neutral v.1 v.2.1 v.2.2) (s : Digit) :
    histCount s (tripleDifferences v) = 1 := by
  have caseDigit : ∀ d : Digit, d = 0 ∨ d = 1 ∨ d = 2 := by decide
  rcases caseDigit s with rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

def packedDifferences : List RowTriple → List Nat
  | [] => []
  | v :: vs => tripleDifferences v ++ packedDifferences vs

theorem count_packed (s : Digit) (vs : List RowTriple)
    (h : ∀ v ∈ vs, neutral v.1 v.2.1 v.2.2) :
    histCount s (packedDifferences vs) = vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hv := neutral_match v (h v (by simp)) s
    have ht : ∀ u ∈ vs, neutral u.1 u.2.1 u.2.2 :=
      fun u hu => h u (List.mem_cons_of_mem _ hu)
    simp only [packedDifferences, matches_append, hv, ih ht, List.length_cons]
    omega

/-- A count band on a residual row lifts exactly through a neutral packing. -/
theorem lift_residual_band (j rank : Nat) (residual : List Nat)
    (vs : List RowTriple) (h : ∀ v ∈ vs, neutral v.1 v.2.1 v.2.2)
    (band : ∀ s : Digit, j+1-rank ≤ histCount s residual ∧
      histCount s residual ≤ j+rank) :
    ∀ s : Digit, vs.length+j+1-rank ≤ histCount s (packedDifferences vs ++ residual) ∧
      histCount s (packedDifferences vs ++ residual) ≤ vs.length+j+rank := by
  intro s
  rw [matches_append, count_packed s vs h]
  obtain ⟨lo,hi⟩ := band s
  omega

theorem histCount_le_length (s : Digit) (w : List Nat) :
    histCount s w ≤ w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [histCount, List.length_cons]
    split <;> omega

/-- A fixed packing and one residual witness covering its active rows give
all ranks. Residual counts after rank 2*j are automatic. -/
theorem simultaneous_of_residual (j q : Nat) (residual : Nat → List Nat)
    (vs : Nat → List RowTriple)
    (size : ∀ i, (residual i).length = 3*j+1)
    (packedSize : ∀ i, (vs i).length = q)
    (h : ∀ i, ∀ v ∈ vs i, neutral v.1 v.2.1 v.2.2)
    (active : ∀ i, i ≤ 2*j → ∀ s : Digit,
      j+1-i ≤ histCount s (residual i) ∧ histCount s (residual i) ≤ j+i) :
    ∀ i (s : Digit), q+j+1-i ≤ histCount s (packedDifferences (vs i) ++ residual i) ∧
      histCount s (packedDifferences (vs i) ++ residual i) ≤ q+j+i := by
  intro i s
  have bands : ∀ d : Digit, j+1-i ≤ histCount d (residual i) ∧
      histCount d (residual i) ≤ j+i := by
    intro d
    by_cases hi : i ≤ 2*j
    · exact active i hi d
    · have he := size i
      have hh := histCount_le_length d (residual i)
      omega
  simpa only [packedSize i] using lift_residual_band j i (residual i) (vs i) (h i) bands s

#print axioms simultaneous_of_residual
#print axioms fixed_order_iff
#print axioms lift_residual_band
end TernaryAffineTriple
