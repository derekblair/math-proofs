import Lean

namespace SumnerHub

/-- Core arithmetic of the tournament score-sum cut: under a common indegree cap,
each designated low vertex spends at least the gap in total score deficit. -/
theorem low_count_bound (count gap total : Nat)
    (gap_pos : 0 < gap) (charged : count * gap ≤ total) :
    count ≤ total / gap := (Nat.le_div_iff_mul_le gap_pos).2 charged

/-- The deficit calculation behind the order-28 three-leaf repair. The
hypothesis is the score-sum charging inequality, using twice the total deficit
to avoid the odd-order division. The conclusion counts the available seats. -/
theorem order28_core_seats (Q M lows : Nat)
    (hQ : Q = 52 ∨ Q = 53) (hM : M = 26 ∨ M = 27)
    (charge : 2 * lows * (M - 13) + Q * (Q - 1) ≤ 2 * Q * M) :
    22 + lows ≤ M := by
  rcases hQ with rfl | rfl <;> rcases hM with rfl | rfl <;> omega

/-- Order-28 strict two-leaf repair: if there are five low vertices and Q=52,
the low-set receives more cross-arcs than the nonmaximum vertices can send.
D is its summed indegree. -/
theorem five_low_crossing (D : Nat)
    (hmin : 57 ≤ D) (hmax : D ≤ 65) :
    5 * (D - 57) < D - 10 := by omega

/-- Both arithmetic obligations of the torso fallback at host order 2n-3.
D is inward volume, b outward volume, a outward root attachments, and slack
is inward packing excess. -/
theorem torso_linear_density (D b a slack C O : Nat)
    (hN : 1 ≤ D + b) (ha : a ≤ b)
    (hC : C + 2 * slack ≤ 2 * b) (hO : O ≤ C)
    (hbalance : b + 1 ≤ D + a + slack) :
    2 * (D + slack) + C ≤ (2 * (D+b) - 1) + 1 ∧
    O + (b-a) + (D+slack) ≤ 2 * (D+b) - 1 := by omega

/-- Exact balancing point for the two seat budgets with a directed path
and a separate outgoing singleton. -/
theorem branched_credit_budget (I : Nat) :
    max (2 * I + 2 * I) (I + 2 * I + (2 * I) / 2) = 4 * I := by
  have h : (2*I)/2 = I := by omega
  rw [h]
  have h₁ : 2*I+2*I = 4*I := by omega
  have h₂ : I+2*I+I = 4*I := by omega
  rw [h₁,h₂]
  exact Nat.max_self _

/-- A finite sum indexed from zero, defined without external libraries. -/
def sumUp : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sumUp n f + f n

theorem sumUp_add (n : Nat) (f g : Nat → Nat) :
    sumUp n (fun i => f i + g i) = sumUp n f + sumUp n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumUp, ih]; omega

theorem sumUp_eq_const (n c : Nat) (f : Nat → Nat)
    (hf : ∀ i, i < n → f i = c) : sumUp n f = n*c := by
  induction n with
  | zero => simp [sumUp]
  | succ n ih =>
    rw [sumUp, ih (fun i hi => hf i (by omega)), hf n (by omega), Nat.succ_mul]

/-- A mathematical tournament on the first n naturals, with its arcs coded
as 0 or 1, has total indegree n*(n−1)/2. This is a graph-counting theorem,
not a postulated score conservation hypothesis. -/
theorem score_sum (e : Nat → Nat → Nat) (n : Nat)
    (diag : ∀ i, e i i = 0)
    (pair : ∀ i j, i ≠ j → e i j + e j i = 1) :
    2 * sumUp n (fun i => sumUp n (fun j => e j i)) = n*(n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have one : sumUp n (fun i => e n i + e i n) = n := by
      rw [sumUp_eq_const n 1 _ (fun i hi => pair n i (by omega)), Nat.mul_one]
    have step :
        sumUp (n+1) (fun i => sumUp (n+1) (fun j => e j i)) =
        sumUp n (fun i => sumUp n (fun j => e j i)) + n := by
      calc
        _ = (sumUp n (fun i => sumUp n (fun j => e j i)) +
               sumUp n (fun i => e n i)) + (sumUp n (fun i => e i n) + e n n) := by
               simp only [sumUp, sumUp_add]
        _ = _ := by
          rw [sumUp_add] at one
          rw [diag]
          rw [Nat.add_zero]
          rw [Nat.add_assoc]
          exact congrArg (fun v => sumUp n (fun i => sumUp n (fun j => e j i)) + v) one
    rw [step]
    have arith : (n+1)*((n+1)-1) = n*(n-1)+2*n := by
      cases n with
      | zero => decide
      | succ k =>
        have h : (k+1+1)*(k+1) = (k+1)*k + (k+1)*2 := by
          rw [Nat.mul_comm (k+1+1) (k+1)]
          rw [show k+1+1 = k+2 by omega, Nat.mul_add]
        simpa [Nat.mul_comm 2 (k+1)] using h
    rw [arith]
    omega

theorem sumUp_le (n : Nat) (f g : Nat → Nat)
    (hle : ∀ i, i < n → f i ≤ g i) : sumUp n f ≤ sumUp n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [sumUp, sumUp]
    exact Nat.add_le_add (ih (fun i hi => hle i (by omega))) (hle n (by omega))

theorem sumUp_mul (n c : Nat) (f : Nat → Nat) :
    sumUp n (fun i => c*f i) = c * sumUp n f := by
  induction n with
  | zero => simp [sumUp]
  | succ n ih => rw [sumUp, ih, sumUp, Nat.mul_add]

def indegree (e : Nat → Nat → Nat) (n i : Nat) : Nat :=
  sumUp n (fun j => e j i)

def numberLow (e : Nat → Nat → Nat) (n t : Nat) : Nat :=
  sumUp n (fun i => if indegree e n i ≤ t then 1 else 0)

/-- Score-sum charging on the actual tournament matrix, not an assumed
aggregate inequality. -/
theorem low_vertices_charge (e : Nat → Nat → Nat) (n M t : Nat)
    (diag : ∀ i, e i i = 0)
    (pair : ∀ i j, i ≠ j → e i j + e j i = 1)
    (ht : t ≤ M) (cap : ∀ i, i < n → indegree e n i ≤ M) :
    2 * numberLow e n t * (M-t) + n*(n-1) ≤ 2*n*M := by
  let f : Nat → Nat := fun i => if indegree e n i ≤ t then 1 else 0
  have hf (i : Nat) (hi : i < n) : (M-t)*f i + indegree e n i ≤ M := by
    dsimp [f]
    split
    · simp only [Nat.mul_one]; omega
    · simpa using cap i hi
  have h := sumUp_le n _ (fun _ => M) hf
  rw [sumUp_add, sumUp_mul, sumUp_eq_const n M _ (fun _ _ => rfl)] at h
  have h' := Nat.mul_le_mul_left 2 h
  rw [Nat.mul_add] at h'
  have hs := score_sum e n diag pair
  change 2 * sumUp n (indegree e n) = n*(n-1) at hs
  rw [hs] at h'
  simpa only [numberLow, f, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h'

/-- The tournament-average bound used for the high-outdegree side of
the torso dichotomy. Apply to the induced tournament on that side. -/
theorem score_cap_cardinality (e : Nat → Nat → Nat) (n M : Nat)
    (diag : ∀ i, e i i = 0)
    (pair : ∀ i j, i ≠ j → e i j + e j i = 1)
    (cap : ∀ i, i < n → indegree e n i ≤ M) :
    n ≤ 2*M+1 := by
  by_cases h0 : n = 0
  · omega
  have h := sumUp_le n (indegree e n) (fun _ => M) cap
  rw [sumUp_eq_const n M _ (fun _ _ => rfl)] at h
  have h' := Nat.mul_le_mul_left 2 h
  have hs := score_sum e n diag pair
  change 2 * sumUp n (indegree e n) = n*(n-1) at hs
  rw [hs] at h'
  have hmul : n*(n-1) ≤ n*(2*M) := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h'
  have hn := Nat.le_of_mul_le_mul_left hmul (by omega)
  omega

def safePredecessors (e : Nat → Nat → Nat) (n t p : Nat) : Nat :=
  sumUp n (fun i => if indegree e n i ≤ t then 0 else e i p)

/-- Removing the low-indegree vertices from a predecessor set can lose at
most the number of low vertices, since every arc has weight zero or one. -/
theorem safe_predecessors_bound (e : Nat → Nat → Nat) (n t p : Nat)
    (diag : ∀ i, e i i = 0)
    (pair : ∀ i j, i ≠ j → e i j + e j i = 1) :
    indegree e n p ≤ safePredecessors e n t p + numberLow e n t := by
  have hpoint (i : Nat) (_ : i < n) :
      e i p ≤ (if indegree e n i ≤ t then 0 else e i p) +
                 (if indegree e n i ≤ t then 1 else 0) := by
    by_cases h : indegree e n i ≤ t
    · simp only [h, ite_true, Nat.zero_add]
      by_cases heq : i = p
      · subst p; simp [diag]
      · have hp := pair i p heq; omega
    · simp [h]
  have h := sumUp_le n _ _ hpoint
  rw [sumUp_add] at h
  exact h

/-- Actual tournament theorem feeding the branch repair: every maximum
hub in the Q=52/53, M=26/27 residual regime has at least 22 in-neighbors
of indegree ≥14. No external combinatorial counting assumption is needed. -/
theorem order28_at_least22_safe_predecessors
    (e : Nat → Nat → Nat) (Q M p : Nat)
    (hQ : Q = 52 ∨ Q = 53) (hM : M = 26 ∨ M = 27)
    (diag : ∀ i, e i i = 0)
    (pair : ∀ i j, i ≠ j → e i j + e j i = 1)
    (cap : ∀ i, i < Q → indegree e Q i ≤ M)
    (_hp : p < Q) (hub : indegree e Q p = M) :
    22 ≤ safePredecessors e Q 13 p := by
  have hlow := low_vertices_charge e Q M 13 diag pair (by omega) cap
  have hv := order28_core_seats Q M (numberLow e Q 13) hQ hM hlow
  have hs := safe_predecessors_bound e Q 13 p diag pair
  rw [hub] at hs
  omega

#print axioms order28_at_least22_safe_predecessors
#print axioms safe_predecessors_bound

#print axioms low_vertices_charge
#print axioms score_cap_cardinality

#print axioms score_sum

#print axioms low_count_bound
#print axioms order28_core_seats
#print axioms five_low_crossing
#print axioms torso_linear_density
#print axioms branched_credit_budget

end SumnerHub
