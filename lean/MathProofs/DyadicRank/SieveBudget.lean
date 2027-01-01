import MathProofs.DyadicRank.SieveExact
import MathProofs.DyadicRank.Budget

/-! Price every modular call of the integer sieve, including calls with
a single path. Merge and addition counts use the full recursion tree. -/
noncomputable section
namespace DyadicRank.Sieve
open Hier Sparse Finset
variable {V : Type}

theorem exponent_mono (w : ℝ) (hw : 2 ≤ w) : Monotone (fun q => exponent q w) := by
  apply monotone_nat_of_le_succ
  intro q
  unfold exponent
  rcases show (q+1)/2 = q/2 ∨ (q+1)/2 = q/2+1 by omega with e|e <;>
    rw [e] <;> push_cast <;> linarith

theorem rate_mono (d R : ℕ) (w : ℝ) (hw : 2 ≤ w) (hr : 1 ≤ R) :
    Monotone (fun q => traversalRate d q R w) := by
  intro i j hij
  have h := Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ (R:ℝ) by exact_mod_cast hr) (exponent_mono w hw hij)
  unfold traversalRate overhead
  dsimp only at h ⊢
  gcongr

theorem path_count (zs : List (Weight V)) : internal (paths zs) = zs.length := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    change 1 + internal (paths zs) = zs.length + 1
    omega

/-- Sum over all the primes that this particular leaf requests. -/
def terminal [Fintype V] [DecidableEq V] (o : Order V) (N : V → List V) (R W : ℕ) (w : ℝ) (zs : List (Weight V)) :=
  ((chosen o N (paths zs) W).map (price o N (paths zs) R w)).sum

/-- At a step with k+1 remaining roles there are k merges of k weight
rows and k additions into the sum followed by a subtraction. -/
def overheadCost (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => (k+1)*overheadCost n k + k*k*n + (k+1)

theorem overhead_le (n p : ℕ) :
    overheadCost n p ≤ p.factorial * p * (p*p*n+p+1) := by
  induction p with
  | zero => simp [overheadCost]
  | succ p ih =>
    rw [overheadCost, Nat.factorial_succ]
    have hp : 1 ≤ (p+1)*p.factorial := Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos _)
    calc
      _ ≤ (p+1)*(p.factorial*p*(p*p*n+p+1)) + p*p*n + (p+1) := by gcongr
      _ = (p+1)*p.factorial*p*(p*p*n+p+1) + 1*(p*p*n+p+1) := by ring
      _ ≤ (p+1)*p.factorial*p*((p+1)*(p+1)*n+(p+1)+1) +
          ((p+1)*p.factorial)*((p+1)*(p+1)*n+(p+1)+1) := by gcongr <;> omega
      _ = _ := by ring

variable [Fintype V] [DecidableEq V]

def limitCost (o : Order V) (N : V → List V) (p r R W : ℕ) (w : ℝ) : ℝ :=
  primeCountBound (Fintype.card V) W (2+p) *
    budget o N (List.replicate p [(fun _ => (0:ℤ))]) r R w

private theorem leaf_mono (o : Order V) (N : V → List V) (zs : List (Weight V))
    (p r R : ℕ) (w : ℝ) (hz : zs.length ≤ p) (hw : 2 ≤ w) (hr : 1 ≤ R) :
    budget o N (paths zs) r R w ≤
      budget o N (List.replicate p [(fun _ => (0:ℤ))]) r R w := by
  have h : internal (List.replicate p [(fun _ : V => (0:ℤ))]) = p := by
    simpa [paths] using path_count (List.replicate p (fun _ : V => (0:ℤ)))
  unfold budget
  rw [h, path_count, List.length_replicate, show (paths zs).length = zs.length by simp [paths]]
  exact add_le_add (add_le_add le_rfl (Nat.cast_le.mpr
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hz))))
    (mul_le_mul_of_nonneg_left (rate_mono _ _ w hw hr hz) (by positivity))

theorem price_list_le (o : Order V) (N : V → List V) (p r W : ℕ) (w : ℝ)
    (hr : 1 ≤ r) (hw : 2 ≤ w) (h : bounded (host N) r (depth o) o.vertices)
    (zs : List (Weight V)) (hz : zs.length ≤ p)
    (ps : List ℕ) (hk : ps.length ≤ primeCountBound (Fintype.card V) W (2+p)) :
    let R := width (depth o) r p
    (ps.map (price o N (paths zs) R w)).sum ≤ limitCost o N p r R W w := by
  let R := width (depth o) r p
  have hR : 1 ≤ R := hr.trans (Nat.le_add_right _ _)
  have ht := leaf_mono o N zs p r R w hz hw hR
  have he (ps : List ℕ) : (ps.map (price o N (paths zs) R w)).sum ≤
      (ps.length:ℝ) * budget o N (paths zs) r R w := by
    induction ps with
    | nil => simp
    | cons a ps ih =>
      rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm, List.map_cons, List.sum_cons]
      exact add_le_add (price_at _ _ _ _ _ hr hw h a p (by rw [path_count]; exact hz)) ih
  exact (he _).trans (mul_le_mul (Nat.cast_le.mpr hk) ht (budget_nonneg _ _ _ _ _ _) (by positivity))

theorem terminal_le (o : Order V) (N : V → List V) (p r W : ℕ) (w : ℝ)
    (hr : 1 ≤ r) (hw : 2 ≤ w) (h : bounded (host N) r (depth o) o.vertices)
    (zs : List (Weight V)) (hz : zs.length ≤ p) :
    let R := width (depth o) r p
    terminal o N R W w zs ≤ limitCost o N p r R W w := by
  have hk : (chosen o N (paths zs) W).length ≤ primeCountBound (Fintype.card V) W (2+p) := by
    refine (chosen_le _ _ _ _).trans ?_
    change primeCountBound _ _ (2+internal (paths zs)) ≤ _
    rw [path_count]
    unfold primeCountBound
    gcongr
  exact price_list_le _ _ _ _ _ _ hr hw h zs hz _ hk

theorem all_calls (o : Order V) (N : V → List V) (r M : ℕ) (w : ℝ) {p : ℕ}
    (z : Fin p → Weight V) (hr : 1 ≤ r) (hw : 2 ≤ w)
    (h : bounded (host N) r (depth o) o.vertices) :
    let R := width (depth o) r p
    let W := envelope M p
    visit (· + ·) p z (terminal o N R W w) + (overheadCost (Fintype.card V) p : ℝ) ≤
      (p.factorial:ℝ) * limitCost o N p r R W w +
        ((p.factorial * p * (p*p*Fintype.card V+p+1) : ℕ) : ℝ) :=
  add_le_add (visit_le _ _ _ _ (terminal_le _ _ _ _ _ _ hr hw h))
    (Nat.cast_le.mpr (overhead_le _ _))

end DyadicRank.Sieve
