import HasseGridPairs

/-! Count lattice points under an affine graph by exchanging the axes.
This computes a sum of floors in a Euclidean descent, with no loop over
the tens of millions of grid points in the intended applications. -/
namespace HasseCounting.Stack.Minor.Affine
set_option maxHeartbeats 1800000

def floors (n m a b : ℕ) := ∑ i ∈ Finset.range n, (a*i+b)/m

private theorem count_lt {x n : ℕ} (h : x ≤ n) :
    (∑ i ∈ Finset.range n, if i < x then 1 else 0) = x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Finset.sum_range_add]
  have left : (∑ i ∈ Finset.range x, if i < x then 1 else 0) =
      ∑ _i ∈ Finset.range x, (1:ℕ) :=
    Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi)
  have right : (∑ i ∈ Finset.range k, if x+i < x then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)
  rw [left, right]
  simp

private theorem complement {i n : ℕ} (h : i < n) (a : ℕ) :
    a*(n-1-i) + (i+1)*a = a*n := by
  rw [Nat.mul_comm (i+1), ← Nat.mul_add, show n-1-i+(i+1) = n by omega]

private theorem swap (n m a b : ℕ) (hb : b < m) (ha : 0 < a) :
    floors n m a b = floors ((a*n+b)/m) a m ((a*n+b)%m) := by
  let k := (a*n+b)/m
  let r := (a*n+b)%m
  have hm : 0 < m := by omega
  have size : r + m*k = a*n+b := Nat.mod_add_div _ _
  have rows (i : ℕ) (hi : i ∈ Finset.range n) :
      (a*i+b)/m = ∑ j ∈ Finset.range k, if j < (a*i+b)/m then 1 else 0 := by
    exact (count_lt (Nat.div_le_div_right
      (Nat.add_le_add_right (Nat.mul_le_mul_left a (Finset.mem_range.mp hi).le) b))).symm
  have cols (j : ℕ) (hj : j ∈ Finset.range k) :
      (∑ i ∈ Finset.range n, if j < (a*i+b)/m then 1 else 0) = (m*(k-1-j)+r)/a := by
    have splitJ := complement (Finset.mem_range.mp hj) m
    have le : (m*(k-1-j)+r)/a ≤ n := by
      apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul ha, Nat.succ_mul, Nat.mul_comm n a]
      rw [Nat.succ_mul] at splitJ
      omega
    rw [← Finset.sum_range_reflect (fun i => if j < (a*i+b)/m then (1:ℕ) else 0) n,
      ← count_lt le]
    refine Finset.sum_congr rfl fun i hi => ?_
    have splitI := complement (Finset.mem_range.mp hi) a
    have test : j < (a*(n-1-i)+b)/m ↔ i < (m*(k-1-j)+r)/a := by
      change j+1 ≤ (a*(n-1-i)+b)/m ↔ i+1 ≤ (m*(k-1-j)+r)/a
      rw [Nat.le_div_iff_mul_le hm, Nat.le_div_iff_mul_le ha]
      omega
    simp only [test]
  unfold floors
  rw [Finset.sum_congr rfl rows, Finset.sum_comm, Finset.sum_congr rfl cols]
  exact Finset.sum_range_reflect (fun i => (m*i+r)/a) k

def progression (n a b : ℕ) := a*((n*n-n)/2) + n*b

theorem progression_sum (n a b : ℕ) :
    (∑ i ∈ Finset.range n, (a*i+b)) = progression n a b := by
  have twice : 2*(∑ i ∈ Finset.range n, i) + n = n*n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.succ_mul n (n+1), Nat.mul_succ n n]
      omega
  have sum : (∑ i ∈ Finset.range n, i) = (n*n-n)/2 := by omega
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum, Finset.sum_const,
    Finset.card_range, smul_eq_mul, progression]

private theorem divide (n m a b : ℕ) (hm : 0 < m) :
    floors n m a b =
      floors n m (a%m) (b%m) + progression n (a/m) (b/m) := by
  rw [← progression_sum, floors, floors, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : a*i+b = (a%m*i + b%m) + m*(a/m*i + b/m) := by
    calc
      _ = (a%m + m*(a/m))*i + (b%m + m*(b/m)) := by rw [Nat.mod_add_div, Nat.mod_add_div]
      _ = _ := by ring
  rw [e, Nat.add_mul_div_left _ _ hm]

/-- The first argument bounds the number of exchanges. Exhaustion uses
the original definition, so every choice of fuel is exact. -/
def fast : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, n, m, a, b => floors n m a b
  | k+1, n, m, a, b =>
    let y := a%m*n + b%m
    (if y < m then 0 else fast k (y/m) (a%m) m (y%m)) +
      progression n (a/m) (b/m)

theorem fast_eq (k n m a b : ℕ) (hm : 0 < m) : fast k n m a b = floors n m a b := by
  induction k generalizing n m a b with
  | zero => rfl
  | succ k ih =>
    rw [fast, divide n m a b hm]
    refine congrArg (· + progression n (a/m) (b/m)) ?_
    split
    · rename_i small
      symm
      refine Finset.sum_eq_zero fun i hi => Nat.div_eq_of_lt ?_
      exact lt_of_le_of_lt (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (Finset.mem_range.mp hi).le) _) small
    · rename_i large
      have hb := Nat.mod_lt b hm
      have pos : 0 < a%m := by
        by_contra! h
        rw [show a%m = 0 by omega, Nat.zero_mul, Nat.zero_add] at large
        exact large hb
      rw [ih _ _ _ _ pos, swap n m (a%m) (b%m) hb pos]

end HasseCounting.Stack.Minor.Affine
