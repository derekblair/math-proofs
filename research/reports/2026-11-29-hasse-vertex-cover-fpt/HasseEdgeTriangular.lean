import HasseEdgeSparse

/-! If L is lower triangular and U = LA is upper triangular, then
the product of the paired pivots is det(L)^2 det(A). A strict sign
check on each pair therefore certifies the sign of det(A) over ℤ. -/
namespace HasseCounting.Stack.Pivot
set_option maxHeartbeats 1200000
variable {n : ℕ}

def checkRow (A : Fin n → Sparse n) (l : Sparse n) (s : ℕ → ℤ) (i : Fin n) : Bool :=
  let u := combine A l
  clears (· ≤ i) l && clears (i ≤ ·) u && checkPhase s (times (atCol i l) (atCol i u))

theorem pivot_products (A L : Fin n → Sparse n) (s : ℕ → Fin n → ℤ)
    (ok : ∀ i, checkRow A (L i) (fun t => s t i) i = true)
    (t : ℕ) (ht : 2 ≤ t) :
    let z := (t : ℤ)-5
    let U := fun i => combine A (L i)
    (∏ i, table z L i i) ≠ 0 ∧
    (∏ i, table z U i i) = (∏ i, table z L i i) * (table z A).det ∧
    0 < (∏ i, s (min t 5) i) * (table z A).det := by
  intro z U
  simp only [checkRow, Bool.and_eq_true] at ok
  have lo : (table z L).IsLowerTriangular := by
    intro i j hij
    exact entry_clear z (· ≤ i) (L i) (ok i).1.1 j (not_le.mpr (show i < j from hij))
  have hi : (table z U).IsUpperTriangular := by
    intro i j hji
    exact entry_clear z (i ≤ ·) (U i) (ok i).1.2 j (not_le.mpr (show j < i from hji))
  have pairs : 0 < ∏ i, s (min t 5) i * (table z L i i * table z U i i) := by
    refine Finset.prod_pos fun i _ => ?_
    have h := phase_pos _ _ (ok i).2 t ht
    rw [value_times] at h
    exact h
  have eq : table z U = table z L * table z A := (table_mul z A L).symm
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    ← Matrix.det_of_isLowerTriangular _ lo, ← Matrix.det_of_isUpperTriangular hi,
    eq, Matrix.det_mul] at pairs
  have pos : 0 < (table z L).det ^ 2 * ((∏ i, s (min t 5) i) * (table z A).det) := by
    convert pairs using 1
    ring
  have both := (mul_pos_iff.mp pos).resolve_right (fun h => (not_lt.mpr (sq_nonneg _)) h.1)
  rw [← Matrix.det_of_isLowerTriangular _ lo, ← Matrix.det_of_isUpperTriangular hi,
    eq, Matrix.det_mul]
  refine ⟨?_, rfl, both.2⟩
  intro zero
  have nz := both.1
  simp [zero] at nz

theorem det_sign (A L : Fin n → Sparse n) (s : ℕ → Fin n → ℤ)
    (ok : ∀ i, checkRow A (L i) (fun t => s t i) i = true)
    (t : ℕ) (ht : 2 ≤ t) :
    0 < (∏ i, s (min t 5) i) * (table ((t : ℤ)-5) A).det :=
  (pivot_products A L s ok t ht).2.2

/-- The lists specify swaps, not arbitrary index maps. -/
def reorder : List (Fin n × Fin n) → Equiv.Perm (Fin n)
  | [] => Equiv.refl _
  | (a,b) :: xs => (reorder xs).trans (Equiv.swap a b)

def parity : List (Fin n × Fin n) → ℤ
  | [] => 1
  | (a,b) :: xs => if a = b then parity xs else -parity xs

private theorem reorder_sign (xs : List (Fin n × Fin n)) :
    (Equiv.Perm.sign (reorder xs) : ℤ) = parity xs := by
  induction xs with
  | nil => simp [reorder, parity]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rw [reorder, Equiv.Perm.sign_trans, Equiv.Perm.sign_swap', parity]
    by_cases h : a = b <;> simp [h, ih]

theorem det_even (A : Matrix (Fin n) (Fin n) ℤ) (rs cs : List (Fin n × Fin n))
    (hr : parity rs = 1) (hc : parity cs = 1) :
    (A.submatrix (reorder rs) (reorder cs)).det = A.det := by
  change ((A.submatrix (reorder rs) id).submatrix id (reorder cs)).det = A.det
  rw [Matrix.det_permute', Matrix.det_permute]
  simp [reorder_sign, hr, hc]

end HasseCounting.Stack.Pivot
