import MathProofs.DyadicRank.Cuts

/-! Deterministic rank discovery over the rationals. Each nonzero residual
row contributes one outer product. The pivot scan uses only the supplied
enumeration and entry queries. No basis or rank parameter is supplied. -/
namespace DyadicRank
open Matrix Finset

structure Order (V : Type) [Fintype V] [DecidableEq V] where
  vertices : List V
  nodup : vertices.Nodup
  covers : vertices.toFinset = univ

abbrev Term (V : Type) := (V → ℚ) × (V → ℚ)
variable {V : Type}

def pivotTerm (A : Mat V) (i j : V) : Term V :=
  (fun x => A x j, fun y => A i y / A i j)

section
variable {I J K : Type} [Field K]

def residual (A : Matrix I J K) (i : I) (j : J) : Matrix I J K :=
  Matrix.of fun x y => A x y - A x j * (A i y / A i j)

theorem pivot_zero {A : Matrix I J K} {i : I} {j : J} (h : A i j ≠ 0) (y : J) :
    residual A i j i y = 0 := by
  simp [residual, mul_div_cancel₀ _ h]

variable [Fintype I] [Fintype J]

/-- The new columns are combinations of the old columns. They all vanish
at the pivot row, whereas the old pivot column does not. -/
theorem residual_rank_lt (A : Matrix I J K) {i : I} {j : J} (h : A i j ≠ 0) :
    (residual A i j).rank < A.rank := by
  rw [rank_eq_finrank_span_cols, rank_eq_finrank_span_cols]
  apply Submodule.finrank_lt_finrank_of_lt
  let S := Submodule.span K (Set.range A.col)
  have hm : ∀ k, A.col k ∈ S := fun k => Submodule.subset_span ⟨k, rfl⟩
  have hv : Submodule.span K (Set.range (residual A i j).col) ≤
      LinearMap.ker (LinearMap.proj i : (I → K) →ₗ[K] K) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact LinearMap.mem_ker.mpr (pivot_zero h k)
  refine lt_of_le_not_ge (Submodule.span_le.mpr ?_) (fun hle =>
    h (LinearMap.mem_ker.mp (hv (hle (hm j)))))
  rintro _ ⟨k, rfl⟩
  have he : (residual A i j).col k = A.col k - (A i k / A i j) • A.col j := by
    funext x
    change A x k - A x j * (A i k / A i j) = A x k - (A i k / A i j) * A x j
    rw [mul_comm]
  rw [he]
  exact S.sub_mem (hm k) (S.smul_mem _ (hm j))

end

def discover (cols : List V) : List V → Mat V → List (Term V)
  | [], _ => []
  | i :: is, A =>
    match cols.find? (fun j => decide (A i j ≠ 0)) with
    | none => discover cols is A
    | some j => pivotTerm A i j :: discover cols is (residual A i j)

def decode (ts : List (Term V)) (x y : V) : ℚ :=
  (ts.map fun t => t.1 x * t.2 y).sum

variable [Fintype V]

private theorem residual_rank (A : Mat V) {i j : V} (h : A i j ≠ 0) :
    (residual A i j).rank + 1 = A.rank := by
  refine le_antisymm (residual_rank_lt A h) ?_
  let t := pivotTerm A i j
  have he : residual A i j + vecMulVec t.1 t.2 = A := by
    ext x y
    simp [t, pivotTerm, residual, vecMulVec_apply]
  exact (congrArg Matrix.rank he.symm).le.trans
    ((rank_subadd _ _).trans (Nat.add_le_add_left (rank_vecMulVec_le _ _) _))

theorem discover_spec (cols : List V) (hc : ∀ j, j ∈ cols)
    (rs : List V) (A : Mat V) (hz : ∀ i, i ∉ rs → ∀ j, A i j = 0) :
    (discover cols rs A).length = A.rank ∧ ∀ x y, decode (discover cols rs A) x y = A x y := by
  induction rs generalizing A with
  | nil =>
    have he : A = 0 := by ext x y; exact hz x (by simp) y
    simp [discover, he, decode]
  | cons i is ih =>
    rw [discover]
    split
    next h =>
      apply ih
      intro k hk j
      by_cases he : k = i
      · subst k
        simpa using List.find?_eq_none.mp h j (hc j)
      · exact hz k (by simp [he, hk]) j
    next j h =>
      have hp : A i j ≠ 0 := by simpa using List.find?_some h
      have ht : ∀ k, k ∉ is → ∀ l, residual A i j k l = 0 := by
        intro k hk l
        by_cases he : k = i
        · subst k
          exact pivot_zero hp _
        · have h₀ := hz k (by simp [he, hk])
          simp [residual, h₀]
      obtain ⟨hr, hd⟩ := ih _ ht
      constructor
      · rw [List.length_cons, hr, residual_rank A hp]
      · intro x y
        simp only [decode, List.map_cons, List.sum_cons]
        rw [show (List.map (fun t : Term V => t.1 x * t.2 y)
          (discover cols is (residual A i j))).sum = _ from hd x y]
        simp [pivotTerm, residual]

variable [DecidableEq V]

theorem Order.mem (o : Order V) (x : V) : x ∈ o.vertices :=
  List.mem_toFinset.mp (o.covers.symm ▸ mem_univ x)

def recover (o : Order V) (A : Mat V) := discover o.vertices o.vertices A

theorem recover_spec (o : Order V) (A : Mat V) :
    (recover o A).length = A.rank ∧ ∀ x y, decode (recover o A) x y = A x y :=
  discover_spec _ o.mem _ A (fun i hi => (hi (o.mem i)).elim)

/-- Raw neighbor lists can be unsorted and may contain repeated neighbors. -/
def rawBlock (N : V → List V) (s t : Finset V) : Mat V :=
  Matrix.of fun x y => if x ∈ s ∧ y ∈ t ∧ y ∈ N x then 1 else 0

theorem raw_rank (o : Order V) (N : V → List V) (s t : Finset V) :
    (recover o (rawBlock N s t)).length =
      ((Matrix.of fun x y => if y ∈ N x then (1 : ℚ) else 0).submatrix
        (fun x : s => x.val) (fun y : t => y.val)).rank := by
  rw [(recover_spec _ _).1, ← rank_cut]
  congr 1
  ext x y
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ t <;>
    simp [rawBlock, cut, mask, Matrix.mul_diagonal, Matrix.diagonal_mul, hx, hy]

end DyadicRank
