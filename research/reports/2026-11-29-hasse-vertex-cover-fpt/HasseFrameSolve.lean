import HasseCramer
import HasseExecutablePoint

/-! Integer CE/PC rows. Normalize each cell immediately, so recursive
calls, levels and samples all use common denominator one. -/
namespace HasseCounting.FrameSolve
open CoMoMActualStep CoMoMActualLoop CoMoMSquareSystem CoMoMIndexAdapter
open CoMoMRecursiveEvaluator VertexCoverMoments

variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

def dot (m : K → ℕ) (z : K → ℤ) (x : Unknown J K → ℤ)
    (a : OffsetLE J (Fintype.card K)) : ℤ :=
  ∑ k, (m k : ℤ) * z k * x (k,a)

def scaled (m : K → ℕ) (z : K → ℤ) (N : J → ℤ) (s : ℕ)
    (x : Unknown J K → ℤ) : Row J K → ℤ
  | .inl (k,a) => dot m z x (liftBelow a) + (s+1 : ℤ) * z k * x (k,liftBelow a)
  | .inr (j,a) => dot m z x (liftBelow a) * (N j - a.val j)

omit [DecidableEq K] in
theorem scaled_eq (D : K → Coord J → ℚ) (m : K → ℕ) (z : K → ℤ)
    (N : J → ℤ) (s : ℕ) (x : Unknown J K → ℤ) (old : Unknown J K → ℚ)
    (hz : ∀ k, D k (active J) = z k) (hx : ∀ u, old u = x u) (i : Row J K) :
    (scaled m z N s x i : ℚ) = (s+1 : ℚ) * activeRhs D m N s old i := by
  rw [← Exec.rhs_eq]
  have hn : (s+1 : ℚ) ≠ 0 := by positivity
  rcases i with ⟨k,a⟩|⟨j,a⟩ <;>
    simp only [scaled, dot, Exec.rhs, Exec.base, hz, hx, Int.cast_sum, Int.cast_mul,
      Int.cast_add, Int.cast_natCast, Int.cast_one] <;> field_simp <;> ring

def entry (d : K → J → ℤ) (m : K → ℕ) (i : Unknown J K) : Row J K → ℤ
  | .inl (k,a) => Pi.single i (1 : ℤ) (k,liftBelow a) -
      ∑ j, d k j * Pi.single i (1 : ℤ) (k,liftStep a j)
  | .inr (j,a) => ∑ k, (m k : ℤ) * d k j * Pi.single i (1 : ℤ) (k,liftStep a j)

theorem entry_eq (D : K → J → ℚ) (d : K → J → ℤ) (m : K → ℕ)
    (hd : ∀ k j, D k j = d k j) (i : Unknown J K) (l : Row J K) :
    (entry d m i l : ℚ) = systemMatrix D (fun k => m k) l i := by
  rw [← Exec.column_eq]
  rcases l with ⟨k,a⟩|⟨j,a⟩ <;>
    simp [entry, Exec.column, Exec.lhs, hd, Pi.single_apply]

theorem det_cast {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
    (B : Matrix ι ι ℚ) (h : ∀ i j, (A i j : ℚ) = B i j) :
    (A.det : ℚ) = B.det := by
  rw [Int.cast_det]
  exact congrArg Matrix.det (Matrix.ext h)

variable {r R M n : ℕ} {D : K → Alphabet (r+1) → ℚ} {m : K → ℕ}
  {p : Alphabet (r+1) →₀ ℤ}

theorem exact_step (h : Ready R M n (r+1) D m p) (hk : Fintype.card K ≤ M)
    (s : ℕ) (hs : s+1 ≤ n) (i : Unknown (Alphabet r) K)
    (d : K → Alphabet r → ℤ) (z : K → ℤ) (x : Unknown (Alphabet r) K → ℤ)
    (hd : ∀ k j, D k (.inl j) = d k j) (hz : ∀ k, D k (active (Alphabet r)) = z k)
    (hx : ∀ u, cells D m p s u = x u) :
    let e := squareIndexEquiv (Alphabet r) K
    let A : Matrix _ _ ℤ := Matrix.of fun l j => entry d m j (e l)
    let b := scaled m z (fun j => p (.inl j)) s x ∘ e
    let den := (s+1 : ℤ) * A.det
    den ≠ 0 ∧ ∃ y : ℕ, y < 2^bitBudget R M n ∧ cells D m p (s+1) i = y ∧
      (A.updateCol i b).det = y * den := by
  intro e A b den
  let B := squareSystemMatrix (inactiveD (I := Alphabet r) D) (fun k => (m k : ℚ))
  let v := activeRhs (I := Alphabet r) D m (fun j => p (.inl j)) s (cells D m p s) ∘ e
  have ca : (A.det : ℚ) = B.det := det_cast A B fun l j => entry_eq _ d m hd j (e l)
  have cb : ((A.updateCol i b).det : ℚ) = (B.updateCol i ((s+1 : ℚ) • v)).det := by
    apply det_cast
    intro l j
    by_cases he : j = i
    · subst j
      rw [Matrix.updateCol_self, Matrix.updateCol_self]
      exact scaled_eq (J := Alphabet r) D m z _ s x _ hz hx (e l)
    · rw [Matrix.updateCol_ne he, Matrix.updateCol_ne he]
      exact entry_eq _ d m hd j (e l)
  obtain ⟨nz, -, -, eq⟩ := h.cramer hk s hs i
  change B.det ≠ 0 at nz
  change (B.updateCol i v).det / B.det = cells D m p (s+1) i at eq
  obtain ⟨y, hy, ey⟩ := h.stored (s+1) hs i
  change cells D m p (s+1) i = y at ey
  rw [ey, div_eq_iff nz] at eq
  have na : A.det ≠ 0 := fun ha => nz (by rw [← ca, ha, Int.cast_zero])
  refine ⟨mul_ne_zero (by positivity) na, y, hy, ey, ?_⟩
  apply Int.cast_injective (R := ℚ)
  rw [cb, Matrix.det_updateCol_smul, eq]
  simp only [den, Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_natCast, ca]
  ring

end HasseCounting.FrameSolve
