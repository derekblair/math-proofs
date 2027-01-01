import MathProofs.DyadicRank.Layout

/-! Two-terminal series-parallel expressions. Assignments for disjoint
interiors are independent. A series join introduces one weighted role.
At a parallel root the evaluator contracts two children directly. -/
noncomputable section
namespace DyadicRank
open Matrix Finset

inductive Net (V : Type) where
  | edge
  | series (u : V → ℚ) (l r : Net V)
  | parallel (l r : Net V)

namespace Net
variable {V : Type}

def width : Net V → ℕ
  | .edge => 1
  | .series _ l r => max l.width r.width
  | .parallel l r => l.width + r.width

def coeff : Net V → ℕ
  | .edge => 1
  | .series _ l r => l.coeff + r.coeff
  | .parallel l r => l.coeff * r.coeff

def Config : Net V → Type
  | .edge => Unit
  | .series _ l r => V × l.Config × r.Config
  | .parallel l r => l.Config × r.Config

def weight (A : Mat V) : (P : Net V) → V → V → P.Config → ℚ
  | .edge, x, y, _ => A x y
  | .series u l r, x, y, f =>
    weight A l x f.1 f.2.1 * u f.1 * weight A r f.1 y f.2.2
  | .parallel l r, x, y, f => weight A l x y f.1 * weight A r x y f.2

variable [Fintype V] [DecidableEq V]

instance configs : (P : Net V) → Fintype P.Config
  | .edge => inferInstanceAs (Fintype Unit)
  | .series _ l r => by
    letI := configs l
    letI := configs r
    exact inferInstanceAs (Fintype (V × l.Config × r.Config))
  | .parallel l r => by
    letI := configs l
    letI := configs r
    exact inferInstanceAs (Fintype (l.Config × r.Config))

def pointwise (M N : Mat V) : Mat V := Matrix.of fun x y => M x y * N x y

def kernel (A : Mat V) : Net V → Mat V
  | .edge => A
  | .series u l r => kernel A l * diagonal u * kernel A r
  | .parallel l r => pointwise (kernel A l) (kernel A r)

theorem kernel_eq (A : Mat V) (P : Net V) (x y : V) :
    kernel A P x y = ∑ f : P.Config, weight A P x y f := by
  induction P generalizing x y with
  | edge =>
    change A x y = ∑ _f : Unit, A x y
    simp
  | series u l r hl hr =>
    change _ = ∑ f : V × l.Config × r.Config,
      weight A l x f.1 f.2.1 * u f.1 * weight A r f.1 y f.2.2
    rw [kernel, Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Matrix.mul_diagonal, Fintype.sum_prod_type, hl, hr, sum_mul, mul_sum]
  | parallel l r hl hr =>
    change _ = ∑ f : l.Config × r.Config, weight A l x y f.1 * weight A r x y f.2
    rw [kernel, pointwise, Matrix.of_apply, hl, hr, Fintype.sum_prod_type]
    simp_rw [sum_mul, mul_sum]

private theorem point_rank_aux (ts : List (Term V)) (N : Mat V) :
    (pointwise (Matrix.of (decode ts)) N).rank ≤ ts.length * N.rank := by
  induction ts with
  | nil =>
    have he : pointwise (Matrix.of (decode ([] : List (Term V)))) N = 0 := by
      ext x y
      simp [pointwise, decode]
    simp [he]
  | cons t ts ih =>
    have he : pointwise (Matrix.of (decode (t :: ts))) N =
        diagonal t.1 * N * diagonal t.2 + pointwise (Matrix.of (decode ts)) N := by
      ext x y
      simp [pointwise, decode, Matrix.diagonal_mul, Matrix.mul_diagonal]
      ring
    rw [he, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact (rank_subadd _ _).trans (Nat.add_le_add
      ((rank_mul_le_left (diagonal t.1 * N) (diagonal t.2)).trans (rank_mul_le_right _ _)) ih)

theorem point_rank (o : Order V) (M N : Mat V) :
    (pointwise M N).rank ≤ M.rank * N.rank := by
  have he : Matrix.of (decode (recover o M)) = M := by
    ext x y
    exact (recover_spec o M).2 x y
  simpa only [he, (recover_spec o M).1] using point_rank_aux (recover o M) N

private theorem out_point (o : Order V) (M N : Mat V) (s : Finset V) :
    outgoing (pointwise M N) s ≤ outgoing M s * outgoing N s := by
  have he : cut (pointwise M N) s sᶜ = pointwise (cut M s sᶜ) (cut N s sᶜ) := by
    ext x y
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;>
      simp [cut, mask, pointwise, Matrix.diagonal_mul, Matrix.mul_diagonal, hx, hy]
  unfold outgoing
  rw [he]
  exact point_rank o _ _

theorem out_bound (o : Order V) (A : Mat V) (P : Net V) (s : Finset V) :
    outgoing (kernel A P) s ≤ P.coeff * (1 + outgoing A s) ^ P.width := by
  have h : 1 ≤ 1 + outgoing A s := by omega
  induction P with
  | edge => simp [kernel, coeff, width]
  | series u l r hl hr =>
    rw [kernel, width, coeff, add_mul]
    exact (outgoing_product _ _ _).trans (Nat.add_le_add
      (((outgoing_scale _ _ _).trans hl).trans
        (Nat.mul_le_mul_left _ (pow_le_pow_right₀ h (le_max_left _ _))))
      (hr.trans (Nat.mul_le_mul_left _ (pow_le_pow_right₀ h (le_max_right _ _)))))
  | parallel l r hl hr =>
    rw [kernel, width, coeff, pow_add, mul_mul_mul_comm]
    exact (out_point o _ _ _).trans (Nat.mul_le_mul hl hr)

theorem kernel_width (o : Order V) (A : Mat V) (r : ℕ)
    (h : bounded A r (depth o) o.vertices) (P : Net V) :
    bounded (kernel A P) (P.coeff * (1 + depth o * r)^P.width) (depth o) o.vertices :=
  lift_width A _ (fun t => P.coeff * (1+t)^P.width)
    (fun _ _ e => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left e 1) _))
    (out_bound o A P) o r h

/-- The scalar evaluator never requests the outermost pointwise product. -/
def requests (A : Mat V) (P : Net V) : List (Mat V) :=
  match P with
  | .parallel l r => [kernel A l, kernel A r]
  | _ => [kernel A P]

def scalarWidth (P : Net V) : ℕ :=
  match P with
  | .parallel l r => max l.width r.width
  | _ => P.width

def scalarCoeff (P : Net V) : ℕ :=
  match P with
  | .parallel l r => max l.coeff r.coeff
  | _ => P.coeff

theorem requests_width (o : Order V) (A : Mat V) (r : ℕ)
    (h : bounded A r (depth o) o.vertices) (P : Net V) :
    ∀ M ∈ requests A P,
      bounded M (P.scalarCoeff * (1 + depth o * r)^P.scalarWidth) (depth o) o.vertices := by
  cases P with
  | parallel l q =>
    simp only [requests, scalarCoeff, scalarWidth, List.mem_cons, List.not_mem_nil, or_false]
    have ht : 1 ≤ 1 + depth o * r := by omega
    rintro M (rfl | rfl)
    · exact bounded_mono (kernel_width o A r h l)
        (Nat.mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ ht (le_max_left _ _)))
    · exact bounded_mono (kernel_width o A r h q)
        (Nat.mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ ht (le_max_right _ _)))
  | edge | series =>
    intro M hm
    simp only [requests, List.mem_singleton] at hm
    subst M
    exact kernel_width o A r h _

theorem scalar_eq (o : Order V) (A : Mat V) (P : Net V) (u v : V → ℚ) :
    dyadic o true (requests A P) u v =
      ∑ x, ∑ y, u x * v y * ∑ f : P.Config, weight A P x y f := by
  rw [dyadic_eq]
  simp_rw [← kernel_eq]
  cases P <;> simp [requests, entries, kernel, pointwise]

end Net
end DyadicRank
