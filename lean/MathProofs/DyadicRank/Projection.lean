import MathProofs.DyadicRank.MergeTree

/-! Exact projection after sparse row selection, including a signed bound
for CRT of the batched numerator. The basis can be empty. -/
noncomputable section
namespace DyadicRank.Sparse
open Matrix Finset
open Pivot (over space)

variable {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype J] [Fintype I]

def cross (R : I → Finset J) (s : Finset I) : Matrix I s ℤ :=
  Matrix.of fun i j => overlap R i j.val

def numerator (R : I → Finset J) (s : Finset I) :=
  cross R s * (gram R s).adjugate

def radius (J : Type) [Fintype J] (d : ℕ) :=
  d * (limit J * Gram.cap d (limit J))

omit [DecidableEq I] [Fintype I] in
private theorem cross_eq (R : I → Finset J) (s : Finset I) :
    cross R s = binary R * (Pivot.rows (binary R) s)ᵀ := by
  ext i j
  rw [cross, of_apply, overlap_eq, Matrix.mul_apply]
  rfl

omit [Fintype I] in
theorem numerator_bound (R : I → Finset J) (s : Finset I) (i : I) (j : s) :
    |numerator R s i j| ≤ radius J s.card := by
  rw [numerator, Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k : s, (limit J : ℤ) * Gram.cap s.card (limit J) := by
      apply sum_le_sum
      intro k _
      rw [abs_mul]
      have hx : |cross R s i k| ≤ limit J := by
        have he : cross R s i k = ((R i).filter (fun x => x ∈ R k.val)).card := by
          rw [cross, of_apply, overlap, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        rw [he, abs_of_nonneg (by positivity)]
        exact Int.ofNat_le.mpr ((card_le_univ _).trans (le_max_right _ _))
      have ha := Gram.adj_bound (gram R s) (limit J) (le_max_left _ _) (gram_bound R s) k j
      rw [Fintype.card_coe] at ha
      exact mul_le_mul hx ha (abs_nonneg _) (by positivity)
    _ = _ := by simp [radius]

/-- A direct modular product, valid even at singular characteristics. -/
def table (R : I → Finset J) (s : Finset I) : Matrix I s ℤ :=
  Matrix.of fun i j => reconstruct 1 Nat.one_pos (radius J s.card) fun p =>
    (over (ZMod p) (cross R s) * (Gram.reduce p (gram R s)).adjugate) i j

omit [Fintype I] in
theorem table_eq (R : I → Finset J) (s : Finset I) : table R s = numerator R s := by
  ext i j
  apply reconstruct_exact 1 Nat.one_pos _ _ _ (numerator_bound R s i j)
  intro p _ _
  let f := Int.castRingHom (ZMod p)
  change (over (ZMod p) (cross R s) * (f.mapMatrix (gram R s)).adjugate) i j =
    ((cross R s * (gram R s).adjugate).map f) i j
  rw [← f.map_adjugate, Matrix.map_mul]
  rfl

omit [DecidableEq I] in
private theorem basis_full {R : I → Finset J} {s : Finset I} (h : BasisFor R univ s) :
    s.card = (data R).rank ∧ space (data R) = space (Pivot.rows (data R) s) := by
  have he : space (Pivot.rows (data R) univ) = space (data R) := by
    refine le_antisymm (Pivot.space_le _ _) (Submodule.span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    exact Pivot.row_mem _ _ (mem_univ i)
  refine ⟨?_, he.symm.trans h.spans.symm⟩
  rw [h.size, rank_eq_finrank_span_row, rank_eq_finrank_span_row]
  exact congrArg (fun Z : Submodule ℚ (J → ℚ) => Module.finrank ℚ Z) he

theorem BasisFor.det_ne {R : I → Finset J} {s : Finset I} (h : BasisFor R univ s) :
    (gram R s).det ≠ 0 := by
  obtain ⟨hc,he⟩ := basis_full h
  have hr : (Pivot.rows (data R) s).rank = (data R).rank := by
    rw [rank_eq_finrank_span_row, rank_eq_finrank_span_row]
    exact congrArg (fun Z : Submodule ℚ (J → ℚ) => Module.finrank ℚ Z) he.symm
  have hh : (over ℚ (gram R s)).rank = Fintype.card s := by
    rw [gram_rat, rank_self_mul_transpose, hr, Fintype.card_coe]
    exact hc.symm
  have hn := Pivot.full_det _ hh
  rw [over, ← Int.cast_det] at hn
  exact fun h => hn (by rw [show (gram R s).det = 0 from h, Int.cast_zero])

theorem BasisFor.factor {R : I → Finset J} {s : Finset I} (h : BasisFor R univ s) :
    s.card = (data R).rank ∧ (gram R s).det ≠ 0 ∧
    table R s * Pivot.rows (binary R) s = (gram R s).det • binary R := by
  obtain ⟨hc,he⟩ := basis_full h
  refine ⟨hc, h.det_ne, ?_⟩
  let U := Pivot.rows (data R) s
  have hs : ∃ C : Matrix I s ℚ, data R = C * U := by
    have hr (i : I) : (data R).row i ∈ LinearMap.range U.vecMulLinear := by
      rw [range_vecMulLinear]
      change (data R).row i ∈ space (Pivot.rows (data R) s)
      rw [← he]
      exact Submodule.subset_span ⟨i,rfl⟩
    choose c h using hr
    refine ⟨Matrix.of c, ?_⟩
    ext x y
    exact (congrFun (h x) y).symm
  have ht := Gram.scaled U (data R) hs
  have hg : U * Uᵀ = over ℚ (gram R s) := (gram_rat R s).symm
  have hz : data R * Uᵀ = over ℚ (cross R s) := by
    rw [cross_eq]
    exact (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
  let f := Int.castRingHom ℚ
  rw [hg,hz] at ht
  have ha : (over ℚ (gram R s)).adjugate = over ℚ (gram R s).adjugate :=
    (f.map_adjugate (gram R s)).symm
  rw [ha, show (over ℚ (gram R s)).det = ((gram R s).det : ℚ) from (Int.cast_det _).symm] at ht
  have hm : over ℚ (numerator R s * Pivot.rows (binary R) s) =
      (over ℚ (cross R s) * over ℚ (gram R s).adjugate) * U := by
    change ((cross R s * (gram R s).adjugate) * Pivot.rows (binary R) s).map f = _
    rw [Matrix.map_mul, Matrix.map_mul]
    rfl
  rw [← hm] at ht
  change table R s * Pivot.rows (binary R) s = (gram R s).det • binary R
  rw [table_eq]
  ext i j
  have hw := congrArg (fun M : Matrix I J ℚ => M i j) ht
  simp only [over, data, map_apply, Matrix.smul_apply, smul_eq_mul] at hw ⊢
  exact_mod_cast hw

private theorem plan_basis (R : I → Finset J) (o : Order I) :
    BasisFor R univ (plan R o).ids := by
  have h := tree_basis R (depth o) o.vertices
  rw [o.covers] at h
  exact h

theorem plan_det (R : I → Finset J) (o : Order I) :
    (gram R (plan R o).ids).det ≠ 0 := (plan_basis R o).det_ne

/-- The output table times the original binary rows is exactly the input
scaled by its nonzero common denominator. -/
theorem factor (R : I → Finset J) (o : Order I) :
    let s := (plan R o).ids
    s.card = (data R).rank ∧ (gram R s).det ≠ 0 ∧
    table R s * Pivot.rows (binary R) s = (gram R s).det • binary R := (plan_basis R o).factor

end DyadicRank.Sparse
