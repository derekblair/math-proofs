import MathProofs.DyadicRank.ModularRank

/-! Sparse Gram merges. A row is stored by its support. Every merge returns
identifiers from the candidate set, so the next merge can still use the
original sparse supports. -/
noncomputable section
namespace DyadicRank.Sparse
open Finset Matrix
open Pivot (space over row_mem)
variable {I J : Type} [DecidableEq J]

def binary (R : I → Finset J) : Matrix I J ℤ :=
  Matrix.of fun i j => if j ∈ R i then 1 else 0

def data (R : I → Finset J) := over ℚ (binary R)

/-- One membership query per element of the left support. -/
def overlap (R : I → Finset J) (i j : I) : ℤ :=
  ∑ k ∈ R i, if k ∈ R j then 1 else 0

def gram (R : I → Finset J) (s : Finset I) : Matrix s s ℤ :=
  Matrix.of fun i j => overlap R i.val j.val

variable [Fintype J]

theorem overlap_eq (R : I → Finset J) (i j : I) :
    overlap R i j = ∑ k, binary R i k * binary R j k := by
  unfold overlap
  calc
    _ = ∑ k ∈ R i, binary R i k * binary R j k := by
      apply sum_congr rfl
      intro k hk
      simp [binary, hk]
    _ = _ := sum_subset (subset_univ _) fun k _ hk => by simp [binary, hk]

theorem gram_eq (R : I → Finset J) (s : Finset I) :
    gram R s = Pivot.rows (binary R) s * (Pivot.rows (binary R) s)ᵀ := by
  ext i j
  rw [gram, of_apply, overlap_eq, Matrix.mul_apply]
  rfl

theorem gram_rat (R : I → Finset J) (s : Finset I) :
    over ℚ (gram R s) = Pivot.rows (data R) s * (Pivot.rows (data R) s)ᵀ := by
  ext i j
  simp [over, data, Pivot.rows, gram_eq, Matrix.mul_apply]

def limit (J : Type) [Fintype J] := max 1 (Fintype.card J)

theorem gram_bound (R : I → Finset J) (s : Finset I) (i j : s) :
    |gram R s i j| ≤ limit J := by
  rw [gram_eq]
  refine (Gram.gram_bound _ ?_ i j).trans (Int.ofNat_le.mpr (le_max_right _ _))
  intro u v
  simp only [Pivot.rows, submatrix_apply, binary, of_apply]
  split <;> simp

variable [DecidableEq I]

def keep (R : I → Finset J) (s : Finset I) : Finset I :=
  (Pivot.modularRows (gram R s) (limit J)).image Subtype.val

structure BasisFor (R : I → Finset J) (s t : Finset I) : Prop where
  subset : t ⊆ s
  size : t.card = (Pivot.rows (data R) s).rank
  spans : space (Pivot.rows (data R) t) = space (Pivot.rows (data R) s)

omit [Fintype J] [DecidableEq J] [DecidableEq I] in
theorem monotone (M : Matrix I J ℚ) {s t : Finset I} (h : s ⊆ t) :
    space (Pivot.rows M s) ≤ space (Pivot.rows M t) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact row_mem M _ (h i.property)

/-- The chosen Gram rows certify independence of the corresponding
original rows by restriction of the left factor. -/
theorem keep_spec (R : I → Finset J) (s : Finset I) : BasisFor R s (keep R s) := by
  let M := data R
  let U := Pivot.rows M s
  let t := Pivot.modularRows (gram R s) (limit J)
  let u := keep R s
  have hsub : u ⊆ s := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    exact a.property
  have he : u.card = t.card := card_image_of_injective _ Subtype.val_injective
  obtain ⟨hc,hr⟩ := Pivot.modularRows_spec (gram R s) (limit J) (le_max_left _ _) (gram_bound R s)
  have hg : over ℚ (gram R s) = U * Uᵀ := gram_rat _ _
  have hg' : (over ℚ (gram R s)).rank = U.rank := by rw [hg, rank_self_mul_transpose]
  refine ⟨hsub, he.trans (hc.trans hg'), ?_⟩
  let f : t → u := fun i => ⟨i.val.val, mem_image_of_mem Subtype.val i.property⟩
  have hx : Pivot.rows (over ℚ (gram R s)) t = (Pivot.rows M u).submatrix f id * Uᵀ := by
    rw [hg]
    ext i j
    rw [Pivot.rows, submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
    rfl
  have hb : U.rank ≤ (Pivot.rows M u).rank := by
    calc
      _ = (Pivot.rows (over ℚ (gram R s)) t).rank := hg'.symm.trans hr.symm
      _ ≤ _ := by
        rw [hx]
        exact (rank_mul_le_left _ _).trans (rank_submatrix_le _ _ _)
  rw [rank_eq_finrank_span_row, rank_eq_finrank_span_row] at hb
  exact Submodule.eq_of_le_of_finrank_le (monotone M hsub) hb

omit [Fintype J] [DecidableEq J] in
private theorem union_space (M : Matrix I J ℚ) (s t : Finset I) :
    space (Pivot.rows M (s ∪ t)) = space (Pivot.rows M s) ⊔ space (Pivot.rows M t) := by
  refine le_antisymm ?_ (sup_le (monotone _ subset_union_left) (monotone _ subset_union_right))
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rcases mem_union.mp i.property with h | h
  · exact Submodule.mem_sup_left (row_mem M _ h)
  · exact Submodule.mem_sup_right (row_mem M _ h)

theorem merge {R : I → Finset J} {l r a b : Finset I}
    (hl : BasisFor R l a) (hr : BasisFor R r b) :
    BasisFor R (l ∪ r) (keep R (a ∪ b)) := by
  have h := keep_spec R (a ∪ b)
  have he : space (Pivot.rows (data R) (a ∪ b)) = space (Pivot.rows (data R) (l ∪ r)) := by
    rw [union_space, hl.spans, hr.spans, ← union_space]
  refine ⟨h.subset.trans (union_subset_union hl.subset hr.subset), ?_, h.spans.trans he⟩
  rw [h.size, rank_eq_finrank_span_row, rank_eq_finrank_span_row]
  exact congrArg (fun Z : Submodule ℚ (J → ℚ) => Module.finrank ℚ Z) he

end DyadicRank.Sparse
