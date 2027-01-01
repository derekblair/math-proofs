import MathProofs.DyadicRank.StoredFastLoopCorrect

/-! Row spaces are compared on the common target type, even when
the input and selected panels have different row counts. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot
open Matrix
open DyadicRank.Pivot (space)
variable {K : Type} [Field K] {n q : ℕ} {N : Rows} {t : Shore} {xs ys : List ℕ}

def row (K : Type) [Field K] (n : ℕ) (N : Rows) (t : Shore) (x : ℕ) :=
  fun j : Fin n => if j ∈ supports n N t x then (1 : K) else 0

def rows (K : Type) [Field K] (n : ℕ) (N : Rows) (t : Shore) (xs : List ℕ) :=
  space (panel K n N t xs)

theorem row_mem {x : ℕ} (hx : x ∈ xs) : row K n N t x ∈ rows K n N t xs := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
  exact Submodule.subset_span ⟨i,rfl⟩

theorem rows_le {S : Submodule K (Fin n → K)}
    (h : ∀ x ∈ xs, row K n N t x ∈ S) : rows K n N t xs ≤ S := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact h _ (List.get_mem xs i)

theorem rows_mono (h : xs ⊆ ys) : rows K n N t xs ≤ rows K n N t ys :=
  rows_le fun _ hx => row_mem (h hx)

theorem rows_join (xs ys : List ℕ) :
    rows K n N t (xs ++ ys) = rows K n N t xs ⊔ rows K n N t ys := by
  refine le_antisymm (rows_le ?_) (sup_le (rows_mono (List.subset_append_left _ _))
    (rows_mono (List.subset_append_right _ _)))
  intro x hx
  rcases List.mem_append.mp hx with hx|hx
  · exact Submodule.mem_sup_left (row_mem hx)
  · exact Submodule.mem_sup_right (row_mem hx)

theorem rank_eq (he : rows K n N t xs = rows K n N t ys) :
    (panel K n N t xs).rank = (panel K n N t ys).rank := by
  rw [rank_eq_finrank_span_row, rank_eq_finrank_span_row]
  exact congrArg (fun S : Submodule K (Fin n → K) => Module.finrank K S) he

theorem rank_le (h : xs ⊆ ys) : (panel K n N t xs).rank ≤ (panel K n N t ys).rank := by
  rw [rank_eq_finrank_span_row, rank_eq_finrank_span_row]
  exact Submodule.finrank_mono (rows_mono h)

structure Basis (K : Type) [Field K] (n : ℕ) (N : Rows) (t : Shore)
    (xs ys : List ℕ) : Prop where
  subset : ys ⊆ xs
  distinct : ys.Nodup
  same : rows K n N t ys = rows K n N t xs
  size : ys.length = (panel K n N t xs).rank

theorem basis_of (hd : xs.Nodup) (hh : ∃ zs, (ys ++ zs).Perm xs)
    (he : Enough xs (panel K n N t xs) ys) : Basis K n N t xs ys := by
  obtain ⟨zs,hp⟩ := hh
  have hs : ys ⊆ xs := fun _ hy => hp.mem_iff.mp (List.mem_append_left _ hy)
  have hu := (List.nodup_append'.mp (hp.nodup_iff.mpr hd)).1
  have hm : rows K n N t ys = rows K n N t xs := by
    refine le_antisymm (rows_mono hs) (rows_le ?_)
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
    exact he.2 _ (fun _ hy => row_mem hy) i
  have hb := Matrix.rank_le_card_height (panel K n N t ys)
  rw [rank_eq hm, Fintype.card_fin] at hb
  exact ⟨hs,hu,hm,le_antisymm he.1 hb⟩

end DyadicRank.StoredBit.FastLoop.Pivot
