import MathProofs.DyadicRank.StoredFastLoopSample

/-! Realize a contiguous target shore by its half-open interval.
The same positions index the rational host and its modular reduction. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot
open Matrix
variable {n : ℕ} {xs ys : List (Fin n)} {N : Rows}

def pos (xs : List (Fin n)) := xs.map Fin.val

def Interval (xs : List (Fin n)) := ∃ b, pos xs = List.range' b xs.length ∧ b+xs.length ≤ n

theorem pos_finRange (n : ℕ) : pos (List.finRange n) = List.range n := by
  apply List.ext_getElem
  · simp [pos]
  · intro i hi hj
    simp [pos]

theorem interval_all (n : ℕ) : Interval (List.finRange n) :=
  ⟨0, by rw [pos_finRange, List.range_eq_range', List.length_finRange], by simp⟩

theorem pos_left (xs : List (Fin n)) : pos (DyadicRank.left xs) = left (pos xs) := by
  simp [pos, left, DyadicRank.left]

theorem pos_right (xs : List (Fin n)) : pos (DyadicRank.right xs) = right (pos xs) := by
  simp [pos, right, DyadicRank.right]

theorem Interval.split (h : Interval xs) :
    Interval (DyadicRank.left xs) ∧ Interval (DyadicRank.right xs) := by
  obtain ⟨b,hb,hn⟩ := h
  constructor
  · refine ⟨b, ?_, ?_⟩
    · rw [pos_left, left, hb, List.length_range', List.take_range'_of_length_ge (by omega)]
      simp [DyadicRank.left, Nat.div_le_self]
    · simp only [DyadicRank.left,List.length_take]; omega
  · refine ⟨b+xs.length/2, ?_, ?_⟩
    · rw [pos_right, right, hb, List.length_range', List.drop_range']
      simp [DyadicRank.right]
    · simp only [DyadicRank.right,List.length_drop]; omega

theorem Interval.shore (h : Interval ys) :
    (span (pos ys)).2 ≤ n ∧ ∀ j : Fin n, j ∈ ys.toFinset ↔
      (span (pos ys)).1 ≤ j.val ∧ j.val < (span (pos ys)).2 := by
  obtain ⟨b,hb,hn⟩ := h
  have hm (j : Fin n) : j ∈ ys.toFinset ↔ j.val ∈ pos ys := by
    simp [pos, ← Fin.ext_iff]
  by_cases h0 : ys.length = 0
  · simp [List.length_eq_zero_iff.mp h0, pos, span]
  have hh : (pos ys).headD 0 = b := by
    rw [hb]
    cases hlen : ys.length with
    | zero => contradiction
    | succ k => rfl
  simp only [span,hh]
  simp only [hm,hb,List.length_range',List.mem_range'_1]
  exact ⟨hn,fun _ => True.intro⟩

def host (n : ℕ) (N : Rows) : Mat (Fin n) :=
  Matrix.of fun x y => if y.val ∈ N x.val then 1 else 0

theorem rational_le (N : Rows) (xs : List (Fin n)) (hy : Interval ys) :
    (panel ℚ n N (span (pos ys)) (pos xs)).rank ≤
      (cut (host n N) xs.toFinset ys.toFinset).rank := by
  let f : Fin (pos xs).length → Fin n := fun i =>
    xs.get ⟨i.val,by simpa [pos] using i.isLt⟩
  have he : panel ℚ n N (span (pos ys)) (pos xs) =
      (cut (host n N) xs.toFinset ys.toFinset).submatrix f id := by
    ext i j
    have hx : f i ∈ xs.toFinset := List.mem_toFinset.mpr (List.get_mem ..)
    have hv : (pos xs).get i = (f i).val := by rw [List.get_eq_getElem]; simp [f,pos]
    simp only [panel, StoredPivot.mat, Matrix.of_apply, supports, Finset.mem_filter,
      Finset.mem_univ, true_and, hit, hv, ← hy.shore.2 j, Matrix.submatrix_apply, id_eq]
    by_cases hj : j ∈ ys.toFinset
    · simp [hj,cut_apply _ hx hj,host]
    · simp only [hj, and_false, ite_false, cut, mask, Matrix.mul_diagonal,mul_zero]
  rw [he]
  exact Matrix.rank_submatrix_le ..

theorem modular_le (q : ℕ) [Fact q.Prime] (n : ℕ) (N : Rows) (t : Shore) (vs : List ℕ) :
    (panel (ZMod q) n N t vs).rank ≤ (panel ℚ n N t vs).rank := by
  have eq (K : Type) [Field K] :
      DyadicRank.Pivot.over K (panel ℤ n N t vs) = panel K n N t vs := by
    ext i j
    simp [DyadicRank.Pivot.over,panel,StoredPivot.mat]
  simpa only [eq] using DyadicRank.Pivot.reduction_le (panel ℤ n N t vs) q

end DyadicRank.StoredBit.FastLoop.Pivot
