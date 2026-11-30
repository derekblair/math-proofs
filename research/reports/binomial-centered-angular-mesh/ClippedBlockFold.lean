namespace AgrawalIV1
open scoped BigOperators

/-- A structural fuel recursion for clipped positive-length consecutive blocks. -/
def clippedBlockFold (M : ℕ) (width : ℕ → ℕ) (term : ℕ → ℕ → ℕ) :
    ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, l =>
    if l < M then
      let u := min M (l+(max 1 (width l)))
      term l u + clippedBlockFold M width term fuel u
    else 0

theorem clippedBlockFold_sound {M : ℕ} {width : ℕ → ℕ} {term : ℕ → ℕ → ℕ}
    {f : ℕ → ℝ} {D : ℝ} (hD : 0 < D)
    (hterm : ∀ l u : ℕ, l < u → u ≤ M →
      ∑ k ∈ Finset.Ico l u, f k ≤ (term l u:ℝ)/D)
    (fuel l : ℕ) (hf : M-l ≤ fuel) :
    ∑ k ∈ Finset.Ico l M, f k ≤ (clippedBlockFold M width term fuel l:ℝ)/D := by
  induction fuel generalizing l with
  | zero =>
    have h : M ≤ l := by omega
    simp [Finset.Ico_eq_empty_of_le h,clippedBlockFold]
  | succ fuel ih =>
    by_cases hl : l<M
    · let u := min M (l+max 1 (width l))
      have hu : u≤M := min_le_left _ _
      have hw : 1 ≤ max 1 (width l) := le_max_left _ _
      have hlt : l<u := lt_min hl (by omega)
      have hnext : M-u ≤ fuel := by omega
      have hempty : Disjoint (Finset.Ico l u) (Finset.Ico u M) := by
        apply Finset.disjoint_left.mpr
        intro k h1 h2
        exact (Nat.not_lt_of_ge (Finset.mem_Ico.1 h2).1) (Finset.mem_Ico.1 h1).2
      rw [←Finset.Ico_union_Ico_eq_Ico hlt.le hu,Finset.sum_union hempty]
      have hh := add_le_add (hterm l u hlt hu) (ih u hnext)
      simp only [clippedBlockFold,if_pos hl]
      change _ ≤ ((term l u+clippedBlockFold M width term fuel u:ℕ):ℝ)/D
      rw [Nat.cast_add,add_div]
      exact hh
    · have h : M≤l := Nat.le_of_not_gt hl
      simp [Finset.Ico_eq_empty_of_le h,clippedBlockFold,hl]

#print axioms clippedBlockFold_sound
end AgrawalIV1
