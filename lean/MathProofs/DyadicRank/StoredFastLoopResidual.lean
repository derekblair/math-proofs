import MathProofs.DyadicRank.StoredFastLoopSample

/-! A sufficient set of labels can be tested against an arbitrary row
subspace. This carries the original names through a pivot without
renumbering the unused list. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot
open Matrix
variable {K : Type} [Field K] {n : ℕ} {xs ys us : List ℕ}
variable {A : Matrix (Fin xs.length) (Fin n) K} {i : Fin xs.length} {j : Fin n}

def Enough (xs : List ℕ) (A : Matrix (Fin xs.length) (Fin n) K) (ys : List ℕ) :=
  ys.length ≤ A.rank ∧ ∀ S : Submodule K (Fin n → K),
    (∀ i, xs.get i ∈ ys → A.row i ∈ S) → ∀ i, A.row i ∈ S

def Live (xs : List ℕ) (A : Matrix (Fin xs.length) (Fin n) K) (us : List ℕ) :=
  ∀ i j, A i j ≠ 0 → xs.get i ∈ us

theorem zero_enough (h : ∀ j i, A i j = 0) : Enough xs A [] := by
  refine ⟨Nat.zero_le _, fun S _ x => ?_⟩
  rw [show A.row x = 0 from funext fun y => h y x]
  exact S.zero_mem

theorem lift_enough (hp : A i j ≠ 0) (he : Enough xs (residual A i j) ys) :
    Enough xs A (xs.get i :: ys) := by
  refine ⟨(Nat.succ_le_succ he.1).trans (residual_rank_lt A hp), fun S hm => ?_⟩
  have hi := hm i List.mem_cons_self
  have diff (x : Fin xs.length) :
      (residual A i j).row x = A.row x - (A x j / A i j) • A.row i := by
    funext y
    change A x y - A x j * (A i y / A i j) = A x y - A x j / A i j * A i y
    ring
  have h := he.2 S fun x hx => by
    rw [diff]
    exact S.sub_mem (hm x (List.mem_cons_of_mem _ hx)) (S.smul_mem _ hi)
  intro x
  have hx := h x
  rw [diff] at hx
  exact (S.sub_mem_iff_left (S.smul_mem _ hi)).mp hx

theorem retire (hd : xs.Nodup) (hp : A i j ≠ 0) (hl : Live xs A us) :
    Live xs (residual A i j) (us.erase (xs.get i)) := by
  intro x y h
  have hne : xs.get x ≠ xs.get i := by
    intro e
    have := hd.get_inj_iff.mp e
    subst x
    exact h (pivot_zero hp y)
  rw [List.mem_erase_of_ne hne]
  by_contra hn
  have hz (k : Fin n) : A x k = 0 := by
    by_contra h'
    exact hn (hl x k h')
  exact h (by simp [residual,hz])

end DyadicRank.StoredBit.FastLoop.Pivot
