import HasseMachineDegree

/-! The one-edge runs have explicit answers. Pair rank assignments by
exchanging the ranks of the two endpoints of the sole comparison. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT

private theorem count_before {n : ℕ} (x y : Fin n) (ne : x ≠ y) :
    (∑ σ : Equiv.Perm (Fin n), if σ x < σ y then 1 else (0 : ℕ)) = n.factorial / 2 := by
  let score := fun σ : Equiv.Perm (Fin n) => if σ x < σ y then 1 else (0 : ℕ)
  let swap := fun σ : Equiv.Perm (Fin n) => (Equiv.swap x y).trans σ
  have twice (σ : Equiv.Perm (Fin n)) : swap (swap σ) = σ := by
    ext i
    simp [swap]
  let e : Equiv.Perm (Equiv.Perm (Fin n)) := ⟨swap, swap, twice, twice⟩
  have pair (σ : Equiv.Perm (Fin n)) : score σ + score (swap σ) = 1 := by
    have diff : σ x ≠ σ y := fun eq => ne (σ.injective eq)
    rcases lt_or_gt_of_ne diff with h | h <;> simp [score, swap, h, not_lt_of_ge h.le]
  have total : (∑ σ, score σ) + (∑ σ, score (swap σ)) = n.factorial := by
    rw [← Finset.sum_add_distrib]
    simp only [pair, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, smul_eq_mul, mul_one]
  have same : (∑ σ, score (swap σ)) = ∑ σ, score σ := Equiv.sum_comp e score
  rw [same] at total
  change (∑ σ, score σ) = n.factorial / 2
  omega

theorem oneEdge_count (m : ℕ) : count (oneEdge m) = (m+3).factorial / 2 := by
  classical
  let x : Fin (oneEdge m).n := ⟨0, by change 0 < m+3; omega⟩
  let y : Fin (oneEdge m).n := ⟨1, by change 1 < m+3; omega⟩
  have ne : x ≠ y := fun eq => Nat.zero_ne_one (congrArg Fin.val eq)
  have edge (σ : Equiv.Perm (Fin (oneEdge m).n)) :
      linearExtension (oneEdge m) σ ↔ σ x < σ y := by
    refine ⟨fun h => h x y rfl, ?_⟩
    intro h i j hit
    change decide (i.val = 0 ∧ j.val = 1) = true at hit
    obtain ⟨a,b⟩ := of_decide_eq_true hit
    rw [show i = x from Fin.ext a, show j = y from Fin.ext b]
    exact h
  rw [count, Finset.card_filter]
  refine Eq.trans ?_ (count_before x y ne)
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : σ x < σ y
  · rw [ite_eq_left ((edge σ).mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt (edge σ).mp h), ite_eq_right h]

end HasseCounting.Stack.SampleSweep.Segment
