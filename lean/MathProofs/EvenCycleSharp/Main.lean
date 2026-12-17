import MathProofs.EvenCycleSharp.Statement
import MathProofs.EvenCycleSharp.Witness
import MathProofs.StrongCliqueBound.KGLow.Main

/-! Exact maximum for hosts without a cycle of length `2k`. The upper bound is the
general theorem `KGLow.c2kfree_strongClique_le`, valid from the threshold
`f(k) = KGLow.threshR1 k`, which is `4k - 2` for `k ≤ 9` and `⌊22k/5⌋ - 4` for
`k ≥ 10`. The hairy complete graph on `2k - 1` vertices attains the bound. Since
`f(k) ≤ 6(k - 1)`, every threshold of the form `7(k - 1) - g` with `g ≤ k - 1`
suffices. Each threshold is recorded with the maximum written both as
`(2k - 1)(Δ - k + 1)` and as `(2k - 1)Δ - binom(2k - 1, 2)`. -/
namespace EvenCycleSharp
open SimpleGraph

/-- The general threshold never exceeds `6(k - 1)`. -/
theorem threshold_le_six {k : ℕ} (hk : 3 ≤ k) : KGLow.threshR1 k ≤ 6 * (k - 1) := by
  unfold KGLow.threshR1
  split <;> omega

/-- The two forms of the extremal value agree: `(2k - 1)(Δ - k + 1)` plus
`binom(2k - 1, 2)` is `(2k - 1)Δ`. -/
theorem value_add {k Δ : ℕ} (hk : 1 ≤ k) (hΔ : k ≤ Δ) :
    (2 * k - 1) * (Δ - k + 1) + (2 * k - 1).choose 2 = (2 * k - 1) * Δ := by
  rw [Nat.choose_two_right]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, Δ = j + 1 + e := ⟨Δ - (j + 1), by omega⟩
  rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, show j + 1 + e - (j + 1) + 1 = e + 1 by omega,
    show 2 * j + 1 - 1 = 2 * j by omega,
    show (2 * j + 1) * (2 * j) = 2 * ((2 * j + 1) * j) by ring,
    Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  ring

/-- The upper bound for any finite set of pairwise strong edges, in any finite
vertex universe, once `Δ` reaches the general threshold. -/
theorem upper {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k Δ : ℕ} (hk : 3 ≤ k) (lo : KGLow.threshR1 k ≤ Δ) (cap : ∀ v, G.degree v ≤ Δ)
    (free : ¬ ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2 * k)
    {F : Finset (Sym2 V)} (sub : F ⊆ G.edgeFinset) (pair : Strong G F) :
    F.card ≤ (2 * k - 1) * (Δ - k + 1) := by
  have edges : ∀ e ∈ F, e ∈ G.edgeSet := fun _ h => mem_edgeFinset.mp (sub h)
  exact KGLow.c2kfree_strongClique_le G hk lo (G.maxDegree_le_of_forall_degree_le _ cap)
    free F edges ((strong_iff edges).mp pair)

/-- The hairy complete graph on `2k - 1` vertices with `Δ - (2k - 2)` leaves at
each vertex realizes `(2k - 1)(Δ - k + 1)`, independently of the upper bound. -/
theorem attains (k Δ : ℕ) (hk : 2 ≤ k) (lo : 2 * k - 2 ≤ Δ) :
    (2 * k - 1) * (Δ - k + 1) ∈ sizes k Δ := by
  obtain ⟨n, hn⟩ : ∃ n, n = 2 * k - 1 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Δ - (2 * k - 2) := ⟨_, rfl⟩
  refine ⟨Hairy.V n r, inferInstance, Hairy.graph n r, inferInstance,
    (Hairy.graph n r).edgeFinset, ?_, Hairy.cycle_free n r (2 * k) (by omega),
    Finset.Subset.refl _, ?_, ?_⟩
  · intro v
    exact (Hairy.degree_le n r v).trans (by omega)
  · intro a b c d e f
    exact Hairy.strong n r a b c d (mem_edgeFinset.mp e) (mem_edgeFinset.mp f)
  · have h := Hairy.two_mul_edge_count n r
    have hΔ : n - 1 + r = Δ := by omega
    have hsum : Δ + r = 2 * (Δ - k + 1) := by omega
    rw [hΔ, ← Nat.mul_add, hsum, Nat.mul_left_comm] at h
    rw [← hn]
    omega

/-- The exact maximum from the general threshold. -/
theorem sharp (k Δ : ℕ) (hk : 3 ≤ k) (lo : KGLow.threshR1 k ≤ Δ) :
    IsGreatest (sizes k Δ) ((2 * k - 1) * (Δ - k + 1)) := by
  have four := KGLow.four_mul_sub_two_le_threshR1 hk
  refine ⟨attains k Δ (by omega) (by omega), ?_⟩
  rintro m ⟨W,f,G,g,F,cap,free,sub,pair,rfl⟩
  exact upper hk lo cap free sub pair

/-- The exact maximum from the general threshold, written as
`(2k - 1)Δ - binom(2k - 1, 2)`. -/
theorem sharp_sub (k Δ : ℕ) (hk : 3 ≤ k) (lo : KGLow.threshR1 k ≤ Δ) :
    IsGreatest (sizes k Δ) ((2 * k - 1) * Δ - (2 * k - 1).choose 2) := by
  have four := KGLow.four_mul_sub_two_le_threshR1 hk
  have e := value_add (k := k) (Δ := Δ) (by omega) (by omega)
  rw [show (2 * k - 1) * Δ - (2 * k - 1).choose 2 = (2 * k - 1) * (Δ - k + 1) by omega]
  exact sharp k Δ hk lo

/-- The exact maximum whenever `Δ ≥ 6(k - 1)`. -/
theorem sharp_of_six (k Δ : ℕ) (hk : 3 ≤ k) (lo : 6 * (k - 1) ≤ Δ) :
    IsGreatest (sizes k Δ) ((2 * k - 1) * (Δ - k + 1)) :=
  sharp k Δ hk ((threshold_le_six hk).trans lo)

/-- The threshold `7(k - 1) - max(1, ⌊(k - 1)/100⌋)` for every `k ≥ 4`. -/
theorem sharp_hundred (k Δ : ℕ) (hk : 4 ≤ k) (lo : 7 * (k - 1) - max 1 ((k - 1) / 100) ≤ Δ) :
    IsGreatest (sizes k Δ) ((2 * k - 1) * (Δ - k + 1)) := by
  refine sharp_of_six k Δ (by omega) (le_trans ?_ lo)
  rcases le_total ((k - 1) / 100) 1 with h | h
  · rw [max_eq_left h]; omega
  · rw [max_eq_right h]; omega

/-- On the threshold of PR #192 the degree cap is at least `k`. -/
theorem hundred_degree_ge {k Δ : ℕ} (hk : 4 ≤ k)
    (lo : 7 * (k - 1) - max 1 ((k - 1) / 100) ≤ Δ) : k ≤ Δ := by
  rcases le_total ((k - 1) / 100) 1 with h | h
  · rw [max_eq_left h] at lo; omega
  · rw [max_eq_right h] at lo; omega

/-- The headline of PR #192 with the maximum written as in the claim,
`(2k - 1)Δ - binom(2k - 1, 2)`. -/
theorem sharp_hundred_sub (k Δ : ℕ) (hk : 4 ≤ k)
    (lo : 7 * (k - 1) - max 1 ((k - 1) / 100) ≤ Δ) :
    IsGreatest (sizes k Δ) ((2 * k - 1) * Δ - (2 * k - 1).choose 2) := by
  have big := hundred_degree_ge hk lo
  have e := value_add (k := k) (Δ := Δ) (by omega) big
  rw [show (2 * k - 1) * Δ - (2 * k - 1).choose 2 = (2 * k - 1) * (Δ - k + 1) by omega]
  exact sharp_hundred k Δ hk lo

/-- The threshold `7K - ⌊K/56⌋ + 1` with `K = k - 1 ≥ 200`. -/
theorem sharp_fifty_six (k Δ : ℕ) (hk : 201 ≤ k) (lo : 7 * (k - 1) - (k - 1) / 56 + 1 ≤ Δ) :
    IsGreatest (sizes k Δ) ((2 * k - 1) * (Δ - k + 1)) :=
  sharp_of_six k Δ (by omega) (by omega)

/-- The threshold `7K - ⌊131K/250⌋ + 1` with `K = k - 1 ≥ 1000`. -/
theorem sharp_131_250 (k Δ : ℕ) (hk : 1001 ≤ k)
    (lo : 7 * (k - 1) - 131 * (k - 1) / 250 + 1 ≤ Δ) :
    IsGreatest (sizes k Δ) ((2 * k - 1) * (Δ - k + 1)) :=
  sharp_of_six k Δ (by omega) (by omega)

end EvenCycleSharp
