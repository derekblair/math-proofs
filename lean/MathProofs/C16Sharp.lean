import MathProofs.EvenCycleSharp

/-! Exact maximum for hosts without a sixteen-cycle. This is the general
even-cycle theorem at `k = 8`: the general threshold `f(8) = 4k - 2` is 30 and
the maximum `(2k - 1)(Δ - k + 1)` is `15(Δ - 7) = 15Δ - 105`. `sharp_from_42`
is the headline of PR #193 at its stated threshold. -/
namespace C16Sharp
open SimpleGraph

/-- The general threshold at `k = 8` is `4k - 2 = 30`. -/
theorem threshR1_eight : KGLow.threshR1 8 = 30 := rfl

/-- From eight onward, the two forms of the value agree: `15(Δ - 7) = 15Δ - 105`. -/
theorem value {Δ : ℕ} (lo : 8 ≤ Δ) : (2 * 8 - 1) * (Δ - 8 + 1) = 15 * Δ - 105 := by
  omega

/-- Any finite set of pairwise strong edges, in any finite vertex universe. -/
theorem upper {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (lo : 30 ≤ Δ) (cap : ∀ v, G.degree v ≤ Δ)
    (free : ¬ ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 16)
    {F : Finset (Sym2 V)} (sub : F ⊆ G.edgeFinset) (pair : EvenCycleSharp.Strong G F) :
    F.card ≤ 15 * Δ - 105 :=
  (EvenCycleSharp.upper (k := 8) (by decide) (le_trans threshR1_eight.le lo) cap free sub pair).trans_eq
    (value (by omega))

/-- The hairy fifteen-clique realizes the value at every cap from fourteen,
independently of the upper bound. -/
theorem attains (Δ : ℕ) (lo : 14 ≤ Δ) : 15 * Δ - 105 ∈ EvenCycleSharp.sizes 8 Δ := by
  have h := EvenCycleSharp.attains 8 Δ (by decide) lo
  rwa [value (by omega)] at h

/-- The sharp bound holds at every degree cap from 30 onward. -/
theorem sharp (Δ : ℕ) (lo : 30 ≤ Δ) :
    IsGreatest (EvenCycleSharp.sizes 8 Δ) (15 * Δ - 105) := by
  have h := EvenCycleSharp.sharp 8 Δ (by decide) (le_trans threshR1_eight.le lo)
  rwa [value (by omega)] at h

/-- The headline of PR #193 at its stated threshold. -/
theorem sharp_from_42 (Δ : ℕ) (lo : 42 ≤ Δ) :
    IsGreatest (EvenCycleSharp.sizes 8 Δ) (15 * Δ - 105) :=
  sharp Δ (by omega)

end C16Sharp
