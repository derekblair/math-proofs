import MathProofs.Erdos151.RamseyActivePair
import MathProofs.Erdos151.RamseyQuietCuts

/-! The same pair and star work at consecutive orders. The larger
order uses only the existing counting cutoffs. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151

theorem bound_from_quiet {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    {r : ℕ} (base : 41 ≤ r) (n : r + 22 ≤ Fintype.card V) (h : H13 V)
    (eight : ∀ S : Finset V, RamseyOn S (r-12) 8)
    (nine : ∀ S : Finset V, RamseyOn S (r-5) 9) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T := by
  apply transversal_of_core_case G hk h
  intro F bd core
  have steps : ActiveCuts.Steps G F r := by
    constructor
    · intro S size live
      exact ActiveCuts.active_ten core hk bd nine eight (by omega) (by omega) (by omega) live
    intro S size live
    exact ActiveCuts.active_nine core hk bd eight (by omega) (by omega) live
  exact steps.finish base hk bd core n

theorem bound_from_quiet64 {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 64 ≤ Fintype.card V) (h : H13 V) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_quiet G hk (r := 42) (by decide) n h ramsey_eight_counting ramsey_nine

theorem bound_from_quiet63 {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V)
    (eight : ∀ S : Finset V, RamseyOn S 29 8)
    (nine : ∀ S : Finset V, RamseyOn S 36 9) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_quiet G hk (r := 41) (by decide) n h eight nine

end Erdos151
