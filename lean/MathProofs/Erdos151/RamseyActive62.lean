import MathProofs.Erdos151.RamseyActive63
import MathProofs.Erdos151.RamseyCompleteRows
import MathProofs.Erdos151.RamseySeven23

/-! At order 62 the pair and star leave 47 and 40 vertices.
Only the three small Ramsey cutoffs enter this specialization. -/
open Finset
namespace Erdos151

variable {V : Type*} [Fintype V]

theorem ActiveCuts.StarCutoffs.sharp : ActiveCuts.StarCutoffs V 0 :=
  ⟨ramsey_seven23,ramsey_eight29,ramsey_nine36⟩

/-- The H = 13 bound from order 62 without additional finite tests. -/
theorem bound_from_62 (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 62 ≤ Fintype.card V) (h : H13 V) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_star_cutoffs .sharp G hk n h

end Erdos151
