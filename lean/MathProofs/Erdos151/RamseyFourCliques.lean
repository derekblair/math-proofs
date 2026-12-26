import MathProofs.Erdos151.CliqueReduction
import MathProofs.Erdos151.RamseyAllH13

/-! The local edge condition allows overlapping maximal cliques
of unbounded size. The bound only uses the lower half of H = 13. -/
open Finset
namespace Erdos151

variable {V : Type*} [Fintype V]

theorem bound_of_four_cliques (G : SimpleGraph V) (p : FourCliqueCondition G)
    (h : Forces V 13) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  p.transfer fun H _ hk => free_of_forces13 H hk h

end Erdos151
