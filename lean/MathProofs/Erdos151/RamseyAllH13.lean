import MathProofs.Erdos151.RamseyActive61
import MathProofs.Erdos151.RamseyWitness60Tree

/-! Remove the remaining order assumption by pulling the witness
back along an embedding of any type of cardinality at most 60. -/
open Finset
namespace Erdos151

variable {V : Type*} [Fintype V]

theorem order_of_forces13 (h : Forces V 13) : 61 ≤ Fintype.card V :=
  Witness60.order_of_cap Witness60.cap h

theorem free_of_forces13 (G : SimpleGraph V) (hk : G.CliqueFree 4) (h : Forces V 13) :
    HasFree G 13 :=
  free_from_61 G hk (order_of_forces13 h) h

/-- The K₄-free case at H = 13. No numerical assumption on the order. -/
theorem bound_h13 (G : SimpleGraph V) (hk : G.CliqueFree 4) (h : H13 V) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  transversal_bound G (free_of_forces13 G hk h.1)

end Erdos151
