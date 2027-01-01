import MathProofs.Erdos151.RamseyWindow96
import MathProofs.Erdos151.RamseyPartition96

/-! The unmarked hypotheses at 130 split into eight tested branches
and the four branches with an exact score balance. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open MarkSums
namespace Window96

theorem cover (first : Copy68At through76) (last : NoHigh) (cuts : List (ℕ × ℕ)) :
    Copy68At cuts := by
  intro X r x cut _
  exact cover_cut last r x cut.1 cut.2 (first r x cut)

end Window96

theorem bound_from_high96 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : PocketContactTest 258) (copy : Copy67)
    (small : Window96.Copy68At Window96.through76) (large : Window96.NoHigh)
    (first : Endpoint117 131 forty131) (second : Endpoint117 132 only132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T := by
  have full := Window96.cover small large
  exact bound_from_windows96 G hk n h short copy (full _) (full _) first second

end Erdos151
