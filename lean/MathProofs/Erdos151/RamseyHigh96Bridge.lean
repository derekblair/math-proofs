import MathProofs.Erdos151.RamseyWindow96
import MathProofs.Erdos151.RamseyHigh96

/-! The unmarked hypotheses at 130 split into eight tested branches
and the four branches with an exact score balance. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open MarkSums
namespace Window96

def CopyHigh : Prop :=
  ∀ {X : Point → Finset Point} (r : ResidualGraph 130 130 X) (x : Point),
    cut68 r.graph univ x → High r.graph (dual r.graph univ x) → Contains34 X

theorem cover (first : Copy68At through76) (last : CopyHigh) (cuts : List (ℕ × ℕ)) :
    Copy68At cuts := by
  intro X r x cut _
  have size := dual_size (G := r.graph) (mem_univ x)
  rw [card_univ,Fintype.card_fin,cut.1] at size
  have n : (dual r.graph univ x).card = 25 := by omega
  exact (alternative (r.thin34.away (mem_univ x)) n cut.2).elim
    (first r x cut) (last r x cut)

end Window96

theorem bound_from_high96 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : PocketContactTest 258) (copy : Copy67)
    (small : Window96.Copy68At Window96.through76) (large : Window96.CopyHigh)
    (first : Endpoint117 131 forty131) (second : Endpoint117 132 only132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T := by
  exact bound_from_windows96 G hk n h short copy (Window96.cover small large _)
    (Window96.cover small large _) first second

end Erdos151
