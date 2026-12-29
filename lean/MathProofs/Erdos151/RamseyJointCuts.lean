import MathProofs.Erdos151.RamseyUnion66
import MathProofs.Erdos151.RamseyLocalCover
import MathProofs.Erdos151.RamseyForceBudget

/-! One numbering for four restorations from 19 vertices. Five
neighbors with 21 or 22 entries lead to the test on 25 vertices. With
seven neighbors even 39 entries are insufficient. -/
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Next

def Joint (g : Graph) :=
  Step NoSeven 6 5 21 25 g ∧ Costly g 6 7 39 ∧ Step NoSeven 6 6 30 26 g ∧
    Step Last.Wide.Test66 6 5 22 25 g

end Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Local.Next
