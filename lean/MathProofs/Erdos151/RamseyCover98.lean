import MathProofs.Erdos151.RamseyFour97
import MathProofs.Erdos151.RamseyPeel98Q0
import MathProofs.Erdos151.RamseyPeel98Q1
import MathProofs.Erdos151.RamseyPeel98Q2
import MathProofs.Erdos151.RamseyPeel98Q3
import MathProofs.Erdos151.RamseyPeel98Q4

/-! All five positive layouts. Numbering the cut and excluding the
other tables are separate tasks, as is the floor at 129 edges. -/
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.Positive97.Peel98

theorem positive : catalogue.all listed = true :=
  positive_of_four covered0 covered1 covered2 covered3 covered4

theorem cover {outside : Family}
    (floor : Floor (Fin 34) 8 34 129)
    (known : Known (Fin 34) 7 25 67 (outside ++ catalogue.map Prod.fst))
    (negative : outside.all other = true) : Cover67 :=
  cover_of_tests floor known negative positive

theorem copy {outside : Family}
    (floor : Floor (Fin 34) 8 34 129)
    (known : Known (Fin 34) 7 25 67 (outside ++ catalogue.map Prod.fst))
    (negative : outside.all other = true)
    {lo hi : ℕ} {X : Fin 34 → Finset (Fin 34)} (r : ResidualGraph lo hi X) (v : Fin 34)
    (cut : (neighborsIn r.graph Finset.univ v).card = 8 ∧
      mass r.graph (dual r.graph Finset.univ v) = 134) : Contains34 X :=
  from_cover (cover floor known negative) r v cut

end Erdos151.ActiveCuts.RowMasks.CutSearch.Positive97.Peel98
