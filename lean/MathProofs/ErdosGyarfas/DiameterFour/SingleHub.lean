import MathProofs.ErdosGyarfas.DiameterFour.Residual
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.Hub.Coverage
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.Hub.Degree4.All
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.Hub.Degree5.All
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.Hub.Degree6.All
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.Hub.Degree7.All
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.Hub.Degree8.All

/-!
# The single-hub theorem

The remaining degrees are four through eight. Even degrees force odd
order, so the three even-degree searches need only 37 labels. The odd
degrees use 38 labels. The proof keeps the original diameter bound.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour

open DucoffeDumitru.Symmetric.Hub

universe u

private theorem four : Covered 37 4 := fun t => Degree4.covered 4 t (by decide) (by decide)
private theorem five : Covered 38 5 := fun t => Degree5.covered 5 t (by decide) (by decide)
private theorem six : Covered 37 6 := fun t => Degree6.covered 6 t (by decide) (by decide)
private theorem seven : Covered 38 7 := fun t => Degree7.covered 7 t (by decide) (by decide)
private theorem eight : Covered 37 8 := fun t => Degree8.covered 8 t (by decide) (by decide)

/-- A single exceptional vertex of degree above three in an otherwise cubic
graph of diameter at most four forces a dyadic cycle. Above order 40 one
can require a cycle of length four or eight. -/
theorem singleHubTheorem : SingleHubTheorem.{u} := by
  apply singleHubTheorem_of_bounded33
  intro V _ G _ h C hn h38 hcut heven
  obtain ⟨k,hk⟩ := heven
  have hlo := C.deg
  have hhi : G.degree h ≤ 8 := by
    unfold DucoffeDumitru.degreeCutoff at hcut
    split_ifs at hcut <;> omega
  have hs : G.degree h = 4 ∨ G.degree h = 5 ∨ G.degree h = 6 ∨ G.degree h = 7 ∨
      G.degree h = 8 := by omega
  have hodd (he : G.degree h = 4 ∨ G.degree h = 6 ∨ G.degree h = 8) :
      Fintype.card V ≤ 37 := by
    by_contra! hlarge
    rw [show Fintype.card V = 38 by omega] at hk
    rcases he with he | he | he <;> rw [he] at hk <;> omega
  rcases hs with hd | hd | hd | hd | hd
  · exact four.cycle C.diam hd (by decide) C.cubic (hodd (by omega))
  · exact five.cycle C.diam hd (by decide) C.cubic h38
  · exact six.cycle C.diam hd (by decide) C.cubic (hodd (by omega))
  · exact seven.cycle C.diam hd (by decide) C.cubic h38
  · exact eight.cycle C.diam hd (by decide) C.cubic (hodd (by omega))

end MathProofs.ErdosGyarfas.DiameterFour
