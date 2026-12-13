import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.Coverage
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.Orders33.All
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.Orders34.All
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.Orders36.All
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.Orders38.All
import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.Orders40.All

/-!
# Further exclusions at large maximum degree

Each additional search covers just the next degree, except the top search at
order 40. At a smaller order we can reuse every result for higher degrees.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru

open SimpleGraph
open MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric

universe u

theorem covered40 : CoveredFrom 40 10 := Orders40.covered
theorem covered38 : CoveredFrom 38 9 := covered40.extend (by decide) Orders38.covered
theorem covered36 : CoveredFrom 36 8 := covered38.extend (by decide) Orders36.covered
theorem covered34 : CoveredFrom 34 7 := covered36.extend (by decide) Orders34.covered
theorem covered33 : CoveredFrom 33 6 := covered34.extend (by decide) Orders33.covered

/-- First maximum degree excluded by the additional searches for orders up to 40. -/
def degreeCutoff (n : ℕ) : ℕ :=
  if n ≤ 33 then 6 else if n ≤ 34 then 7 else if n ≤ 36 then 8 else if n ≤ 38 then 9 else 10

theorem covered_of_le_40 {n : ℕ} (hn : n ≤ 40) : CoveredFrom n (degreeCutoff n) := by
  unfold degreeCutoff
  split
  · exact covered33.mono (by omega)
  split
  · exact covered34.mono (by omega)
  split
  · exact covered36.mono (by omega)
  split
  · exact covered38.mono (by omega)
  · exact covered40.mono hn

theorem IsMinCounterexample.maxDegree_lt_cutoff {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    (hn : Fintype.card V ≤ 40) : G.maxDegree < degreeCutoff (Fintype.card V) :=
  (covered_of_le_40 hn).maxDegree_lt hG le_rfl

/-- Applies directly to a single hub, without minimality or diameter restrictions. -/
theorem hasDyadicCycle_of_large_hub {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {h : V}
    (hcub : ∀ v, v ≠ h → G.degree v = 3) (hn : Fintype.card V ≤ 40)
    (hd : degreeCutoff (Fintype.card V) ≤ G.degree h) : HasDyadicCycle G := by
  have hh : 3 ≤ G.degree h := by
    unfold degreeCutoff at hd
    split_ifs at hd <;> omega
  refine (covered_of_le_40 hn).cycle ?_ h hd ?_ ?_ le_rfl
  · intro v
    by_cases hv : v = h
    · exact hv.symm ▸ hh
    · rw [hcub v hv]
  · intro v
    by_cases hv : v = h
    · rw [hv]
    · rw [hcub v hv]; exact hh
  · intro v hv
    exact hcub v ((G.mem_neighborFinset _ _).mp hv).ne.symm

end MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru
