module

public import KGen.TutteBergeEasy
import K4D10G.Cell43.Main

/-! K4D10F.C43 — thin interface to the (4,3) cell `K4D10G.Cell43.cell43_d10`. Imports the cell privately, so K4D10F.MainC loads
only the KGen definitions it needs, not the whole (4,3) closure (MainC measured 1001 MiB VmHWM with the public import in the
VERDICT7 scratch rebuild; native, Neon review pending). -/

public section
namespace K4D10F
open SimpleGraph KGen

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem cell43 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 10) (U : Finset V) (hU : U.card = 4)
    (hT : compHalfSum (edgeInducedGraph G C hC.1) U = 3) : C.card ≤ 49 :=
  K4D10G.Cell43.cell43_d10 G hC8 C hC hdeg U hU hT

end K4D10F
end
