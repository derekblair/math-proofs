module

public import K4D10Y.Stmt
import K4D10F.Small

/-! K4D10Y.I.C42 — thin interface: cells (4,2), (5,0). Imports the cell module privately, so importers load only K4D10Y.Stmt's
closure (VERDICT6 E1; native, Neon review pending). -/

public section
namespace K4D10Y.I
open SimpleGraph KGen K4D10F

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem c42 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 10) : Cell G C hC 4 2 := K4D10F.cell42 G hC8 C hC hdeg

theorem c50 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 10) : Cell G C hC 5 0 := K4D10F.cell50 G hC8 C hC hdeg

end K4D10Y.I
end
