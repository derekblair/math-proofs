module

public import K4D10Y.Stmt
import K4D10F.Cell51

/-! K4D10Y.I.C51 — thin interface: cell (5,1). Imports the cell module privately, so importers load only K4D10Y.Stmt's
closure (VERDICT6 E1; native, Neon review pending). -/

public section
namespace K4D10Y.I
open SimpleGraph KGen K4D10F

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem c51 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 10) : Cell G C hC 5 1 :=
  fun U hu ht hsp hb => K4D10F.cell51 G hC8 C hC hdeg U hu ht hsp hb

end K4D10Y.I
end
