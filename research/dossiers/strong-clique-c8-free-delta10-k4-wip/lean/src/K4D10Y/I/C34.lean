module

public import K4D10Y.Stmt
import K4D10Y.Q8

/-! K4D10Y.I.C34 — thin interface: cell (3,4) from Big34_9. Imports the cell module privately, so importers load only K4D10Y.Stmt's
closure (VERDICT6 E1; native, Neon review pending). -/

public section
namespace K4D10Y.I
open SimpleGraph KGen K4D10F

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem c34 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 10) (h9 : Big34_9 G C hC) : Cell G C hC 3 4 :=
  fun U hu ht hsp _ => K4D10Y.cell34_of_big G hC8 C hC hdeg (K4D10Y.big34_of_9 G hC8 C hC h9) U hu ht hsp

end K4D10Y.I
end
