module

public import K4D10Y.Stmt
import K4D10X.Graph

/-! K4D10Y.I.C6 — thin interface: cells (6,0), (6,1). Imports the cell module privately, so importers load only K4D10Y.Stmt's
closure (VERDICT6 E1; native, Neon review pending). -/

public section
namespace K4D10Y.I
open SimpleGraph KGen K4D10F

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem c60 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 10) : Cell G C hC 6 0 :=
  fun U hu ht hsp _ => K4D10X.cell6 G hC8 C hC hdeg U hu 0 (by decide) ht hsp

theorem c61 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 10) : Cell G C hC 6 1 :=
  fun U hu ht hsp _ => K4D10X.cell6 G hC8 C hC hdeg U hu 1 le_rfl ht hsp

end K4D10Y.I
end
