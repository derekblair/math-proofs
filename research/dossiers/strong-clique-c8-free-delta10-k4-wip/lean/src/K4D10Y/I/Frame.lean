module

public import K4D10Y.Stmt
import K4D10F.MainC

/-! K4D10Y.I.Frame — thin interface: the frame (all other cells, including (4,3)). Imports the cell module privately, so importers load only K4D10Y.Stmt's
closure (VERDICT6 E1; native, Neon review pending). -/

public section
namespace K4D10Y.I
open SimpleGraph KGen K4D10F

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem le49 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 10)
    (c25 : Cell G C hC 2 5) (c34 : Cell G C hC 3 4) (c42 : Cell G C hC 4 2) (c50 : Cell G C hC 5 0)
    (c51 : Cell G C hC 5 1) (c52 : Cell G C hC 5 2) (c60 : Cell G C hC 6 0) (c61 : Cell G C hC 6 1)
    (c70 : Cell G C hC 7 0) : C.card ≤ 49 :=
  K4D10F.le49_of_cells G hC8 C hC hdeg ⟨c25, c34, c42, c50, c51, c52, c60, c61, c70⟩

end K4D10Y.I
end
