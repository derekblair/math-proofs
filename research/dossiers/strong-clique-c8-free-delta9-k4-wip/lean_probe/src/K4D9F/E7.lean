module

public import K4D9F.B8
import K4D9F.C07

/-!
K4D9F.E7 — Theorem 1 at Δ = 9 (k = 4, |C| ≤ 42) conditional on the **7** open cells left after the B5 cells, (3,3) and
(0,7) (`K4D9F.openCell9_07`, SCCyc + extended ladder hDsc), stacked directly on B8 (best-so-far conditional theorem;
native, Neon review pending; NOT the final theorem). Private import of K4D9F.C07.
-/

@[expose] public section

namespace K4D9F

open SimpleGraph KGen K4D10F

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem le42_of_cells7_07 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9)
    (c16 : OpenCell9 G C hC 1 6) (c25 : OpenCell9 G C hC 2 5)
    (c34 : OpenCell9 G C hC 3 4) (c43 : OpenCell9 G C hC 4 3) (c52 : OpenCell9 G C hC 5 2) (c61 : OpenCell9 G C hC 6 1)
    (c70 : OpenCell9 G C hC 7 0) : C.card ≤ 42 :=
  le42_of_cells8 G hC8 C hC hdeg (openCell9_07 G hC8 C hC) c16 c25 c34 c43 c52 c61 c70

end K4D9F

end
