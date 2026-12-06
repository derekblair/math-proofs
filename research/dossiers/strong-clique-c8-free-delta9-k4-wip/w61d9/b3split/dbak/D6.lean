module

public import K4D9F.D7
import K4D9W52.Cell

/-!
K4D9F.D6 — Theorem 1 at Δ = 9 (k = 4, |C| ≤ 42) conditional on the **5** open cells left after the B5 cells, (3,3),
(0,7), (6,1) and (5,2) (`K4D9W52.openCell9_52`), stacked on D7 with (3,4) kept open (H5 restacks on B6 once (3,4) closes)
(best-so-far conditional theorem; native, Neon review pending; NOT the final theorem). Private import of K4D9W52.Cell.
-/

@[expose] public section

namespace K4D9F

open SimpleGraph KGen K4D10F

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem le42_of_cells5_07_61_52 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9)
    (c16 : OpenCell9 G C hC 1 6) (c25 : OpenCell9 G C hC 2 5)
    (c34 : OpenCell9 G C hC 3 4) (c43 : OpenCell9 G C hC 4 3) (c70 : OpenCell9 G C hC 7 0) : C.card ≤ 42 :=
  le42_of_cells6_07_61 G hC8 C hC hdeg c16 c25 c34 c43 (K4D9W52.openCell9_52 G hC8 C hC hdeg) c70

end K4D9F

end
