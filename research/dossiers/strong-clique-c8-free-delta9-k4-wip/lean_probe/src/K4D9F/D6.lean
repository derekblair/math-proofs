module

public import K4D9F.D7
import K4D9W52.Cell

/-!
K4D9F.D6 — Theorem 1 at Δ = 9 (k = 4, |C| ≤ 42) conditional on the **2** open cells (3,4), (4,3): stacked on D7
(`le42_of_cells3_61`) with cell (5,2) (`K4D9W52.openCell9_52`) closed (best-so-far conditional theorem; native, Neon
review pending; NOT the final theorem). Private import of K4D9W52.Cell. (Former D6 in w61d9/b3split/dbak.)
-/

@[expose] public section

namespace K4D9F

open SimpleGraph KGen K4D10F

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem le42_of_cells2_61_52 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9)
    (c34 : OpenCell9 G C hC 3 4) (c43 : OpenCell9 G C hC 4 3) : C.card ≤ 42 :=
  le42_of_cells3_61 G hC8 C hC hdeg c34 c43 (K4D9W52.openCell9_52 G hC8 C hC hdeg)

end K4D9F

end
