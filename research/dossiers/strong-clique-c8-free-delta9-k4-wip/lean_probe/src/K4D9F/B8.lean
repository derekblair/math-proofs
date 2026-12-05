module

public import K4D9F.B5
import K4D9F.C33

/-!
K4D9F.B8 — Theorem 1 at Δ = 9 (k = 4, |C| ≤ 42) conditional on the **8** open cells left after the B5 cells and (3,3)
(`openCell9_33`, DESIGN_NU §4 Route B + `k6_in_33`) (best-so-far conditional theorem; native, Neon review pending; NOT the
final theorem). Private import of C33.
-/

@[expose] public section
namespace K4D9F
open SimpleGraph KGen K4D10F

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem le42_of_cells8 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hdeg : ∀ v, G.degree v ≤ 9)
    (c07 : OpenCell9 G C hC 0 7) (c16 : OpenCell9 G C hC 1 6) (c25 : OpenCell9 G C hC 2 5)
    (c34 : OpenCell9 G C hC 3 4) (c43 : OpenCell9 G C hC 4 3) (c52 : OpenCell9 G C hC 5 2) (c61 : OpenCell9 G C hC 6 1)
    (c70 : OpenCell9 G C hC 7 0) : C.card ≤ 42 :=
  le42_of_cells9 G hC8 C hC hdeg c07 c16 c25 (openCell9_33 G hC8 C hC hdeg) c34 c43 c52 c61 c70

end K4D9F
end
